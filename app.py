#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Holoo Backup Viewer Pro - داشبورد نمایش اطلاعات فایل پشتیبان هلو
اجرا: python app.py  ->  http://127.0.0.1:8765
"""
import base64, csv, gzip, io, json, os, re, shutil, struct, subprocess, threading, time, webbrowser, zipfile
from collections import defaultdict
from decimal import Decimal, InvalidOperation
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlparse, parse_qs

csv.field_size_limit(10 * 1024 * 1024)

BASE = Path(__file__).resolve().parent
IS_VERCEL = bool(os.environ.get("VERCEL"))
WORK = Path("/tmp/holoo-work") if IS_VERCEL else (BASE / "work")
META_FILE = WORK / "meta.json"
PORT = 8765
STATE = {"tables": {}, "base_tables": {}, "file": None, "edits": []}
EDITS_FILE = Path("/tmp/holoo-edits.json") if IS_VERCEL else (BASE / "edits.json")
LOCK = threading.RLock()

_TRANS_NORM = str.maketrans({
    "\u064a": "\u06cc",  # ي -> ی
    "\u0649": "\u06cc",  # ى -> ی
    "\u0626": "\u06cc",  # ئ -> ی (for looser search)
    "\u0643": "\u06a9",  # ك -> ک
    "\u0629": "\u0647",  # ة -> ه
    "\u0623": "\u0627",  # أ -> ا
    "\u0625": "\u0627",  # إ -> ا
    "\u0622": "\u0627",  # آ -> ا
    "\u06f0": "0", "\u06f1": "1", "\u06f2": "2", "\u06f3": "3", "\u06f4": "4",
    "\u06f5": "5", "\u06f6": "6", "\u06f7": "7", "\u06f8": "8", "\u06f9": "9",
    "\u0660": "0", "\u0661": "1", "\u0662": "2", "\u0663": "3", "\u0664": "4",
    "\u0665": "5", "\u0666": "6", "\u0667": "7", "\u0668": "8", "\u0669": "9",
})

def clean_str(x):
    if x is None:
        return ""
    s = str(x).strip()
    if s.upper() == "NULL":
        return ""
    return re.sub(r"\s+", " ", s)

def norm_text(x):
    s = clean_str(x).translate(_TRANS_NORM).replace("\u200c", " ")
    return re.sub(r"\s+", " ", s).strip().lower()

def num(x):
    if x is None:
        return Decimal(0)
    s = str(x).strip().replace(",", "")
    if not s or s.upper() == "NULL":
        return Decimal(0)
    try:
        d = Decimal(s)
        return d if d.is_finite() else Decimal(0)
    except (InvalidOperation, ValueError):
        return Decimal(0)

def dec_str(x):
    d = x if isinstance(x, Decimal) else num(x)
    if d == 0:
        return "0"
    s = format(d, "f")
    if "." in s:
        s = s.rstrip("0").rstrip(".")
    return s or "0"

def jalali(y, m, d):
    g = [0,31,59,90,120,151,181,212,243,273,304,334]
    gy2 = y + 1 if m > 2 else y
    days = 355666 + 365*y + (gy2+3)//4 - (gy2+99)//100 + (gy2+399)//400 + d + g[m-1]
    jy = -1595 + 33*(days//12053); days %= 12053
    jy += 4*(days//1461); days %= 1461
    if days > 365:
        jy += (days-1)//365; days = (days-1) % 365
    if days < 186:
        jm, jd = 1 + days//31, 1 + days % 31
    else:
        jm, jd = 7 + (days-186)//30, 1 + (days-186) % 30
    return f"{jy:04d}/{jm:02d}/{jd:02d}"

def jalali_to_gregorian(jy, jm, jd):
    jy += 1595
    days = -355668 + (365 * jy) + ((jy // 33) * 8) + (((jy % 33) + 3) // 4) + jd + (
        (jm - 1) * 31 if jm < 7 else ((jm - 7) * 30) + 186
    )
    gy = 400 * (days // 146097)
    days %= 146097
    if days > 36524:
        days -= 1
        gy += 100 * (days // 36524)
        days %= 36524
        if days >= 365:
            days += 1
    gy += 4 * (days // 1461)
    days %= 1461
    if days > 365:
        gy += (days - 1) // 365
        days = (days - 1) % 365
    gd = days + 1
    sal_a = [0, 31, 29 if ((gy % 4 == 0 and gy % 100 != 0) or (gy % 400 == 0)) else 28,
             31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    gm = 0
    while gm < 13 and gd > sal_a[gm]:
        gd -= sal_a[gm]
        gm += 1
    return f"{gy:04d}-{gm:02d}-{gd:02d}"

def parse_user_date(s):
    txt = clean_str(s).translate(_TRANS_NORM)
    if not txt:
        return ""
    m_iso = re.match(r"^(\d{4})[-/](\d{1,2})[-/](\d{1,2})$", txt)
    if not m_iso:
        raise ValueError("فرمت تاریخ معتبر نیست (مثلاً 1405/10/10 یا 2026-12-30)")
    y, m, d = int(m_iso.group(1)), int(m_iso.group(2)), int(m_iso.group(3))
    if not (1 <= m <= 12 and 1 <= d <= 31):
        raise ValueError("ماه یا روز تاریخ معتبر نیست")
    if y < 1700:
        return jalali_to_gregorian(y, m, d)
    return f"{y:04d}-{m:02d}-{d:02d}"

def _date_sort_key(s):
    txt = clean_str(s).translate(_TRANS_NORM)
    m = re.match(r"(\d{4})[-/](\d{1,2})[-/](\d{1,2})", txt)
    if not m:
        return (0, 0, 0)
    y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if not (1 <= mo <= 12 and 1 <= d <= 31):
        return (0, 0, 0)
    if y < 1700:
        gy = jalali_to_gregorian(y, mo, d)
        y, mo, d = (int(x) for x in gy.split("-"))
    return (y, mo, d)

def fa_date(s):
    txt = clean_str(s).translate(_TRANS_NORM)
    m = re.match(r"(\d{4})[-/](\d{1,2})[-/](\d{1,2})", txt)
    if not m:
        return ""
    y, mo, d = int(m.group(1)), int(m.group(2)), int(m.group(3))
    if not (1 <= mo <= 12 and 1 <= d <= 31):
        return ""
    if y < 1700:
        return f"{y:04d}/{mo:02d}/{d:02d}"
    return jalali(y, mo, d)

def _read_schema_cols(schema_path):
    cols = []
    try:
        with open(schema_path, encoding="utf-8-sig", errors="replace", newline="") as f:
            for idx, r in enumerate(csv.DictReader(f)):
                cname = clean_str(r.get("Column Name"))
                dtype = clean_str(r.get("Data Type")).lower()
                coll = clean_str(r.get("Collation"))
                if cname:
                    cols.append((idx, cname, dtype, coll))
    except Exception:
        pass
    return cols

def _mdf_object_ids(mdf_bytes):
    obj_ids = {}
    num_pages = len(mdf_bytes) // 8192
    for p in range(num_pages):
        pg = mdf_bytes[p * 8192:(p + 1) * 8192]
        if pg[1] != 1 or struct.unpack_from("<I", pg, 24)[0] != 34:
            continue
        sc = struct.unpack_from("<H", pg, 22)[0]
        if sc == 0 or sc > 2048 or 8192 - 2 * sc < 96:
            continue
        for i in range(sc):
            so = struct.unpack_from("<H", pg, 8192 - 2 * (i + 1))[0]
            if so < 96 or so >= 8184:
                continue
            rec = pg[so:]
            status_a = rec[0]
            if ((status_a >> 1) & 0x07) not in (0, 1) or not (status_a & 0x20):
                continue
            fix_len = struct.unpack_from("<H", rec, 2)[0]
            if fix_len < 8 or fix_len + 2 > len(rec):
                continue
            oid = struct.unpack_from("<I", rec, 4)[0]
            ncols = struct.unpack_from("<H", rec, fix_len)[0]
            voff = fix_len + 2 + (ncols + 7) // 8
            if voff + 2 > len(rec):
                continue
            vc = struct.unpack_from("<H", rec, voff)[0]
            data_start = voff + 2 + 2 * vc
            if vc < 1 or data_start > len(rec):
                continue
            vo_raw = struct.unpack_from("<H", rec, voff + 2)[0]
            if vo_raw & 0x8000:
                continue
            vo = vo_raw & 0x7FFF
            if data_start < vo <= len(rec):
                name = clean_str(rec[data_start:vo].decode("utf-16-le", "replace").replace("\x00", ""))
                if name:
                    obj_ids.setdefault(name.upper(), oid)
    return obj_ids

def _extract_mdf_var_rows(mdf_bytes, oid, var_cols):
    out = []
    num_pages = len(mdf_bytes) // 8192
    for p in range(num_pages):
        pg = mdf_bytes[p * 8192:(p + 1) * 8192]
        if pg[1] != 1 or struct.unpack_from("<I", pg, 24)[0] != oid:
            continue
        sc = struct.unpack_from("<H", pg, 22)[0]
        if sc == 0 or sc > 2048 or 8192 - 2 * sc < 96:
            continue
        for i in range(sc):
            so = struct.unpack_from("<H", pg, 8192 - 2 * (i + 1))[0]
            if so < 96 or so >= 8184:
                continue
            rec = pg[so:]
            status_a = rec[0]
            if ((status_a >> 1) & 0x07) not in (0, 1):
                continue
            fix_len = struct.unpack_from("<H", rec, 2)[0]
            if fix_len < 4 or fix_len + 2 > len(rec):
                continue
            ncols = struct.unpack_from("<H", rec, fix_len)[0]
            nb = (ncols + 7) // 8
            null_start = fix_len + 2
            voff = null_start + nb
            if not (status_a & 0x20) or voff + 2 > len(rec):
                out.append({})
                continue
            vc = struct.unpack_from("<H", rec, voff)[0]
            prev = voff + 2 + 2 * vc
            if prev > len(rec):
                continue
            has_null_map = bool(status_a & 0x10)
            row_vals = {}
            for j in range(min(vc, len(var_cols))):
                vo_raw = struct.unpack_from("<H", rec, voff + 2 + 2 * j)[0]
                is_offrow = bool(vo_raw & 0x8000)
                vo = vo_raw & 0x7FFF
                if vo < prev or vo > len(rec):
                    break
                raw = rec[prev:vo]
                prev = vo
                schema_idx, cname, dtype, coll = var_cols[j]
                if is_offrow or not raw:
                    continue
                if has_null_map and schema_idx < ncols and null_start + (schema_idx >> 3) < len(rec):
                    if rec[null_start + (schema_idx >> 3)] & (1 << (schema_idx & 7)):
                        continue
                if dtype in ("nvarchar", "ntext"):
                    val = raw.decode("utf-16-le", "replace")
                elif dtype in ("varchar", "text"):
                    if coll in ("53249", "1256"):
                        val = raw.decode("cp1256", "replace")
                    else:
                        try:
                            val = raw.decode("utf-8")
                        except UnicodeDecodeError:
                            val = raw.decode("cp1256", "replace")
                else:
                    continue
                val = clean_str(val.replace("\x00", ""))
                if val:
                    row_vals[cname] = val
            out.append(row_vals)
    return out

def _hydrate_wide_tables_from_mdf(tables, export_dir, schemas):
    mdf_dir = Path(export_dir).parent / "mdf"
    if not mdf_dir.exists():
        return
    mdf_files = [p for p in mdf_dir.rglob("*.mdf") if p.is_file()]
    if not mdf_files:
        return
    # mssqlparser shifts/nulls variable columns in tables with > 127 columns (e.g. ARTICLE=157, CUSTOMER=138)
    candidates = []
    for name, t in tables.items():
        if name not in schemas:
            continue
        need = len(t["cols"]) > 127
        if not need and name.split(".")[-1].upper() == "ARTICLE" and t["rows"]:
            need = not any(clean_str(r.get("A_Name")) for r in t["rows"])
        if need:
            candidates.append(name)
    if not candidates:
        return
    try:
        mdf_bytes = mdf_files[0].read_bytes()
    except Exception:
        return
    obj_ids = _mdf_object_ids(mdf_bytes)
    var_types = {"varchar", "nvarchar", "varbinary", "text", "ntext", "image"}
    str_types = {"varchar", "nvarchar", "text", "ntext"}
    for name in candidates:
        short = name.split(".")[-1].upper()
        oid = obj_ids.get(short) or obj_ids.get(name.upper())
        if not oid:
            continue
        schema_cols = _read_schema_cols(schemas[name])
        var_cols = [c for c in schema_cols if c[2] in var_types]
        if not var_cols:
            continue
        mdf_rows = _extract_mdf_var_rows(mdf_bytes, oid, var_cols)
        if not mdf_rows:
            continue
        str_col_names = [c[1] for c in var_cols if c[2] in str_types]
        csv_rows = tables[name]["rows"]
        if len(csv_rows) == len(mdf_rows):
            for cr, mr in zip(csv_rows, mdf_rows):
                for cn in str_col_names:
                    cr[cn] = mr.get(cn, "")
        elif not csv_rows:
            all_cols = tables[name]["cols"] or [c[1] for c in schema_cols]
            tables[name]["cols"] = all_cols
            tables[name]["rows"] = [{c: mr.get(c, "") for c in all_cols} for mr in mdf_rows]
        elif short == "ARTICLE":
            by_place = {clean_str(mr.get("A_Code")): mr for mr in mdf_rows if mr.get("A_Code")}
            matched_any = False
            for cr in csv_rows:
                mr = by_place.get(clean_str(cr.get("Place")))
                if mr:
                    matched_any = True
                    for cn in str_col_names:
                        cr[cn] = mr.get(cn, "")
            if not matched_any:
                all_cols = tables[name]["cols"] or [c[1] for c in schema_cols]
                tables[name]["rows"] = [{c: mr.get(c, "") for c in all_cols} for mr in mdf_rows]

def load_tables(export_dir):
    tables = {}
    schemas = {}
    if not Path(export_dir).exists():
        return tables
    for csv_path in Path(export_dir).rglob("*.csv"):
        if "user table" not in str(csv_path).lower():
            continue
        if csv_path.stem.lower().endswith("_schema"):
            schemas[csv_path.stem[:-7]] = csv_path
            continue
        try:
            with open(csv_path, encoding="utf-8-sig", errors="replace", newline="") as f:
                clean_lines = (line.replace("\x00", "") for line in f)
                reader = csv.DictReader(clean_lines)
                cols = list(reader.fieldnames or [])
                rows = []
                while True:
                    try:
                        r = next(reader)
                    except StopIteration:
                        break
                    except csv.Error:
                        continue
                    if None in r:
                        r.pop(None, None)
                    if any(v not in (None, "", "NULL") for v in r.values()):
                        rows.append(r)
        except Exception:
            continue
        tables[csv_path.stem] = {"path": str(csv_path), "rows": rows,
                                 "cols": cols or (list(rows[0].keys()) if rows else [])}
    _hydrate_wide_tables_from_mdf(tables, export_dir, schemas)
    return tables

def _save_meta(filename):
    try:
        WORK.mkdir(parents=True, exist_ok=True)
        META_FILE.write_text(json.dumps({"file": filename, "ts": int(time.time())}, ensure_ascii=False), encoding="utf-8")
    except Exception:
        pass

def _load_meta():
    if META_FILE.exists():
        try:
            return json.loads(META_FILE.read_text(encoding="utf-8")).get("file")
        except Exception:
            pass
    if (WORK / "backup.bak").exists():
        return "backup.bak (بارگذاری خودکار)"
    return "پشتیبان استخراج‌شده"

def _snapshot_tables(tables):
    return {
        k: {"path": v.get("path", ""), "cols": list(v.get("cols") or []),
            "rows": [dict(r) for r in (v.get("rows") or [])]}
        for k, v in tables.items()
    }

def _make_snapshot_b64():
    with LOCK:
        src_tables = STATE["base_tables"] or STATE["tables"]
        snap = {
            "file": STATE["file"],
            "edits": list(STATE["edits"]),
            "tables": {k: {"cols": list(v.get("cols") or []), "rows": v.get("rows") or []}
                       for k, v in src_tables.items()},
        }
    raw = json.dumps(snap, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    return base64.b64encode(gzip.compress(raw, compresslevel=6)).decode("ascii")

def _build_bundle(include_snapshot=True):
    with LOCK:
        out = {
            "file": STATE["file"],
            "tables": len(STATE["tables"]),
            "rows": sum(len(t["rows"]) for t in STATE["tables"].values()),
            "edits": len(STATE["edits"]),
            "dashboard": dashboard(),
            "customers": customers(),
            "invoices": invoices(),
            "accounts": accounts(),
            "tablesList": [{"name": n, "rows": len(t["rows"])}
                           for n, t in sorted(STATE["tables"].items(), key=lambda x: -len(x[1]["rows"]))],
            "editsList": list(STATE["edits"]),
        }
        if include_snapshot:
            out["snapshot_gz_b64"] = _make_snapshot_b64()
        return out

def restore_snapshot(payload):
    b64 = payload.get("snapshot_gz_b64") if isinstance(payload, dict) else None
    if b64:
        raw = gzip.decompress(base64.b64decode(b64))
        snap = json.loads(raw.decode("utf-8"))
    elif isinstance(payload, dict) and isinstance(payload.get("tables"), dict):
        snap = payload
    else:
        raise ValueError("داده بازیابی نامعتبر است")
    raw_tables = snap.get("tables") or {}
    if not raw_tables:
        raise ValueError("جدولی در فایل کش‌شده وجود ندارد")
    clean_tables = {
        k: {"path": "", "cols": list(v.get("cols") or []),
            "rows": [dict(r) for r in (v.get("rows") or [])]}
        for k, v in raw_tables.items()
    }
    with LOCK:
        STATE["base_tables"] = _snapshot_tables(clean_tables)
        STATE["tables"] = clean_tables
        STATE["file"] = snap.get("file") or "پشتیبان کش‌شده"
        edits = snap.get("edits")
        if isinstance(edits, list):
            STATE["edits"] = edits
            try:
                _save_edits()
            except Exception:
                pass
        _reapply_edits()
        return {
            "ok": True,
            "file": STATE["file"],
            "tables": len(STATE["tables"]),
            "rows": sum(len(t["rows"]) for t in STATE["tables"].values()),
            "edits": len(STATE["edits"]),
        }

def init_state():
    with LOCK:
        if (WORK / "export").exists():
            tables = load_tables(WORK / "export")
            if tables:
                STATE["base_tables"] = _snapshot_tables(tables)
                STATE["tables"] = tables
                STATE["file"] = _load_meta()
                _reapply_edits()
                return
        _load_edits()

def process_backup(data, filename):
    if WORK.exists():
        shutil.rmtree(WORK)
    (WORK / "mdf").mkdir(parents=True)
    (WORK / "export").mkdir(parents=True)
    bak = WORK / "backup.bak"
    if filename.lower().endswith(".zip") or data[:2] == b"PK":
        zf = zipfile.ZipFile(io.BytesIO(data))
        members = [m for m in zf.infolist() if not m.is_dir()]
        if not members:
            raise ValueError("فایل زیپ خالی است")
        bak.write_bytes(zf.read(max(members, key=lambda m: m.file_size).filename))
    else:
        bak.write_bytes(data)
    binp = BASE / "bin" / ("mssqlparser.exe" if os.name == "nt" else "mssqlparser")
    if not binp.exists():
        raise FileNotFoundError(f"پردازشگر پیدا نشد: {binp}")
    if os.name != "nt":
        try:
            os.chmod(binp, 0o755)
        except OSError:
            tmp_bin = Path("/tmp/mssqlparser")
            if not tmp_bin.exists() or tmp_bin.stat().st_size != binp.stat().st_size:
                shutil.copy2(binp, tmp_bin)
            os.chmod(tmp_bin, 0o755)
            binp = tmp_bin
    r = subprocess.run([str(binp), "-mtf", str(bak), "-location", str(WORK / "mdf"),
                        "-export", str(WORK / "export")],
                       capture_output=True, text=True, timeout=900)
    tables = load_tables(WORK / "export")
    if not tables:
        raise RuntimeError("جدولی استخراج نشد:\n" + (r.stdout + r.stderr)[-1500:])
    _save_meta(filename)
    with LOCK:
        STATE["base_tables"] = _snapshot_tables(tables)
        STATE["tables"] = tables
        STATE["file"] = filename
        _reapply_edits()
        bundle = _build_bundle(include_snapshot=True)
        return {"file": filename, "tables": len(tables),
                "rows": sum(len(t["rows"]) for t in tables.values()),
                "bundle": bundle}

def rows_of(name):
    t = STATE["tables"].get(name)
    if t:
        return t["rows"]
    low = name.lower()
    for k, v in STATE["tables"].items():
        kl = k.lower()
        if kl == low or kl.endswith("." + low):
            return v["rows"]
    return []

def _rows_ci(*names):
    for n in names:
        r = rows_of(n)
        if r:
            return r
    return []

def _pick(row, *keys):
    if not row:
        return ""
    for k in keys:
        if k in row:
            v = clean_str(row.get(k))
            if v:
                return v
    low_map = {str(k).strip().lower(): v for k, v in row.items() if k is not None}
    for k in keys:
        v = clean_str(low_map.get(k.lower()))
        if v:
            return v
    return ""

def _code_keys(val):
    s = clean_str(val).translate(_TRANS_NORM)
    if not s:
        return []
    keys = []
    def add(k):
        if k and k not in keys:
            keys.append(k)
    add(s)
    add(s.lower())
    base = s[:-2] if (s.endswith(".0") and s[:-2].lstrip("-").isdigit()) else s
    add(base)
    add(base.lower())
    stripped = base.lstrip("0")
    if stripped:
        add(stripped)
        add(stripped.lower())
    compact = re.sub(r"[\s\-_/]+", "", base)
    if compact:
        add(compact)
        add(compact.lower())
        c_stripped = compact.lstrip("0")
        if c_stripped:
            add(c_stripped)
            add(c_stripped.lower())
    return keys

def account_balances():
    bal, bed, bes, cnt = defaultdict(Decimal), defaultdict(Decimal), defaultdict(Decimal), defaultdict(int)
    for r in rows_of("SND_LIST"):
        k = (clean_str(r.get("Col_Code")), clean_str(r.get("Moien_Code")))
        b, s = num(r.get("Bed")), num(r.get("Bes"))
        bal[k] += b - s
        bed[k] += b; bes[k] += s; cnt[k] += 1
    return bal, bed, bes, cnt

def _sarfasl_map():
    return {clean_str(r.get("Sarfasl_Code")): r for r in rows_of("SARFASL") if clean_str(r.get("Sarfasl_Code"))}

def _customer_names_from_table():
    out = {}
    for r in rows_of("CUSTOMER"):
        cc = clean_str(r.get("C_Code"))
        cn = clean_str(r.get("C_Name"))
        if cc and cn:
            out[cc] = cn
    return out

def _split_sarfasl(code, sar_map):
    row = sar_map.get(code)
    if row:
        col = clean_str(row.get("Col_Code"))
        moien = clean_str(row.get("Moien_Code"))
        if col:
            return col, moien
    return code[:3], code[3:]

def customers():
    with LOCK:
        sar = _sarfasl_map()
        cust_tbl = _customer_names_from_table()
        bal, bed, bes, cnt = account_balances()
        out = []
        seen = set()
        for m in rows_of("CustomerSarfasl"):
            cust_code = clean_str(m.get("CustCode"))
            codes = [clean_str(m.get("SarBed")), clean_str(m.get("SarBes"))]
            codes = [c for c in codes if c]
            if not codes:
                continue
            for code in codes:
                if code in seen:
                    continue
                seen.add(code)
                k = _split_sarfasl(code, sar)
                name = clean_str(sar.get(code, {}).get("Sarfasl_Name")) or cust_tbl.get(cust_code, "")
                out.append({
                    "cust_code": cust_code,
                    "sarfasl": code,
                    "name": name,
                    "bed": dec_str(bed[k]),
                    "bes": dec_str(bes[k]),
                    "balance": dec_str(bal[k]),
                    "docs": cnt[k],
                })
        out.sort(key=lambda x: abs(Decimal(x["balance"])), reverse=True)
        return out

def ledger(sarfasl):
    with LOCK:
        sarfasl = clean_str(sarfasl)
        if not sarfasl:
            return []
        sar = _sarfasl_map()
        col, moien = _split_sarfasl(sarfasl, sar)
        san = {clean_str(r.get("Sanad_Code")): r for r in rows_of("SANAD") if clean_str(r.get("Sanad_Code"))}
        lines = [r for r in rows_of("SND_LIST")
                 if clean_str(r.get("Col_Code")) == col and clean_str(r.get("Moien_Code")) == moien]
        def _sort_key(r):
            sc = clean_str(r.get("Sanad_Code"))
            ix = clean_str(r.get("Index"))
            s_date = clean_str(san.get(sc, {}).get("Sanad_Date"))
            return (_date_sort_key(s_date),
                    int(sc) if sc.lstrip("-").isdigit() else 0,
                    int(ix) if ix.lstrip("-").isdigit() else 0)
        lines.sort(key=_sort_key)
        out, bal = [], Decimal(0)
        for r in lines:
            sc = clean_str(r.get("Sanad_Code"))
            b, s = num(r.get("Bed")), num(r.get("Bes"))
            bal += b - s
            gdate = (clean_str(san.get(sc, {}).get("Sanad_Date")) or "")[:10]
            out.append({
                "sanad": sc,
                "index": clean_str(r.get("Index")),
                "date": fa_date(gdate),
                "gdate": gdate,
                "comment": clean_str(r.get("Comment_Line")),
                "bed": dec_str(b),
                "bes": dec_str(s),
                "balance": dec_str(bal),
            })
        return out

def invoices():
    with LOCK:
        names = {c["cust_code"]: c["name"] for c in customers() if c["name"]}
        cust_tbl = _customer_names_from_table()
        out = []
        for r in rows_of("FACTURE"):
            cc = clean_str(r.get("C_Code"))
            gdate = (clean_str(r.get("Fac_Date")) or "")[:10]
            out.append({
                "code": clean_str(r.get("Fac_Code")),
                "num": clean_str(r.get("Fac_Code_C")) or clean_str(r.get("Fac_Code")),
                "type": clean_str(r.get("Fac_Type")),
                "cust": cc,
                "name": names.get(cc) or cust_tbl.get(cc, ""),
                "date": fa_date(gdate),
                "gdate": gdate,
                "sum": dec_str(num(r.get("Sum_Price"))),
                "naghd": dec_str(num(r.get("FNaghd"))),
                "check": dec_str(num(r.get("FCheck"))),
                "nesieh": dec_str(num(r.get("FNesieh"))),
                "takhfif": dec_str(num(r.get("Takhfif"))),
                "sanad": clean_str(r.get("Sanad_Code")),
            })
        out.sort(key=lambda x: (_date_sort_key(x["gdate"]), int(x["num"]) if x["num"].isdigit() else 0), reverse=True)
        return out

_ART_PRIMARY_CODE_FIELDS = ("A_Code", "Art_Code", "Kala_Code", "Article_Code", "Goods_Code", "Product_Code")
_ART_ALT_CODE_FIELDS = ("A_Code_C", "Code", "A_Index", "Art_Index", "A_ID", "Art_ID", "Article_ID", "Kala_ID", "ID", "BarCode", "Sarfasl_Code")
_ART_ALL_CODE_FIELDS = _ART_PRIMARY_CODE_FIELDS + _ART_ALT_CODE_FIELDS
_ART_NAME_FIELDS = (
    "A_Name", "Art_Name", "ArtName", "Kala_Name", "Goods_Name", "Product_Name",
    "A_Name_F", "A_Title", "Name", "Title", "A_Sharh", "Sharh", "FullName",
    "Description", "Desc", "Sarfasl_Name",
)
_ART_SKIP_NAME_TOKENS = ("group", "grp", "unit", "vahed", "anbar", "store", "cust", "bank", "user", "pic", "img", "date", "code")

def _pick_article_name(row):
    an = _pick(row, *_ART_NAME_FIELDS)
    if an:
        return an
    for k, v in row.items():
        if k is None:
            continue
        kl = str(k).strip().lower()
        if any(t in kl for t in ("name", "title", "sharh")) and not any(b in kl for b in _ART_SKIP_NAME_TOKENS):
            val = clean_str(v)
            if val:
                return val
    return ""

def _article_row_groups():
    groups = []
    seen = set()
    for name in ("ARTICLE", "ARTICLES", "KALA", "GOODS", "PRODUCT", "PRODUCTS", "TBL_ARTICLE", "T_ARTICLE"):
        r = rows_of(name)
        if r:
            groups.append(r)
            seen.add(name.lower())
    for k, t in STATE["tables"].items():
        kl = k.lower()
        short = kl.split(".")[-1]
        if kl in seen or short in seen or kl.endswith("_schema") or not t["rows"]:
            continue
        cols_low = {str(c).strip().lower() for c in (t.get("cols") or [])}
        if any(tok in short for tok in ("article", "kala", "goods", "product")) and not any(
            bad in short for bad in ("group", "unit", "price", "log", "setting")
        ):
            groups.append(t["rows"])
            seen.add(kl)
        elif ({"a_code", "a_name"} <= cols_low) or ({"kala_code", "kala_name"} <= cols_low):
            groups.append(t["rows"])
            seen.add(kl)
    return groups

def invoice_items(code, typ):
    with LOCK:
        code, typ = clean_str(code), clean_str(typ)
        art_primary, art_alt = {}, {}
        for rows in _article_row_groups():
            for a in rows:
                an = _pick_article_name(a)
                if not an:
                    continue
                for cf in _ART_PRIMARY_CODE_FIELDS:
                    for ck in _code_keys(_pick(a, cf)):
                        art_primary.setdefault(ck, an)
                for cf in _ART_ALT_CODE_FIELDS:
                    for ck in _code_keys(_pick(a, cf)):
                        art_alt.setdefault(ck, an)
        fact_rows = _rows_ci("FACTART", "F_ART", "FAC_ART", "FACT_ART")
        typ_up = typ.upper()
        matched = [
            r for r in fact_rows
            if _pick(r, "Fac_Code") == code and (not typ_up or _pick(r, "Fac_Type").upper() == typ_up)
        ]
        if not matched and code:
            code_set = set(_code_keys(code))
            matched = [
                r for r in fact_rows
                if (set(_code_keys(_pick(r, "Fac_Code"))) & code_set)
                and (not typ_up or not _pick(r, "Fac_Type") or _pick(r, "Fac_Type").upper() == typ_up)
            ]
        out = []
        for r in matched:
            ac = _pick(r, *_ART_ALL_CODE_FIELDS)
            an = _pick(r, "A_Name", "Art_Name", "ArtName", "Kala_Name", "Goods_Name", "Product_Name", "Name", "Title")
            if not an:
                for lookup in (art_primary, art_alt):
                    for cf in _ART_ALL_CODE_FIELDS:
                        for ck in _code_keys(_pick(r, cf)):
                            if ck in lookup:
                                an = lookup[ck]
                                break
                        if an:
                            break
                    if an:
                        break
            qty = num(_pick(r, "Few_Article", "Few", "Qty", "Count", "Amount") or 0)
            price = num(_pick(r, "Price_BS", "Price", "UnitPrice", "Fi", "Fee") or 0)
            raw_total = num(_pick(r, "Sum_Price", "Total", "Price_All", "Sum") or 0)
            line_total = (qty * price) if (qty * price) > 0 else raw_total
            out.append({
                "art": ac,
                "art_name": an,
                "qty": dec_str(qty),
                "price": dec_str(price),
                "total": dec_str(line_total),
                "comment": _pick(r, "FacArtic_Comment", "Comment", "Description", "Desc"),
            })
        return out

def accounts():
    with LOCK:
        bal, bed, bes, cnt = account_balances()
        out = []
        for r in rows_of("SARFASL"):
            code = clean_str(r.get("Sarfasl_Code"))
            k = (clean_str(r.get("Col_Code")), clean_str(r.get("Moien_Code")))
            if cnt[k] == 0:
                continue
            out.append({
                "code": code,
                "name": clean_str(r.get("Sarfasl_Name")),
                "bed": dec_str(bed[k]),
                "bes": dec_str(bes[k]),
                "balance": dec_str(bal[k]),
                "docs": cnt[k],
            })
        out.sort(key=lambda x: abs(Decimal(x["balance"])), reverse=True)
        return out

def dashboard():
    with LOCK:
        cust = customers()
        fac = invoices()
        san = rows_of("SANAD")
        dates = sorted(fa_date(r.get("Sanad_Date")) for r in san if fa_date(r.get("Sanad_Date")))
        sales = [f for f in fac if f["type"] == "F"]
        buys = [f for f in fac if f["type"] == "K"]
        monthly = defaultdict(lambda: {"buy": Decimal(0), "sale": Decimal(0)})
        for f in fac:
            if f["date"] and f["type"] in ("F", "K"):
                monthly[f["date"][:7]]["buy" if f["type"] == "K" else "sale"] += Decimal(f["sum"])
        return {
            "file": STATE["file"],
            "tables": len(STATE["tables"]),
            "rows": sum(len(t["rows"]) for t in STATE["tables"].values()),
            "docs": len(san),
            "from": dates[0] if dates else "",
            "to": dates[-1] if dates else "",
            "customers": len(cust),
            "receivable": dec_str(sum(Decimal(c["balance"]) for c in cust if Decimal(c["balance"]) > 0)),
            "payable": dec_str(-sum(Decimal(c["balance"]) for c in cust if Decimal(c["balance"]) < 0)),
            "sales_sum": dec_str(sum(Decimal(f["sum"]) for f in sales)),
            "sales_n": len(sales),
            "buys_sum": dec_str(sum(Decimal(f["sum"]) for f in buys)),
            "buys_n": len(buys),
            "top": cust[:8],
            "monthly": [{"month": m, "buy": dec_str(v["buy"]), "sale": dec_str(v["sale"])}
                        for m, v in sorted(monthly.items())],
            "recent": fac[:10],
        }

def global_search(q):
    nq = norm_text(q)
    if not nq:
        return []
    with LOCK:
        out = []
        for name, t in STATE["tables"].items():
            hits = [r for r in t["rows"] if any(nq in norm_text(v) for v in r.values())]
            if hits:
                out.append({"table": name, "count": len(hits), "sample": hits[:5],
                            "cols": t["cols"][:8]})
        out.sort(key=lambda x: -x["count"])
        return out[:30]


# ---------- ویرایش اسناد و فاکتورها ----------
def _save_edits():
    EDITS_FILE.parent.mkdir(parents=True, exist_ok=True)
    EDITS_FILE.write_text(json.dumps(STATE["edits"], ensure_ascii=False, indent=1),
                          encoding="utf-8")

def _load_edits():
    if EDITS_FILE.exists():
        try:
            data = json.loads(EDITS_FILE.read_text(encoding="utf-8"))
            STATE["edits"] = data if isinstance(data, list) else []
        except Exception:
            STATE["edits"] = []
    else:
        STATE["edits"] = []

def _find(table, **kw):
    for r in rows_of(table):
        if all(clean_str(r.get(k)) == clean_str(v) for k, v in kw.items()):
            return r
    return None

def _adjust_line_amount(r, delta, prefer_side="Bed"):
    bed, bes = num(r.get("Bed")), num(r.get("Bes"))
    if bed > 0:
        new_bed = bed + delta
        if new_bed >= 0:
            r["Bed"] = dec_str(new_bed)
        else:
            r["Bed"] = "0"
            r["Bes"] = dec_str(bes + (-new_bed))
    elif bes > 0:
        new_bes = bes + delta
        if new_bes >= 0:
            r["Bes"] = dec_str(new_bes)
        else:
            r["Bes"] = "0"
            r["Bed"] = dec_str(bed + (-new_bes))
    else:
        if delta >= 0:
            r[prefer_side] = dec_str(delta)
        else:
            other_side = "Bes" if prefer_side == "Bed" else "Bed"
            r[other_side] = dec_str(-delta)

def _customer_sarfasl_keys(cust_code):
    sar = _sarfasl_map()
    keys = []
    for m in rows_of("CustomerSarfasl"):
        if clean_str(m.get("CustCode")) == clean_str(cust_code):
            for field in ("SarBed", "SarBes"):
                code = clean_str(m.get(field))
                if code:
                    keys.append(_split_sarfasl(code, sar))
    return keys

def _apply_edit(e, record=True):
    with LOCK:
        kind = e.get("kind")
        if kind == "invoice":
            f = _find("FACTURE", Fac_Code=e.get("code"), Fac_Type=e.get("type"))
            if not f:
                raise ValueError("فاکتور پیدا نشد")
            old_nesieh = num(f.get("FNesieh"))
            fields = e.get("fields") or {}
            for field in ("Sum_Price", "FNaghd", "FCheck", "FNesieh", "Takhfif"):
                if field in fields:
                    val = num(fields[field])
                    if val < 0:
                        raise ValueError("مبالغ فاکتور نمی‌تواند منفی باشد")
                    f[field] = dec_str(val)
            delta = num(f.get("FNesieh")) - old_nesieh
            sanad_code = clean_str(f.get("Sanad_Code"))
            if delta != 0 and sanad_code and sanad_code != "0":
                lines = [r for r in rows_of("SND_LIST") if clean_str(r.get("Sanad_Code")) == sanad_code]
                cust_keys = set(_customer_sarfasl_keys(f.get("C_Code")))
                cust_lines = [r for r in lines if (clean_str(r.get("Col_Code")), clean_str(r.get("Moien_Code"))) in cust_keys]
                if not cust_lines:
                    cust_lines = [r for r in lines if clean_str(r.get("Col_Code")) == "103"]
                other_lines = [r for r in lines if r not in cust_lines]
                prefer = "Bed" if clean_str(f.get("Fac_Type")) == "F" else "Bes"
                for r in cust_lines:
                    _adjust_line_amount(r, delta, prefer)
                if other_lines:
                    r = max(other_lines, key=lambda x: max(num(x.get("Bed")), num(x.get("Bes"))))
                    _adjust_line_amount(r, delta, "Bes" if prefer == "Bed" else "Bed")
        elif kind == "line":
            r = _find("SND_LIST", Sanad_Code=e.get("sanad"), Index=e.get("index"))
            if not r:
                raise ValueError("ردیف سند پیدا نشد")
            fields = e.get("fields") or {}
            for field in ("Bed", "Bes", "Comment_Line"):
                if field in fields:
                    if field == "Comment_Line":
                        r[field] = clean_str(fields[field])
                    else:
                        val = num(fields[field])
                        if val < 0:
                            raise ValueError("مبلغ بدهکار یا بستانکار نمی‌تواند منفی باشد")
                        r[field] = dec_str(val)
        elif kind == "add_line":
            sanad = clean_str(e.get("sanad"))
            col = clean_str(e.get("col"))
            moien = clean_str(e.get("moien"))
            if not sanad or not col or not moien:
                raise ValueError("شماره سند، کد کل و کد معین لازم است")
            bed = num(e.get("bed", 0))
            bes = num(e.get("bes", 0))
            if bed < 0 or bes < 0:
                raise ValueError("مبلغ بدهکار یا بستانکار نمی‌تواند منفی باشد")
            if bed == 0 and bes == 0:
                raise ValueError("حداقل یکی از مبالغ بدهکار یا بستانکار باید بیشتر از صفر باشد")
            gdate = parse_user_date(e.get("gdate", ""))
            snd = STATE["tables"].setdefault("SND_LIST", {
                "path": "", "rows": [],
                "cols": ["Sanad_Code", "Index", "Col_Code", "Moien_Code", "Tafzili_Code", "Bed", "Bes", "Comment_Line"],
            })
            used_idx = {clean_str(r.get("Index")) for r in snd["rows"] if clean_str(r.get("Sanad_Code")) == sanad}
            req_idx = clean_str(e.get("index"))
            if req_idx and req_idx not in used_idx:
                idx = req_idx
            else:
                idx = str(max([int(r["Index"]) for r in snd["rows"] if str(r.get("Index", "")).isdigit()] + [0]) + 1)
            san = STATE["tables"].setdefault("SANAD", {
                "path": "", "rows": [],
                "cols": ["Sanad_Code", "Sanad_Date", "Sanad_Type", "Comment"],
            })
            if not _find("SANAD", Sanad_Code=sanad):
                san["rows"].append({"Sanad_Code": sanad, "Sanad_Date": gdate,
                                    "Sanad_Type": "20", "Comment": clean_str(e.get("comment", ""))})
            snd["rows"].append({
                "Sanad_Code": sanad, "Index": idx,
                "Col_Code": col, "Moien_Code": moien,
                "Tafzili_Code": "NULL", "Bed": dec_str(bed),
                "Bes": dec_str(bes), "Comment_Line": clean_str(e.get("comment", "")),
            })
            e["index"] = idx
            e["gdate"] = gdate
        elif kind == "delete_line":
            sanad, index = clean_str(e.get("sanad")), clean_str(e.get("index"))
            rows = rows_of("SND_LIST")
            new_rows = [r for r in rows if not (clean_str(r.get("Sanad_Code")) == sanad and clean_str(r.get("Index")) == index)]
            if len(new_rows) == len(rows):
                raise ValueError("ردیف سند برای حذف پیدا نشد")
            STATE["tables"]["SND_LIST"]["rows"] = new_rows
        else:
            raise ValueError("نوع ویرایش نامعتبر")
        if record:
            e["ts"] = int(time.time())
            STATE["edits"].append(e)
            _save_edits()
        return e

def _reapply_edits():
    _load_edits()
    ok = []
    for e in STATE["edits"]:
        try:
            _apply_edit(dict(e), record=False)
            ok.append(e)
        except Exception:
            pass
    STATE["edits"] = ok

def _reload_from_disk():
    if (WORK / "export").exists():
        tables = load_tables(WORK / "export")
        if tables:
            STATE["base_tables"] = _snapshot_tables(tables)
            STATE["tables"] = tables
            if not STATE["file"]:
                STATE["file"] = _load_meta()
            return
    if STATE["base_tables"]:
        STATE["tables"] = _snapshot_tables(STATE["base_tables"])

class Handler(BaseHTTPRequestHandler):
    def log_message(self, *a):
        pass

    def send_json(self, obj, status=200):
        body = json.dumps(obj, ensure_ascii=False).encode()
        self.send_response(status)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers(); self.wfile.write(body)

    def do_GET(self):
        u = urlparse(self.path); q = parse_qs(u.query)
        g = lambda k: q.get(k, [""])[0]
        if u.path in ("/", "/index.html"):
            body = (BASE / "ui.html").read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers(); self.wfile.write(body)
        elif u.path.startswith("/assets/"):
            p = BASE / "assets" / Path(u.path).name
            if not p.exists():
                return self.send_json({"error": "not found"}, 404)
            data = p.read_bytes()
            self.send_response(200)
            self.send_header("Content-Type", "font/ttf")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers(); self.wfile.write(data)
        elif u.path == "/api/status":
            with LOCK:
                self.send_json({
                    "loaded": bool(STATE["tables"]),
                    "file": STATE["file"],
                    "tables": len(STATE["tables"]),
                    "rows": sum(len(t["rows"]) for t in STATE["tables"].values()),
                    "edits": len(STATE["edits"]),
                })
        elif u.path == "/api/bundle":
            with LOCK:
                if not STATE["tables"]:
                    return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
            self.send_json(_build_bundle(include_snapshot=True))
        elif u.path == "/api/dashboard":
            self.send_json(dashboard())
        elif u.path == "/api/customers":
            self.send_json(customers())
        elif u.path == "/api/ledger":
            if not STATE["tables"]:
                return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
            self.send_json(ledger(g("code")))
        elif u.path == "/api/statement":
            if not STATE["tables"]:
                return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
            code = clean_str(g("code"))
            cust = next((c for c in customers() if c["sarfasl"] == code), None)
            if not cust:
                return self.send_json({"error": "طرف‌حساب پیدا نشد"}, 404)
            rows = ledger(code)
            bed = sum(Decimal(r["bed"]) for r in rows)
            bes = sum(Decimal(r["bes"]) for r in rows)
            self.send_json({"customer": cust, "ledger": rows,
                            "total_bed": dec_str(bed), "total_bes": dec_str(bes),
                            "balance": dec_str(bed - bes),
                            "from": rows[0]["date"] if rows else "",
                            "to": rows[-1]["date"] if rows else ""})
        elif u.path == "/api/invoices":
            self.send_json(invoices())
        elif u.path == "/api/invoice-items":
            if not STATE["tables"]:
                return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
            self.send_json(invoice_items(g("code"), g("type")))
        elif u.path == "/api/accounts":
            self.send_json(accounts())
        elif u.path == "/api/edits":
            with LOCK:
                self.send_json(list(STATE["edits"]))
        elif u.path == "/api/export-edits":
            with LOCK:
                lines = ["-- تغییرات اعمال‌شده در داشبورد هلو (برای بررسی و ثبت دستی در هلو)"]
                for e in STATE["edits"]:
                    lines.append("-- " + json.dumps(e, ensure_ascii=False))
                data = "\n".join(lines).encode()
            self.send_response(200)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.send_header("Content-Disposition", 'attachment; filename="holoo-edits.sql"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers(); self.wfile.write(data)
        elif u.path == "/api/search":
            if not STATE["tables"]:
                return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
            self.send_json(global_search(g("q")) if g("q") else [])
        elif u.path == "/api/tables":
            with LOCK:
                if not STATE["tables"]:
                    return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
                self.send_json([{"name": n, "rows": len(t["rows"])}
                                for n, t in sorted(STATE["tables"].items(), key=lambda x: -len(x[1]["rows"]))])
        elif u.path == "/api/table":
            with LOCK:
                if not STATE["tables"]:
                    return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
                t = STATE["tables"].get(g("name"))
                if not t:
                    return self.send_json({"error": "جدول پیدا نشد"}, 404)
                rows = t["rows"]
                nq = norm_text(g("q"))
                if nq:
                    rows = [r for r in rows if any(nq in norm_text(v) for v in r.values())]
                try:
                    page = max(1, int(g("page") or 1))
                except ValueError:
                    page = 1
                per = 100
                pages = max(1, (len(rows) + per - 1) // per); page = min(page, pages)
                self.send_json({"cols": t["cols"], "total": len(rows), "page": page,
                                "pages": pages, "rows": rows[(page-1)*per:page*per]})
        elif u.path == "/api/download":
            tname = g("name")
            with LOCK:
                t = STATE["tables"].get(tname)
                if not t:
                    return self.send_json({"error": "جدول پیدا نشد"}, 404)
                p = Path(t["path"]) if t.get("path") else None
                if p and p.is_file():
                    data = p.read_bytes()
                else:
                    buf = io.StringIO()
                    w = csv.DictWriter(buf, fieldnames=t["cols"])
                    w.writeheader()
                    w.writerows(t["rows"])
                    data = ("\ufeff" + buf.getvalue()).encode("utf-8")
            safe_name = re.sub(r'[^A-Za-z0-9_.-]+', '_', tname) or "table"
            self.send_response(200)
            self.send_header("Content-Type", "text/csv; charset=utf-8")
            self.send_header("Content-Disposition", f'attachment; filename="{safe_name}.csv"')
            self.send_header("Content-Length", str(len(data)))
            self.end_headers(); self.wfile.write(data)
        else:
            self.send_json({"error": "not found"}, 404)

    def do_POST(self):
        path = urlparse(self.path).path
        if path in ("/api/restore", "/api/reset", "/api/edit", "/api/undo-edit", "/api/clear-edits"):
            try:
                length = int(self.headers.get("Content-Length") or 0)
            except ValueError:
                return self.send_json({"error": "درخواست نامعتبر"}, 400)
            try:
                body = json.loads(self.rfile.read(length) or b"{}")
            except json.JSONDecodeError:
                return self.send_json({"error": "فرمت JSON نامعتبر است"}, 400)
            try:
                if path == "/api/restore":
                    return self.send_json(restore_snapshot(body))
                if path == "/api/reset":
                    with LOCK:
                        STATE["tables"] = {}
                        STATE["base_tables"] = {}
                        STATE["file"] = None
                        STATE["edits"] = []
                        if WORK.exists():
                            shutil.rmtree(WORK, ignore_errors=True)
                        try:
                            if EDITS_FILE.exists():
                                EDITS_FILE.unlink()
                        except Exception:
                            pass
                    return self.send_json({"ok": True})
                if not STATE["tables"]:
                    return self.send_json({"error": "پشتیبان بارگذاری نشده است", "code": "NO_BACKUP"}, 409)
                if path == "/api/edit":
                    ed = _apply_edit(body)
                    return self.send_json({"ok": True, "edit": ed, "bundle": _build_bundle(include_snapshot=True)})
                if path == "/api/undo-edit":
                    with LOCK:
                        if STATE["edits"]:
                            STATE["edits"].pop()
                            _save_edits()
                            _reload_from_disk()
                            _reapply_edits()
                        return self.send_json({"ok": True, "edits": len(STATE["edits"]), "bundle": _build_bundle(include_snapshot=True)})
                with LOCK:
                    STATE["edits"] = []
                    _save_edits()
                    _reload_from_disk()
                    return self.send_json({"ok": True, "bundle": _build_bundle(include_snapshot=True)})
            except Exception as e:
                return self.send_json({"error": str(e)}, 400)
        if path != "/api/upload":
            return self.send_json({"error": "not found"}, 404)
        try:
            length = int(self.headers.get("Content-Length") or 0)
        except ValueError:
            return self.send_json({"error": "اندازه درخواست نامعتبر"}, 400)
        if length <= 0:
            return self.send_json({"error": "فایلی ارسال نشد"}, 400)
        raw = self.rfile.read(length)
        m = re.search(r'boundary=(?:"([^"]+)"|([^;\s]+))', self.headers.get("Content-Type", ""))
        if not m:
            return self.send_json({"error": "فرم نامعتبر"}, 400)
        boundary = (m.group(1) or m.group(2)).encode()
        filename, data = "backup.bak", b""
        for part in raw.split(b"--" + boundary):
            if b'name="file"' not in part:
                continue
            head, _, body = part.partition(b"\r\n\r\n")
            fm = re.search(rb'filename="([^"]*)"', head)
            if fm:
                filename = Path(fm.group(1).decode("utf-8", "replace")).name or filename
            data = body[:-2] if body.endswith(b"\r\n") else body
            break
        if not data:
            return self.send_json({"error": "فایلی ارسال نشد"}, 400)
        try:
            self.send_json(process_backup(data, filename))
        except Exception as e:
            self.send_json({"error": str(e)}, 500)

init_state()

if __name__ == "__main__":
    print(f"Holoo Viewer Pro: http://127.0.0.1:{PORT}")
    threading.Timer(1.0, lambda: webbrowser.open(f"http://127.0.0.1:{PORT}")).start()
    ThreadingHTTPServer(("127.0.0.1", PORT), Handler).serve_forever()
