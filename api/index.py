import sys
from http.server import BaseHTTPRequestHandler  # noqa: F401
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from app import Handler


class handler(Handler):
    pass