"""Serve Ganita Pramana locally with correct JavaScript MIME types."""

from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

SITE = Path(__file__).resolve().parents[1] / "site"


class Handler(SimpleHTTPRequestHandler):
    extensions_map = {
        **SimpleHTTPRequestHandler.extensions_map,
        ".js": "text/javascript",
        ".mjs": "text/javascript",
        ".json": "application/json",
        ".css": "text/css",
        ".html": "text/html; charset=utf-8",
    }

    def __init__(self, *args, **kwargs):
        super().__init__(*args, directory=str(SITE), **kwargs)


if __name__ == "__main__":
    with ThreadingHTTPServer(("127.0.0.1", 8001), Handler) as server:
        print("Ganita Pramana: http://127.0.0.1:8001/", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass