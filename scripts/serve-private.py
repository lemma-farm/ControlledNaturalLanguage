#!/usr/bin/env python3
"""Read-only, loopback-only server for the private proof reader (Python 3.9+)."""
import argparse
import os
import re
import shutil
import stat
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HOST = "127.0.0.1"
START = "/?local=1&formal=1&left=typed&right=lean#U03.T01"

# Keep the offline data bundles on disk. HTTP uses the two JSON indexes and
# loads the selected source and its illustrations separately.
FILES = frozenset("""
index.html style.css alignment.js lean-pane.js executable-pane.js reader.js
catalog.json vocabulary.json sources.json .local/index.json .local/editions.json
vendor/katex.min.css vendor/katex.min.js
parser/math.js parser/domain.js parser/binders.js parser/arithmetic.js
parser/english.js parser/calc.js parser/hints.js parser/corpus.js parser/inspect.js
parser/coverage.json parser/grammar.md controlled-english.html
roundtrip.html roundtrip.css roundtrip.js experiments/roundtrip.json
experiments/Bolzano.lean experiments/picard/Picard.lean experiments/picard/reading.json
experiments/Bolzano.surface.json experiments/projection.json experiments/presentation.json
experiments/ProseHint.lean experiments/reverse.cjs experiments/roundtrip.cjs experiments/project.cjs
evaluation/index.html evaluation/translate.html evaluation/compiler.js evaluation/translate.js evaluation/typeset.js
evaluation/offline-status.js evaluation/status.json evaluation/published.js evaluation/split.json
evaluation/example.cnl evaluation/example.lean evaluation/language.cjs evaluation/map.cjs
evaluation/lean/GapCheck.lean evaluation/freeze.cjs evaluation/check-counterexample.cjs
grammar/index.html grammar/recovery.html grammar/inventory.json grammar/recovery.json
grammar/hand-review.json scripts/inventory.cjs scripts/recovery.cjs
tests/math.cjs tests/hints.cjs tests/calc.cjs
""".split())
ASSETS = re.compile(
    r"(?:definitions|proofs|fallbacks|\.local/proofs)/[UGR][0-9]{2}\.json"
    r"|(?:provenance|\.local/notes)/[UGR][0-9]{2}\.md"
    r"|(?:\.local/)?figures/[UGR][0-9]{2}-[A-Za-z0-9_-]+\.png"
    r"|\.local/pages/[UGR][0-9]{2}-[0-9]+\.png"
    r"|vendor/fonts/KaTeX_[A-Za-z0-9_-]+\.woff2"
    r"|evaluation/(?:results/[a-z0-9-]+|freeze-(?:test|validation))\.json"
    r"|evaluation/editions/[UGR][0-9]{2}/(?:reader\.json|(?:base|expanded)\.(?:cnl|lean|checked\.lean|goals\.json))"
)
INDEX = {"/": "index.html", "/evaluation/": "evaluation/index.html", "/grammar/": "grammar/index.html"}
TYPES = {".html": "text/html", ".js": "text/javascript", ".json": "application/json",
         ".css": "text/css", ".png": "image/png", ".woff2": "font/woff2"}


def open_asset(name):
    """Reject symlinks in every component, including if changed during a request."""
    if name not in FILES and not ASSETS.fullmatch(name):
        raise FileNotFoundError
    parts = name.split("/")
    flags = os.O_RDONLY | os.O_NOFOLLOW
    directory = os.open(ROOT, flags | os.O_DIRECTORY)
    try:
        for component in parts[:-1]:
            child = os.open(component, flags | os.O_DIRECTORY, dir_fd=directory)
            os.close(directory)
            directory = child
        fd = os.open(parts[-1], flags | os.O_NONBLOCK, dir_fd=directory)
    finally:
        os.close(directory)
    if not stat.S_ISREG(os.fstat(fd).st_mode):
        os.close(fd)
        raise FileNotFoundError
    return os.fdopen(fd, "rb")


class Reader(BaseHTTPRequestHandler):
    def log_message(self, *args):
        # Private URLs, including document IDs, do not belong in access logs.
        pass

    def end_headers(self):
        self.send_header("Cache-Control", "no-store")
        self.send_header("Referrer-Policy", "no-referrer")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("X-Frame-Options", "DENY")
        super().end_headers()

    def do_HEAD(self):
        self.do_GET()

    def do_GET(self):
        port = self.server.server_port
        expected_host = HOST if port == 80 else f"{HOST}:{port}"
        if self.headers.get_all("Host") != [expected_host]:
            return self.send_error(403)
        path, _, query = self.path.partition("?")
        # A link in a document may open the reader in a new tab. Do not allow
        # cross-site requests to the data or embedding the reader in a frame.
        entry_link = (path in ("/", "/index.html", "/Local-reader.html")
                      and self.headers.get("Sec-Fetch-Mode") == "navigate"
                      and self.headers.get("Sec-Fetch-Dest") == "document")
        if not entry_link and self.headers.get("Sec-Fetch-Site") not in (None, "none", "same-origin"):
            return self.send_error(403)
        if (path == "/" and not query) or path == "/Local-reader.html":
            self.send_response(302)
            self.send_header("Location", START)
            self.send_header("Content-Length", "0")
            self.end_headers()
            return
        if not path.startswith("/"):
            return self.send_error(404)
        # All published paths are ASCII. Never decode or normalize user paths.
        name = INDEX.get(path, path[1:])
        try:
            stream = open_asset(name)
        except OSError:
            return self.send_error(404)
        with stream:
            ext = Path(name).suffix
            mime = TYPES.get(ext, "text/plain")
            if ext not in (".png", ".woff2"):
                mime += "; charset=utf-8"
            self.send_response(200)
            self.send_header("Content-Type", mime)
            self.send_header("Content-Length", str(os.fstat(stream.fileno()).st_size))
            self.end_headers()
            if self.command == "GET":
                try:
                    shutil.copyfileobj(stream, self.wfile)
                except (BrokenPipeError, ConnectionResetError):
                    pass


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--port", type=int, default=4187, help="TCP port (default 4187, 0 picks a free port)")
    args = parser.parse_args()
    if not 0 <= args.port <= 65535:
        parser.error("port must be between 0 and 65535")
    for name in ("index.html", ".local/index.json", ".local/editions.json"):
        try:
            with open_asset(name):
                pass
        except OSError:
            parser.error(f"Cannot read {name}. Run this in the prepared private checkout.")
    ThreadingHTTPServer.request_queue_size = 64
    try:
        server = ThreadingHTTPServer((HOST, args.port), Reader)
    except OSError as err:
        parser.error(f"Cannot listen on {HOST}:{args.port} ({err}). Try --port 0.")
    with server:
        print(f"Private reader: http://{HOST}:{server.server_port}{START}", flush=True)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass


if __name__ == "__main__":
    main()
