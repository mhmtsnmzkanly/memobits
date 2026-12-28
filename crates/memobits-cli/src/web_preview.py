"""Embedded by mb serve. A request can select a snapshot key, never a local path."""
import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import stat
import sys
import threading

MODULES = """http-response audio jobs job-worker advanced broker gpu graphics services system
             ui session transport worker boot host isolated-limits""".split()
REQUIRED = {"index.html", "app.wasm", "app.web.json", "policy.json"} | {x + ".mjs" for x in MODULES}
TYPES = {
    "html": "text/html; charset=utf-8", "js": "text/javascript", "mjs": "text/javascript",
    "json": "application/json", "webmanifest": "application/manifest+json",
    "wasm": "application/wasm", "txt": "text/plain; charset=utf-8", "png": "image/png",
    "jpeg": "image/jpeg", "jpg": "image/jpeg", "webp": "image/webp",
    "mp3": "audio/mpeg", "wav": "audio/wav", "ogg": "audio/ogg",
    "mp4": "video/mp4", "webm": "video/webm",
}


def allowed(name):
    return (name in REQUIRED or name in {"manifest.webmanifest", "offline.js"}
            or re.fullmatch(r"job-[1-9][0-9]{0,5}\.(?:wasm|web\.json)", name)
            or (name.lower() != "app.json" and re.fullmatch(
                r"[A-Za-z0-9_-]+\.(?:txt|json|png|jpeg|jpg|webp|mp3|wav|ogg|mp4|webm)",
                name, re.ASCII | re.IGNORECASE)))


def checked_stat(path):
    info = path.lstat()
    if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
        raise ValueError("links and Windows reparse points are not allowed")
    return info


def read(path, limit):
    before = checked_stat(path)
    if not stat.S_ISREG(before.st_mode) or before.st_nlink != 1 or before.st_size > limit:
        raise ValueError("expected a regular, unlinked file within the preview size limit")
    with path.open("rb") as stream:
        if not os.path.samestat(before, os.fstat(stream.fileno())):
            raise ValueError("file changed during preview setup")
        data = stream.read(before.st_size + 1)
        if len(data) != before.st_size:
            raise ValueError("file size changed during preview setup")
        return data


def snapshot(root):
    if not stat.S_ISDIR(checked_stat(root).st_mode):
        raise ValueError("expected a Web build directory")
    listing = json.loads(read(root / ".mb-preview.json", 1024 * 1024))
    if not isinstance(listing, dict) or not REQUIRED.issubset(listing) or len(listing) > 4096:
        raise ValueError("expected the output of mb build --web with at most 4096 files")
    names = {p.name for p in root.iterdir() if p.name in listing}
    remaining = 128 * 1024 * 1024
    result = {}
    for name, digest in listing.items():
        if name not in names or not allowed(name):
            raise ValueError("invalid preview inventory")
        data = read(root / name, remaining)
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError("Web output changed. Rebuild before previewing.")
        remaining -= len(data)
        result["/" + name] = (TYPES[name.rsplit(".", 1)[1].lower()], data)
    result["/"] = result["/index.html"]
    return result


class LoopbackServer(ThreadingHTTPServer):
    # On Windows SO_REUSEADDR can admit a second listener on the same port.
    allow_reuse_address = os.name != "nt"


class Preview(BaseHTTPRequestHandler):
    server_version = "Memobits"
    sys_version = ""
    timeout = 5

    def log_message(self, *args):
        pass

    def do_GET(self):
        port = self.server.server_port
        hosts = self.headers.get_all("Host", [])
        if hosts != [f"127.0.0.1:{port}"] and not (port == 80 and hosts == ["127.0.0.1"]):
            self.send_error(403)
            return
        # BaseHTTPRequestHandler can collapse leading slashes. Check the
        # original target too. No URL decoding or filesystem translation.
        parts = self.requestline.split(" ")
        if len(parts) != 3 or parts[1] != self.path:
            self.send_error(400)
            return
        item = self.server.files.get(self.path.partition("?")[0])
        if item is None:
            self.send_error(404)
            return
        content_type, data = item
        self.send_response(200)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.end_headers()
        if self.command == "GET":
            self.wfile.write(data)

    do_HEAD = do_GET


def stop_on_eof(server):
    try:
        os.read(0, 1)
    except OSError:
        pass  # Windows can report a closed pipe as a read error.
    server.shutdown()


def main():
    files = snapshot(Path(sys.argv[1]))
    with LoopbackServer(("127.0.0.1", int(sys.argv[2])), Preview) as server:
        server.files = files
        threading.Thread(target=stop_on_eof, args=(server,), daemon=True).start()
        print(f"http://127.0.0.1:{server.server_port}/", flush=True)
        server.serve_forever(poll_interval=0.1)


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
    except (OSError, ValueError, RecursionError) as error:
        sys.exit(f"Web preview failed: {error}")
