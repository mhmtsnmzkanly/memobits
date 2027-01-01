"""Local-only bridge. Use one persistent origin per stock-service database."""
import argparse
from contextlib import closing, contextmanager
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
SERVICE = HERE.parent / "stock-service"
sys.path.insert(0, str(SERVICE))
import client
import policy
import ledger


class Bridge(BaseHTTPRequestHandler):
    def reply(self, status, body=b"", mime="application/json"):
        self.send_response(status)
        self.send_header("Content-Type", mime)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.send_header("Cross-Origin-Resource-Policy", "same-origin")
        self.send_header("Content-Security-Policy", "default-src 'self'; script-src 'self' 'wasm-unsafe-eval'; frame-ancestors 'none'")
        self.end_headers()
        self.wfile.write(body)

    def allowed(self):
        host = f"127.0.0.1:{self.server.server_port}"
        return (self.headers.get("Host") == host and
                self.headers.get("Origin", "http://" + host if self.command == "GET" else "") == "http://" + host)

    def rows(self, path):
        status, body = client.request(self.server.backend, "GET", path)
        if status != 200:
            raise ValueError("Service unavailable")
        return json.loads(body)["rows"]

    def snapshot(self, result):
        payload = {"rows": self.rows("/products"), "result": result}
        self.reply(200, json.dumps(payload).encode())

    def do_GET(self):
        if not self.allowed():
            return self.reply(403)
        if self.path in self.server.files:
            return self.reply(200, *self.server.files[self.path])
        if self.path != "/stock":
            return self.reply(404)
        try:
            self.snapshot("read")
        except (OSError, ValueError, KeyError, sqlite3.Error):
            self.reply(503)

    def do_POST(self):
        if not self.allowed() or self.path != "/order" or self.headers.get("Content-Type") != "application/json":
            return self.reply(403)
        try:
            count = int(self.headers.get("Content-Length", "0"))
            if not 1 <= count <= 256:
                return self.reply(400)
            order = json.loads(self.rfile.read(count))
            if (type(order) is not dict or set(order) != {"reference", "product", "amount"}
                    or not re.fullmatch(r"local-[0-9a-f-]{36}", order["reference"])
                    or type(order["amount"]) is not int or type(order["product"]) is not int
                    or not 1 <= order["product"] <= 3 or not 1 <= order["amount"] <= 1000000):
                return self.reply(400)
        except (TypeError, ValueError):
            return self.reply(400)
        try:
            status, _ = client.request(self.server.backend, "POST", "/orders", order)
            if status == 200:
                return self.snapshot("accepted")
            if status != 409:
                return self.reply(503)
            # A duplicate and insufficient stock both produce 409. Only a
            # confirmed match can retire the operation without operator review.
            if self.server.database:
                with closing(ledger.connect(self.server.database)) as db:
                    found = db.execute(
                        "SELECT product,-delta,kind FROM movements WHERE reference=?",
                        (order["reference"],)).fetchone()
                if found == (order["product"], order["amount"], "order"):
                    return self.snapshot("replayed")
                if found:
                    return self.reply(409, b'{"result":"identity conflict"}')
                return self.reply(409, b'{"result":"insufficient stock"}')
            for offset in range(0, 500, 50):
                rows = self.rows(f"/orders?limit=50&offset={offset}")
                for _, ref, product, amount in rows:
                    if ref == order["reference"]:
                        if (product, amount) == (order["product"], order["amount"]):
                            return self.snapshot("replayed")
                        return self.reply(409, b'{"result":"identity conflict"}')
                if len(rows) < 50:
                    break
            self.reply(409, b'{"result":"insufficient stock or unconfirmed reference"}')
        except (OSError, ValueError, KeyError, sqlite3.Error):
            self.reply(503)


@contextmanager
def service(tmp, database):
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        backend = sock.getsockname()[1]
    wasm = tmp / "stock.wasm"
    if not wasm.exists():
        subprocess.run([sys.executable, ROOT / "examples/libraries/mb-http/build.py", SERVICE, wasm], check=True)
    if database.exists():
        with closing(ledger.connect(database)) as db:
            ledger.validate(db)
    config = tmp / "policy.json"
    config.write_text(json.dumps(policy.policy(database, backend)))
    proc = subprocess.Popen([os.getenv("MEMOBITS_RUNTIME", ROOT / "target/debug/mb-runtime"),
                             "platform", wasm, "--policy", config])
    try:
        for _ in range(150):
            if proc.poll() is not None:
                raise RuntimeError("Service failed")
            try:
                if client.request(backend, "GET", "/products")[0] == 200:
                    break
            except OSError:
                pass
            time.sleep(.05)
        else:
            raise RuntimeError("Service startup timeout")
        yield backend, proc
    finally:
        if proc.poll() is None:
            proc.terminate()
            proc.wait(timeout=10)


def main():
    parser = argparse.ArgumentParser()
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--database", type=Path, help="launch a private native service using this persistent file")
    parser.add_argument("--port", type=int, default=18181)
    mode.add_argument("--backend", type=int, default=18082)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        app = work / "ledger.wasm"
        subprocess.run([os.getenv("MEMOBITS_MB", ROOT / "target/release/mb"), "build", "--core",
                        "--lib", "--project", HERE / "project.toml", "--output", app], check=True)
        with ThreadingHTTPServer(("127.0.0.1", 0 if args.verify else args.port), Bridge) as server:
            server.files = {"/": ((HERE / "index.html").read_bytes(), "text/html; charset=utf-8"),
                            "/ledger.wasm": (app.read_bytes(), "application/wasm"),
                            "/sdk.mjs": ((ROOT / "crates/memobits-runner/web/list-session.mjs").read_bytes(), "text/javascript")}
            for name in ["client.mjs", "offline.js", "layout.css"]:
                server.files["/" + name] = ((HERE / name).read_bytes(), "text/css" if name.endswith(".css") else "text/javascript")
            url = f"http://127.0.0.1:{server.server_port}/"
            server.database = args.database
            if args.database:
                with service(work, args.database.resolve()) as (backend, proc):
                    server.backend = backend
                    print(url, flush=True)
                    server.timeout = 1
                    while proc.poll() is None:
                        server.handle_request()
                return
            if not args.verify:
                server.backend = args.backend
                print(url, flush=True)
                server.serve_forever()
                return
            database = work / "db.sqlite"
            server.database = database
            with service(work, database) as (backend, proc):
                server.backend = backend
                threading.Thread(target=server.serve_forever, daemon=True).start()
                try:
                    subprocess.run(["node", HERE / "verify.cjs", url, str(backend), str(work)], check=True, timeout=90)
                finally:
                    server.shutdown()
            with service(work, database) as (backend, proc):
                status, body = client.request(backend, "GET", "/orders")
                if status != 200 or len(json.loads(body)["rows"]) != 5:
                    raise RuntimeError("Restart did not preserve orders")
                print("Native restart preserved five orders")


if __name__ == "__main__":
    try:
        main()
    except KeyboardInterrupt:
        pass
