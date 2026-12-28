"""Compile and exercise real native, browser and portable guests on loopback."""
from contextlib import contextmanager
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import hashlib
import json
import os
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading

HERE = Path(__file__).resolve().parent
WEB = HERE.parent / "web" / "platform"
MB = Path(os.environ.get("MEMOBITS_MB", HERE.parents[2] / "target/debug/mb"))
RUNTIME = MB.with_name("mb-runtime" + MB.suffix)


class Handler(SimpleHTTPRequestHandler):
    extensions_map = {**SimpleHTTPRequestHandler.extensions_map, ".mjs": "text/javascript"}

    def do_GET(self):
        if self.path == "/stock.txt":
            self.server.stock_requested.set()
        super().do_GET()

    def log_message(self, *args):
        pass


@contextmanager
def serve(root, stock_requested=None):
    handler = partial(Handler, directory=str(root))
    with ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
        server.stock_requested = stock_requested or threading.Event()
        thread = threading.Thread(target=server.serve_forever)
        thread.start()
        try:
            yield "http://127.0.0.1:%d/" % server.server_port
        finally:
            server.shutdown()
            thread.join()


def run(*args):
    subprocess.run(list(map(str, args)), check=True, timeout=60)


def policy(path, config):
    path.write_text(json.dumps(config), encoding="utf-8")
    return path


def guest(tool, wasm, config, engine, expected=42):
    result = subprocess.run([tool, "platform", wasm, "--policy", config, "--engine", engine],
                            capture_output=True, text=True, timeout=20)
    assert result.returncode == 0 and result.stdout.strip() == f"Result: i32({expected})", result
    print(engine, wasm.name, result.stdout.strip())


def verify_stream(site, cases):
    (site / "blank.html").write_text("<!doctype html><body></body>")
    wasm = site / "app.wasm"
    digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
    private = site.with_suffix(".json")
    with serve(site) as base:
        cfg = json.loads((site / "policy.json").read_text())
        cfg.update(origins=[base.rstrip("/")], endpoints={"1": base + "stock.txt"}, idleMs=3000)
        for records, count in cases:
            (site / "stock.txt").write_bytes(records)
            cfg["stopOnResult"] = count
            for tool, engine in [(MB, "wasmi"), (RUNTIME, "wasmtime")]:
                guest(tool, wasm, policy(private, cfg), engine, count)
            run("node", HERE / "verify.cjs", "stream", base, digest, count)
        cfg.update(grants=["network"], stopOnResult=-1)
        for tool, engine in [(MB, "wasmi"), (RUNTIME, "wasmtime")]:
            guest(tool, wasm, policy(private, cfg), engine, -1)
        public = site / "policy.json"
        browser = json.loads(public.read_text())
        browser["grants"] = ["network"]
        public.write_text(json.dumps(browser))
        run("node", HERE / "verify.cjs", "stream", base, digest, -1)
        assert hashlib.sha256(wasm.read_bytes()).hexdigest() == digest


def verify(root):
    for app in ["files", "process", "backend", "echo", "ledger"]:
        run(sys.executable, HERE / "build.py", HERE / app, root / (app + ".wasm"))
    for app in ["inventory", "dashboard", "viewer", "messages", "csv", "studio", "cabinet", "bulletin"]:
        run(sys.executable, WEB / "build.py", HERE / app, root / app)
    run(sys.executable, WEB / "build.py", WEB / "advanced-hardware", root / "devices")
    with serve(root / "devices") as base:
        run("node", HERE / "verify.cjs", "devices", base)
    site = root / "inventory"
    (site / "blank.html").write_text("<!doctype html><body></body>")
    wasm = site / "app.wasm"
    digest = hashlib.sha256(wasm.read_bytes()).hexdigest()
    requested = threading.Event()
    with serve(site, requested) as base:
        cfg = json.loads((site / "policy.json").read_text())
        cfg.update(origins=[base.rstrip("/")], endpoints={"1":base + "stock.txt"}, stopOnResult=42, idleMs=3000)
        cfg["storage"]["path"] = str(root / "inventory.sqlite")
        for tool, engine in [(MB, "wasmi"), (RUNTIME, "wasmtime")]:
            guest(tool, wasm, policy(root / "inventory.json", cfg), engine)
            assert hashlib.sha256(wasm.read_bytes()).hexdigest() == digest
            with sqlite3.connect(cfg["storage"]["path"]) as db:
                assert db.execute("SELECT value FROM mb_values WHERE key=7").fetchone()[0] == bytes([12,0,30,0])
            db.close()
        run("node", HERE / "verify.cjs", "stock", base, digest)
        assert requested.is_set()
        requested.clear()
        # A denied request must not reach the endpoint, even with the timer granted.
        cfg.update(grants=["timer", "storage"], stopOnResult=-1)
        cfg["storage"]["path"] = str(root / "denied.sqlite")
        for tool, engine in [(MB, "wasmi"), (RUNTIME, "wasmtime")]:
            guest(tool, wasm, policy(root / "inventory-denied.json", cfg), engine, -1)
        run("node", HERE / "verify.cjs", "stock-denied", base, digest)
        assert not requested.is_set()
        with sqlite3.connect(cfg["storage"]["path"]) as db:
            assert db.execute("SELECT COUNT(*) FROM mb_values WHERE key=7").fetchone() == (0,)
        db.close()
        assert hashlib.sha256(wasm.read_bytes()).hexdigest() == digest

    run("node", HERE / "csv-check.cjs", root / "csv" / "app.wasm")
    # Small records, invalid fields and records spanning the maximum pull.
    # HTTP can split the input further. The controlled replay checks every split.
    cases = [
        (b"101,12\n102,30\n" * 80000, 160000),
        (b"1,2\n", 1),
        (b"12,2\n", 1),
        (b"123,2\n", 1),
        (b"42,a\n", -2),
        (b",1\n", -2),
        (b"1,\n", -2),
        (b"42,0", -3),
        (b"1,2\n1", -3),
        (b"1" * 65535 + b",2\n", 1),
        (b"1" * 65536 + b",2\n", 1),
        (b"1" * 65534 + b",2\n", 1),
    ]
    verify_stream(root / "csv", cases)
    run(sys.executable, WEB / "build.py", HERE / "fixtures/wire-word", root / "wire-word")
    payload = bytes([0, 255, 128, 65, 53])
    verify_stream(root / "wire-word", [
        (b"", -2), (payload, 42), (payload[:-1], -2), (payload + b"x", -2), (b"x" + payload[1:], -2),
    ])

    cfg = json.loads((HERE / "ledger/policy.json").read_text())
    cfg["storage"]["path"] = str(root / "ledger.sqlite")
    for engine in ["wasmi", "wasmtime"]:
        guest(RUNTIME, root / "ledger.wasm", policy(root / "ledger-policy.json", cfg), engine)
    del cfg["storage"]["statements"]["2"]
    guest(MB, root / "ledger.wasm", policy(root / "ledger-policy.json", cfg), "wasmi", -1)

    with serve(root / "cabinet") as base:
        run("node", HERE / "verify.cjs", "cabinet", base)

    with serve(root / "studio") as base:
        run("node", HERE / "verify.cjs", "studio", base)

    with serve(root / "viewer") as base:
        run("node", HERE / "verify.cjs", "viewer", base)

    with serve(root / "messages") as base:
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            address = "127.0.0.1:%d" % sock.getsockname()[1]
        server_cfg = json.loads((HERE / "echo/policy.json").read_text())
        server_cfg["nativeNetwork"]["routes"]["1"].update(address=address, wsOrigin=base.rstrip("/"))
        path = root / "messages/policy.json"
        cfg = json.loads(path.read_text())
        cfg.update(origins=["http://" + address], sockets={"1":"ws://" + address + "/messages"})
        policy(path, cfg)
        with subprocess.Popen([MB, "platform", root / "echo.wasm", "--policy",
                               policy(root / "echo-policy.json", server_cfg)],
                              stdout=subprocess.PIPE, text=True) as backend:
            try:
                run("node", HERE / "verify.cjs", "messages", base)
                assert backend.communicate(timeout=5)[0].strip() == "Result: i32(42)"
                assert backend.returncode == 0
            finally:
                if backend.poll() is None:
                    backend.kill()

    data = root / "workspace"
    data.mkdir()
    payload = bytes(range(256)) * 8193
    (data / "input.bin").write_bytes(payload)
    cfg = {"grants":["files"], "dirs":{"1":{"path":str(data), "read":True, "write":True}}}
    for engine in ["wasmi", "wasmtime"]:
        guest(MB, root / "files.wasm", policy(root / "files-policy.json", cfg), engine)
        assert (data / "output.bin").read_bytes() == payload
        guest(MB, root / "files.wasm", root / "files-policy.json", engine, -1)
        assert (data / "output.bin").read_bytes() == payload
        (data / "output.bin").unlink()
        guest(MB, root / "files.wasm", policy(root / "deny.json", {"grants":[]}), engine, -1)
    cfg["grants"].append("process")
    cfg["commands"] = {"1":{"path":sys.executable, "args":["-I","-c","import sys; sys.stdout.buffer.write(sys.stdin.buffer.read().upper())"]}}
    guest(RUNTIME, root / "process.wasm", policy(root / "child.json", cfg), "wasmi")
    assert (data / "result.txt").read_bytes() == b"WAREHOUSE"

    with serve(root / "dashboard") as base:
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        server_cfg = json.loads((HERE / "backend/policy.json").read_text())
        address = "127.0.0.1:%d" % port
        server_cfg["nativeNetwork"]["routes"]["1"].update(address=address, corsOrigin=base.rstrip("/"))
        server_cfg["storage"]["path"] = str(root / "server.sqlite")
        dashboard = root / "dashboard/policy.json"
        config = json.loads(dashboard.read_text())
        config.update(origins=["http://" + address], endpoints={"1":"http://" + address + "/stock"})
        policy(dashboard, config)
        (root / "dashboard/blank.html").write_text("<!doctype html><body></body>")
        run("node", HERE / "verify.cjs", "dashboard-denied", base)
        server_policy = policy(root / "backend-policy.json", server_cfg)
        for engine, count in [("wasmi","42"),("wasmtime","57")]:
            if engine == "wasmtime":
                with sqlite3.connect(server_cfg["storage"]["path"]) as db:
                    db.execute("UPDATE mb_values SET value=? WHERE key=7", (b"57",))
                db.close()
            with subprocess.Popen([RUNTIME, "platform", root / "backend.wasm", "--policy", server_policy,
                                   "--engine", engine], stdout=subprocess.PIPE, text=True) as backend:
                try:
                    run("node", HERE / "verify.cjs", "dashboard", base, count)
                    assert backend.communicate(timeout=5)[0].strip() == "Result: i32(42)"
                    assert backend.returncode == 0
                finally:
                    if backend.poll() is None:
                        backend.kill()

    with serve(root / "bulletin") as base:
        run("node", HERE / "verify.cjs", "bulletin", base)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions execute")
    with tempfile.TemporaryDirectory(prefix="mb-cross-host-") as tmp:
        verify(Path(tmp))
