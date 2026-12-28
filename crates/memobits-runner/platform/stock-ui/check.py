"""Build a private native fixture and exercise the standalone browser client."""
from pathlib import Path
import hashlib
import json
import socket
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verify import MB, RUNTIME, policy, run, serve

if not __debug__:
    raise SystemExit("Run without -O")

with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    src = root / "src"
    src.mkdir()
    (src / "main.mb").write_text("use stock;\nfn main() -> i32 { 0 }\n")
    (src / "stock.mb").write_bytes((HERE.parent / "inventory/src/stock.mb").read_bytes())
    (root / "project.toml").write_text('[package]\nname = "stock-tests"\n[host.cli]\nentry = "main::main"\n')
    run(MB, "test", "--project", root / "project.toml")
    site = root / "site"
    run(sys.executable, HERE / "build.py", site)
    run(sys.executable, HERE.parent / "build.py", HERE.parent / "backend", root / "backend.wasm")
    with serve(site) as base:
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            address = "127.0.0.1:%d" % sock.getsockname()[1]
        cfg = json.loads((HERE.parent / "backend/policy.json").read_text())
        cfg["nativeNetwork"]["routes"]["1"].update(address=address, corsOrigin=base.rstrip("/"))
        cfg["storage"]["path"] = str(root / "backend.sqlite")
        private = policy(root / "server-policy.json", cfg)
        (site / "blank.html").write_text("<!doctype html><body></body>")
        digest = hashlib.sha256((site / "app.wasm").read_bytes()).hexdigest()
        with subprocess.Popen([RUNTIME, "platform", root / "backend.wasm", "--policy", private],
                              stdout=subprocess.PIPE, text=True) as server:
            try:
                run("node", HERE / "check.cjs", base, "http://" + address, digest)
                assert server.communicate(timeout=5)[0].strip() == "Result: i32(42)"
                assert server.returncode == 0
            finally:
                if server.poll() is None:
                    server.kill()
