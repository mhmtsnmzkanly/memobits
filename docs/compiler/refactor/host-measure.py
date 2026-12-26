"""Measure real event sessions using two existing guests on loopback."""
import argparse
import functools
import hashlib
import http.server
import json
import os
from pathlib import Path
import statistics
import subprocess
import tempfile
import threading
import time

from compiler_cost import heap

ROOT = Path(__file__).resolve().parents[3]
RUNNER = ROOT / "crates/memobits-runner"
MB = Path(os.environ.setdefault("MEMOBITS_MB", str(ROOT / "target/release/mb")))
RUNTIME = Path(os.environ.get("MEMOBITS_RUNTIME", ROOT / "target/release/mb-runtime"))
os.environ.setdefault("MEMOBITS_DESCRIPTOR", str(ROOT / "target/release/examples/web_descriptor"))
CSV_PAIR = b"101,12\n102,30\n"


class Handler(http.server.SimpleHTTPRequestHandler):
    extensions_map = {**http.server.SimpleHTTPRequestHandler.extensions_map, ".mjs": "text/javascript"}

    def log_message(self, *args):
        pass


def measure(site, base, policy, config, guest):
    csv = guest == "csv"
    repeats = 80000
    expected = 2 * repeats if csv else 42
    warmups, trials = (3, 10) if csv else (5, 30)
    if csv:
        (site / "stock.txt").write_bytes(CSV_PAIR * repeats)
    else:
        config["storage"]["path"] = str(policy.with_suffix(".sqlite"))
    config.update(origins=[base.rstrip("/")], endpoints={"1": base + "stock.txt"},
                  stopOnResult=expected, idleMs=3000)
    policy.write_text(json.dumps(config))
    engines = [(MB, "wasmi"), (RUNTIME, "wasmtime")]
    for tool, engine in engines:
        cmd = [tool, "platform", site / "app.wasm", "--policy", policy, "--engine", engine]
        times = []
        for i in range(warmups + trials):
            start = time.perf_counter_ns()
            p = subprocess.run(cmd, capture_output=True, text=True, check=True, timeout=60)
            elapsed = (time.perf_counter_ns() - start) / 1e6
            if p.stdout.strip() != f"Result: i32({expected})":
                raise RuntimeError(p.stdout)
            if i >= warmups:
                times.append(elapsed)
        row = dict(guest=guest, engine=engine, trials_ms=times)
        if csv:
            row.update(median_ms=statistics.median(times),
                       MiB_s=len(CSV_PAIR)*repeats/1048576*1000/statistics.median(times))
        else:
            row.update(p50_ms=sorted(times)[14], p95_ms=sorted(times)[28])
        print(json.dumps(row), flush=True)
    if not csv:
        script = Path(__file__).with_name("host-latency.cjs")
        subprocess.run(["node", script, base], check=True, timeout=120)
        return
    for n in (1, repeats):
        (site / "stock.txt").write_bytes(CSV_PAIR * n)
        config["stopOnResult"] = 2 * n
        policy.write_text(json.dumps(config))
        for tool, engine in engines:
            cmd = [tool, "platform", site / "app.wasm", "--policy", policy, "--engine", engine]
            print(json.dumps(dict(engine=engine, rows=2*n,
                                  heap=heap(cmd, f"Result: i32({2*n})"))), flush=True)


def run(guest, runner=RUNNER):
    with tempfile.TemporaryDirectory() as tmp:
        site = Path(tmp) / "site"
        subprocess.run(["python3", runner / "web/platform/build.py",
                        runner / "platform" / guest, site], check=True, stdout=subprocess.DEVNULL)
        digest = hashlib.sha256((site / "app.wasm").read_bytes()).hexdigest()
        if digest != json.loads((site / "app.web.json").read_text())["sha256"]:
            raise RuntimeError("descriptor hash mismatch")
        print(json.dumps(dict(guest=guest, sha256=digest)), flush=True)
        (site / "blank.html").write_text("<!doctype html><body></body>")
        handler = functools.partial(Handler, directory=str(site))
        with http.server.ThreadingHTTPServer(("127.0.0.1", 0), handler) as server:
            thread = threading.Thread(target=server.serve_forever)
            thread.start()
            try:
                base = f"http://127.0.0.1:{server.server_port}/"
                config = json.loads((site / "policy.json").read_text())
                measure(site, base, Path(tmp) / "policy.json", config, guest)
            finally:
                server.shutdown()
                thread.join()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--guest-runner", type=Path, default=RUNNER,
                        help="Trusted memobits-runner source tree containing the guest and SDK")
    parser.add_argument("--csv-only", action="store_true")
    args = parser.parse_args()
    if not args.csv_only:
        run("inventory", args.guest_runner)
    run("csv", args.guest_runner)
