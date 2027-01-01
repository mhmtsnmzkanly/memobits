#!/usr/bin/env python3
"""Verify the real native guest against a temporary database and loopback listener."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
import json
from pathlib import Path
import socket
import sqlite3
import struct
import subprocess
import tempfile
import time

import client
import policy


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--wasm", required=True, type=Path)
    parser.add_argument("--runtime", default="target/debug/mb-runtime")
    parser.add_argument("--soak", type=int, default=0, help="additional seconds of verified reads")
    args = parser.parse_args()
    if args.soak < 0:
        parser.error("negative soak time")
    runtime = str(Path(args.runtime).resolve())
    wasm = str(args.wasm.resolve())
    with tempfile.TemporaryDirectory(prefix="mb-stock-test-") as temp:
        root = Path(temp)
        db = root / "stock.sqlite"
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]

        def call(method, path, payload=None, expected=200):
            status, data = client.request(port, method, path, payload)
            assert status == expected, (status, data, path)
            return data

        def move(reference, amount, product=1, path="/orders", expected=200):
            return call("POST", path, {"reference": reference, "product": product, "amount": amount}, expected)

        def start(config):
            config_path = root / "policy.json"
            config_path.write_text(json.dumps(config))
            log = (root / "server.log").open("w")
            process = subprocess.Popen([runtime, "platform", wasm, "--policy", str(config_path)],
                                       stdout=log, stderr=subprocess.STDOUT)
            for _ in range(200):
                if process.poll() is not None:
                    log.close()
                    raise RuntimeError((root / "server.log").read_text())
                try:
                    client.request(port, "GET", "/products")
                    return process, log
                except OSError:
                    time.sleep(.05)
            process.terminate()
            process.wait()
            log.close()
            raise TimeoutError("listener did not start")

        def stop(process, log):
            try:
                if process.poll() is None:
                    try:
                        call("POST", "/shutdown", {"confirm": "shutdown"})
                        process.wait(timeout=10)
                    except (OSError, subprocess.TimeoutExpired):
                        process.terminate()
                        process.wait(timeout=10)
            finally:
                log.close()

        config = policy.policy(db, port)
        process, log = start(config)
        try:
            call("POST", "/shutdown", expected=400)
            call("POST", "/shutdown", {"confirm": "wrong"}, expected=400)
            assert json.loads(call("GET", "/products?limit=1&offset=1"))["rows"] == [[2, "Steel bracket", 50]]
            assert json.loads(call("GET", "/products?q=copper"))["rows"] == [[1, "Copper spool", 100]]
            assert json.loads(call("GET", "/orders"))["rows"] == []
            move("order-1", 7)
            move("order-1", 1, expected=409)
            move("too-large", 100, expected=409)
            move("unknown", 1, product=99, expected=409)
            move("negative", -1, expected=400)
            move("zero", 0, expected=400)
            move("restock", 3, path="/adjustments")
            move("bad-adjust", -1000, path="/adjustments", expected=409)
            call("GET", "/products?limit=51", expected=400)
            call("GET", "/missing", expected=404)
            call("PUT", "/products", expected=405)
            call("GET", "/export/999", expected=404)
            call("GET", "/export/2147483647", expected=404)
            call("GET", "/export/2147483648", expected=400)
            move("max-product", 1, product=2147483647, expected=409)
            move("overflow-product", 1, product=2147483648, expected=400)
            call("POST", "/orders", {"reference": "x" * 3000, "product": 1, "amount": 1}, 413)
            with socket.create_connection(("127.0.0.1", port), timeout=5) as sock:
                sock.sendall(b"GET /products HTTP/1.1\r\nHost: localhost\r\n\r\n")
            assert struct.unpack(">II", call("GET", "/export/1")) == (1, 96)

            def compete(i):
                return client.request(port, "POST", "/orders",
                                      {"reference": f"race-{i}", "product": 2, "amount": 40})[0]
            with ThreadPoolExecutor(max_workers=4) as pool:
                statuses = list(pool.map(compete, range(4)))
            assert sorted(statuses) == [200, 409, 409, 409], statuses
            assert struct.unpack(">II", call("GET", "/export/2")) == (2, 10)
            start_time = time.monotonic()
            for _ in range(10):
                call("GET", "/products")
            elapsed = time.monotonic() - start_time
            print(f"10 sequential GET /products in {elapsed:.3f}s ({10 / elapsed:.1f} requests/s)")
        finally:
            stop(process, log)
        assert process.returncode == 0, (process.returncode, (root / "server.log").read_text())
        with closing(sqlite3.connect(db)) as conn:
            assert conn.execute("SELECT sum(delta) FROM movements WHERE product=1").fetchone()[0] == 96
            assert conn.execute("SELECT count(*) FROM movements WHERE reference='order-1'").fetchone()[0] == 1
            assert conn.execute("SELECT count(*) FROM movements WHERE reference LIKE 'race-%'").fetchone()[0] == 1
            assert conn.execute("SELECT count(*) FROM movements WHERE reference IN ('too-large','bad-adjust','unknown')").fetchone()[0] == 0
        process, log = start(config)
        try:
            # Kill after acknowledgement without the application's shutdown path.
            move("acknowledged", 2, product=3)
            process.kill()
            process.wait(timeout=10)
        finally:
            stop(process, log)
        process, log = start(config)
        try:
            move("acknowledged", 2, product=3, expected=409)
            assert struct.unpack(">II", call("GET", "/export/3")) == (3, 18)
            started = time.monotonic()
            reads = 0
            times = []
            while time.monotonic() - started < args.soak:
                for _ in range(5 if reads % 60 == 0 else 1):
                    before = time.monotonic_ns()
                    assert struct.unpack(">II", call("GET", "/export/3")) == (3, 18)
                    times.append((time.monotonic_ns() - before) / 1e6)
                if reads % 60 == 0:
                    status = Path(f"/proc/{process.pid}/status")
                    rss = next((s for s in status.read_text().splitlines()
                                if s.startswith("VmRSS:")), None) if status.exists() else None
                    print(f"elapsed={time.monotonic() - started:.1f}s {rss}", flush=True)
                reads += 1
                time.sleep(1)
            if len(times) >= 100:
                times.sort()
                print(f"GET /export/3 n={len(times)} p50={times[(len(times)-1)//2]:.3f}ms "
                      f"p95={times[(95*len(times)-1)//100]:.3f}ms")
            call("POST", "/shutdown", {"confirm": "shutdown"})
            try:
                status, _ = client.request(port, "POST", "/orders",
                                           {"reference": "after-close", "product": 1, "amount": 1})
                raise AssertionError(f"Request admitted after shutdown: {status}")
            except OSError:
                pass
            assert process.wait(timeout=10) == 0
        finally:
            stop(process, log)
        with closing(sqlite3.connect(db)) as conn:
            assert conn.execute("SELECT count(*) FROM movements WHERE reference='after-close'").fetchone()[0] == 0
        process, log = start(config)
        try:
            assert struct.unpack(">II", call("GET", "/export/1")) == (1, 96)
            assert len(json.loads(call("GET", "/orders?product=2&limit=1"))["rows"]) == 1
        finally:
            stop(process, log)
        startup_broken = policy.policy(db, port)
        startup_broken["storage"]["statements"]["8"]["sql"] = "INSERT INTO missing_table VALUES (1)"
        startup_file = root / "startup-broken.json"
        startup_file.write_text(json.dumps(startup_broken))
        result = subprocess.run([runtime, "platform", wasm, "--policy", str(startup_file), "--exit-code"],
                                capture_output=True, timeout=20)
        assert result.returncode == 98, (result.returncode, result.stderr)
        broken = policy.policy(db, port)
        broken["storage"]["statements"]["4"]["sql"] = "SELECT ?1,?2,?3 FROM missing_table"
        broken["storage"]["statements"]["6"]["sql"] = "INSERT INTO missing_table VALUES (?1,?2,?3,?4)"
        process, log = start(broken)
        try:
            call("GET", "/products", expected=500)
            move("failed-write", 2, expected=500)
            assert struct.unpack(">II", call("GET", "/export/1")) == (1, 96)
        finally:
            stop(process, log)
        with closing(sqlite3.connect(db)) as conn:
            assert conn.execute("SELECT count(*) FROM movements WHERE reference='failed-write'").fetchone()[0] == 0
        process, log = start(config)
        try:
            move("failed-write", 2)
            assert struct.unpack(">II", call("GET", "/export/1")) == (1, 94)
        finally:
            stop(process, log)
        with closing(sqlite3.connect(db)) as conn:
            assert conn.execute("PRAGMA integrity_check").fetchall() == [("ok",)]
            assert conn.execute("SELECT count(*) FROM movements WHERE reference='acknowledged'").fetchone() == (1,)
    print("Stock REST, validation, limits, contention, persistence, binary export and DB failure passed")


if __name__ == "__main__":
    main()
