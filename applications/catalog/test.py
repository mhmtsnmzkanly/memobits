#!/usr/bin/env python3
"""Real loopback, SQLite and Chromium regression test."""
import argparse
import importlib.util
import json
from pathlib import Path
import secrets
import re
import socket
import sqlite3
import subprocess
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
spec = importlib.util.spec_from_file_location("catalog_policy", HERE / "policy.py")
policy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(policy)


def free_port():
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        return sock.getsockname()[1]


def run(wasm, runtime, work, screenshot, http_only=False):
    port = free_port()
    origin = f"http://127.0.0.1:{port}"
    key = secrets.token_hex(32)
    database = work / "catalog.sqlite"
    policy_file = work / "policy.json"
    policy_file.write_text(json.dumps(policy.policy(database, port, key)))
    policy_file.chmod(0o600)

    def request(path, data=None, method=None, expected=200):
        if isinstance(data, dict):
            data = urllib.parse.urlencode(data).encode()
        req = urllib.request.Request(origin + path, data=data, method=method)
        try:
            response = urllib.request.urlopen(req, timeout=20)
        except urllib.error.HTTPError as error:
            response = error
        with response:
            body = response.read().decode()
            assert response.status == expected, (path, response.status, expected, body[:200])
            return body

    log = (work / "runtime.log").open("w")

    def start():
        process = subprocess.Popen([str(runtime), "platform", str(wasm), "--policy", str(policy_file)],
                                   stdout=log, stderr=log)
        for _ in range(120):
            if process.poll() is not None:
                raise RuntimeError(f"Runtime exited {process.returncode}; see {work / 'runtime.log'}")
            try:
                request("/")
                return process
            except (OSError, TimeoutError):
                time.sleep(.15)
        process.kill()
        raise RuntimeError("Listener startup timed out")

    denied = json.loads(policy_file.read_text())
    denied["grants"].remove("storage")
    denied_file = work / "denied.json"
    denied_file.write_text(json.dumps(denied))
    denied_file.chmod(0o600)
    result = subprocess.run([str(runtime), "platform", str(wasm), "--policy", str(denied_file), "--exit-code"],
                            capture_output=True, timeout=20)
    assert result.returncode == 98, (result.returncode, result.stderr)

    process = start()
    try:
        assert "Riverfront Makers Market" in request("/")
        assert "Night Garden Sessions" in request("/?q=garden&category=Music")
        assert "0 events" in request("/?q=unfindable")
        request("/?category=invalid", expected=400)
        request("/events/999", expected=404)
        request("/events/2147483647", expected=404)
        request("/events/2147483648", expected=404)
        request("/events/nope", expected=404)
        request("/theme.css", method="POST", expected=405)
        request("/events/1", {"title": "", "category": "Music", "date": "2027-02-30", "description": "x"}, expected=400)
        request("/events/1", b"x" * 5000, expected=413)
        request("/shutdown", {"key": "0" * 64}, expected=400)
        csrf = re.search(r'name="csrf" value="([0-9a-f]{64})"', request("/events/1")).group(1)
        request("/events/1", {"title": "Forged", "category": "Music", "date": "2027-01-01",
                              "description": "x", "csrf": "0" * 64}, expected=404)
        with sqlite3.connect(database) as db:
            db.execute("""CREATE TRIGGER reject_update AFTER UPDATE ON events
                WHEN NEW.title = 'Rejected' BEGIN SELECT RAISE(ABORT, 'test rollback'); END""")
        request("/events/1", {"title": "Rejected", "category": "Music", "date": "2027-01-01", "description": "x", "csrf": csrf}, expected=500)
        with sqlite3.connect(database) as db:
            assert db.execute("SELECT title FROM events WHERE id=1").fetchone()[0] == "Riverfront Makers Market"
            db.execute("DROP TRIGGER reject_update")
        if http_only:
            request("/events/2", {"title": "Garden <script>alert(1)</script>", "category": "Music",
                                  "date": "2027-05-14", "description": "A quiet evening & shared songs.", "csrf": csrf})
        else:
            subprocess.run(["node", str(HERE / "browser.cjs"), origin, str(screenshot) if screenshot else ""],
                           check=True, timeout=120)
        assert "Garden &lt;script&gt;" in request("/events/2")
        request("/shutdown", {"key": key})
        try:
            body = request("/events/1")
            raise AssertionError(f"Request admitted after shutdown: {body[:80]}")
        except OSError:
            pass
        assert process.wait(timeout=20) == 0
        process = start()
        assert "Garden &lt;script&gt;" in request("/events/2")
        request("/shutdown", {"key": key})
        assert process.wait(timeout=20) == 0
    finally:
        if process.poll() is None:
            process.terminate()
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()
        log.close()
    print("PASS: loopback, validation, rollback, authorization, persistence and graceful shutdown"
          + ("" if http_only else ", including Chromium"))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--wasm", type=Path, required=True)
    parser.add_argument("--runtime", type=Path, default=ROOT / "target/debug/mb-runtime")
    parser.add_argument("--work", type=Path)
    parser.add_argument("--screenshot", type=Path)
    parser.add_argument("--http-only", action="store_true")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir(parents=True, exist_ok=True)
        run(args.wasm.resolve(), args.runtime.resolve(), args.work.resolve(), args.screenshot, args.http_only)
    else:
        with tempfile.TemporaryDirectory(prefix="catalog-test-") as tmp:
            run(args.wasm.resolve(), args.runtime.resolve(), Path(tmp), args.screenshot, args.http_only)
