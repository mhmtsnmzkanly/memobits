#!/usr/bin/env python3
"""Exercise the actual guest with concurrent SSE connections and SQLite."""
import argparse
import http.client
import json
from pathlib import Path
import socket
import sqlite3
import subprocess
import tempfile
import time
from urllib.parse import urlencode

from policy import policy


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--wasm", required=True, type=Path)
    p.add_argument("--runtime", default="target/debug/mb-runtime")
    p.add_argument("--browser", action="store_true", help="also run Chromium via Playwright")
    a = p.parse_args()
    with tempfile.TemporaryDirectory(prefix="mb-board-") as tmp:
        root = Path(tmp)
        db = root / "board.sqlite"
        with socket.socket() as sock:
            sock.bind(("127.0.0.1", 0))
            port = sock.getsockname()[1]
        config = root / "policy.json"
        config.write_text(json.dumps(policy(db, port)))
        log = (root / "server.log").open("w")
        process = subprocess.Popen([str(Path(a.runtime).resolve()), "platform", str(a.wasm.resolve()),
                                    "--policy", str(config)], stdout=log, stderr=subprocess.STDOUT)

        def call(method, path, data=None):
            conn = http.client.HTTPConnection("127.0.0.1", port, timeout=8)
            try:
                body = urlencode(data) if data is not None else None
                headers = {"Content-Type": "application/x-www-form-urlencoded"} if body is not None else {}
                conn.request(method, path, body, headers)
                res = conn.getresponse()
                return res.status, res.read()
            finally:
                conn.close()

        def stream():
            conn = http.client.HTTPConnection("127.0.0.1", port, timeout=8)
            conn.request("GET", "/events")
            res = conn.getresponse()
            assert res.status == 200, res.status
            return conn, res

        def event(res):
            while True:
                line = res.readline()
                if not line:
                    raise EOFError("stream closed")
                if line.startswith(b"data: "):
                    return json.loads(line[6:])["rows"]

        def wait_revision(res, revision):
            for _ in range(15):
                rows = event(res)
                if rows[0][3] >= revision:
                    return rows
            raise AssertionError("revision not received")

        try:
            for _ in range(200):
                if process.poll() is not None:
                    raise RuntimeError("server exited")
                try:
                    status, page = call("GET", "/")
                    assert status == 200 and b"Delivery board" in page
                    break
                except OSError:
                    time.sleep(.05)
            else:
                raise TimeoutError("server did not start")
            status, session = call("GET", "/session")
            assert status == 200
            token = json.loads(session)["rows"][0][0]
            assert call("POST", "/advance", {"id": 1, "csrf": "0" * 64})[0] == 400
            assert call("GET", "/session")[0] == 200
            assert call("POST", "/advance", {"id": 9, "csrf": token})[0] == 400
            assert call("POST", "/shutdown", {"csrf": "0" * 64})[0] == 400
            assert call("GET", "/")[0] == 200
            streams = []
            try:
                for _ in range(8):
                    streams.append(stream())
                assert call("GET", "/events")[0] == 500
                assert call("GET", "/session")[0] == 200
                for _, res in streams:
                    assert res.read().count(b"data: ") == 4
            finally:
                for conn, _ in streams:
                    conn.close()
            c1, r1 = stream()
            c2, r2 = stream()
            try:
                assert event(r1)[0][3] == 0
                assert event(r2)[0][3] == 0
                assert call("POST", "/advance", {"id": 1, "csrf": token})[0] == 200
                assert wait_revision(r1, 1)[0][2] == "Doing"
                assert wait_revision(r2, 1)[0][2] == "Doing"
                c1.close()
                assert call("POST", "/advance", {"id": 1, "csrf": token})[0] == 200
                c3, r3 = stream()
                try:
                    assert wait_revision(r3, 2)[0][2] == "Done"
                finally:
                    c3.close()
            finally:
                c1.close()
                c2.close()
            if a.browser:
                subprocess.run(["node", str(Path(__file__).with_name("browser.cjs")), str(port)], check=True, timeout=60)
            assert call("POST", "/shutdown", {"csrf": token})[0] == 200
            assert process.wait(timeout=10) == 0
            with sqlite3.connect(db) as conn:
                assert conn.execute("SELECT state,revision FROM tasks WHERE id=1").fetchone() == ("Done", 2)
            process = subprocess.Popen([str(Path(a.runtime).resolve()), "platform", str(a.wasm.resolve()),
                                        "--policy", str(config)], stdout=log, stderr=subprocess.STDOUT)
            for _ in range(200):
                if process.poll() is not None:
                    raise RuntimeError("restarted server exited")
                try:
                    c4, r4 = stream()
                    break
                except OSError:
                    time.sleep(.05)
            else:
                raise TimeoutError("restarted listener did not start")
            try:
                assert wait_revision(r4, 2)[0][2] == "Done"
            finally:
                c4.close()
            assert call("POST", "/shutdown", {"csrf": token})[0] == 200
            assert process.wait(timeout=10) == 0
            # A failing snapshot must close the stream without stopping HTTP.
            broken = json.loads(config.read_text())
            broken["storage"]["statements"]["3"]["sql"] = "SELECT missing FROM no_such_table"
            config.write_text(json.dumps(broken))
            process = subprocess.Popen([str(Path(a.runtime).resolve()), "platform", str(a.wasm.resolve()),
                                        "--policy", str(config)], stdout=log, stderr=subprocess.STDOUT)
            for _ in range(200):
                if process.poll() is not None:
                    raise RuntimeError("failure-test server exited")
                try:
                    c5, r5 = stream()
                    break
                except OSError:
                    time.sleep(.05)
            else:
                raise TimeoutError("failure-test listener did not start")
            try:
                try:
                    data = r5.read()
                except http.client.IncompleteRead as exc:
                    data = exc.partial
                assert b"data: " not in data
            finally:
                c5.close()
            assert call("GET", "/session")[0] == 200
            assert call("POST", "/shutdown", {"csrf": token})[0] == 200
            assert process.wait(timeout=10) == 0
        except Exception:
            log.flush()
            print((root / "server.log").read_text())
            raise
        finally:
            if process.poll() is None:
                process.terminate()
                process.wait(timeout=10)
            log.close()
    print("Board concurrent SSE, validation, reconnect recovery, persistence and shutdown passed")


if __name__ == "__main__":
    main()
