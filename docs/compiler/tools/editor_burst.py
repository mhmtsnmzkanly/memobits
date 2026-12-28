"""Measure Linux LSP formatting bursts, request revisions and cancellations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import time

from editor_profile import frame, receive


def profile(binary, root, args):
    path = root / "src/main.mb"
    uri = path.as_uri()
    helpers = "".join(f"fn helper{i}()->i32{{{i}}}\n" for i in range(args.functions))
    text = lambda version: helpers + f"fn main()->i32{{{version}}}\n"
    path.write_text(text(1))
    start = time.perf_counter()
    elapsed = lambda: round((time.perf_counter() - start) * 1000, 3)
    with tempfile.TemporaryFile() as log, subprocess.Popen(
        [binary, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
        env={**os.environ, "MEMOBITS_REQUEST_TIMINGS": "1"}
    ) as server:
        peaks = {}
        stop = threading.Event()

        def monitor():
            while not stop.is_set():
                try:
                    status = Path(f"/proc/{server.pid}/status").read_text()
                except ProcessLookupError:
                    return
                except FileNotFoundError:
                    return
                for line in status.splitlines():
                    key, _, value = line.partition(":")
                    if key in ("Threads", "VmPeak", "VmHWM", "VmRSS", "VmSize"):
                        peaks[key] = max(peaks.get(key, 0), int(value.split()[0]))
                stop.wait(0.001)

        def send(method, params, **fields):
            server.stdin.write(frame(method, params, **fields))
            server.stdin.flush()

        watcher = threading.Thread(target=monitor)
        watcher.start()
        deadline = threading.Timer(60, server.kill)
        deadline.start()
        sent, replies, publications = {}, {}, {}
        try:
            send("initialize", dict(rootUri=root.as_uri()), id=1)
            if receive(server.stdout).get("id") != 1:
                raise RuntimeError("initialization failed")
            startup = elapsed()
            send("initialized", {})
            send("textDocument/didOpen", dict(textDocument=dict(uri=uri, version=1, text=text(1))))
            while True:
                params = receive(server.stdout)["params"]
                if params.get("version") == 1 and params["uri"] == uri:
                    if params["diagnostics"]:
                        raise RuntimeError(params)
                    break
            opened = elapsed()

            def burst():
                for version in range(1, args.versions + 1):
                    if version > 1:
                        send("textDocument/didChange", dict(textDocument=dict(uri=uri, version=version),
                             contentChanges=[dict(text=text(version))]))
                    for i in range(args.burst):
                        key = 2 + (version - 1) * args.burst + i
                        cancel = args.cancel_every > 0 and (i + 1) % args.cancel_every == 0
                        sent[key] = dict(version=version, cancel=cancel, sent_ms=elapsed())
                        send("textDocument/formatting", dict(textDocument=dict(uri=uri)), id=key)
                        if cancel:
                            send("$/cancelRequest", dict(id=key))
                send("shutdown", {}, id="stop")
                send("exit", {})
                server.stdin.close()

            writer = threading.Thread(target=burst)
            writer.start()
            shutdown = False
            while not shutdown or len(replies) < args.versions * args.burst:
                message = receive(server.stdout)
                now = elapsed()
                key = message.get("id")
                if key is None:
                    params = message["params"]
                    if params.get("version") and params["uri"] == uri:
                        if params["diagnostics"]:
                            raise RuntimeError(params)
                        publications[params["version"]] = now
                    continue
                if key == "stop":
                    shutdown = True
                    continue
                row = sent[key]
                if key in replies:
                    raise RuntimeError(f"duplicate reply {key}")
                if "error" in message:
                    if not row["cancel"] or message["error"]["code"] != -32800:
                        raise RuntimeError(message)
                elif f"fn main() -> i32 {{ {row['version']} }}" not in message["result"][0]["newText"]:
                    raise RuntimeError(f"stale reply {key}")
                replies[key] = dict(**row, reply_ms=now, cancelled="error" in message)
            writer.join()
            if server.wait(timeout=10):
                raise RuntimeError("abnormal shutdown")
            if set(publications) != set(range(2, args.versions + 1)):
                raise RuntimeError(publications)
        finally:
            stop.set()
            watcher.join()
            deadline.cancel()
            if server.poll() is None:
                server.kill()
                server.wait()
        log.seek(0)
        dispatch = [json.loads(line.partition(b" ")[2]) for line in log if line.startswith(b"mb-request ")]
        # Count requests sent without a reply, not retained server snapshots.
        outstanding = versions = 0
        for t in (row["sent_ms"] for row in replies.values()):
            live = [r for r in replies.values() if r["sent_ms"] <= t < r["reply_ms"]]
            outstanding = max(outstanding, len(live))
            versions = max(versions, len({r["version"] for r in live}))
        return dict(binary=str(binary), sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                    startup_ms=startup, open_ms=opened-startup, publications_ms=publications,
                    sampled_peaks=peaks, max_outstanding=outstanding, max_versions=versions,
                    dispatch=dispatch, replies=replies)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binaries", type=Path, nargs="+")
    parser.add_argument("--functions", type=int, default=300)
    parser.add_argument("--burst", type=int, default=24)
    parser.add_argument("--versions", type=int, default=3)
    parser.add_argument("--cancel-every", type=int, default=4)
    args = parser.parse_args()
    if min(args.functions, args.burst, args.versions) < 1:
        parser.error("positive counts required")
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "src").mkdir()
        (root / "project.toml").write_text("[package]\nname='edit'\n[host.cli]\nentry='main::main'\n")
        for binary in args.binaries:
            print(json.dumps(profile(binary.resolve(), root, args)), flush=True)
