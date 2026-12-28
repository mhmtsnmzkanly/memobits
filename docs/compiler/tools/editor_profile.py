"""Replay serial and burst LSP updates with an editor-timings build."""

import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile


def frame(method, params, **fields):
    body = json.dumps(dict(jsonrpc="2.0", method=method, params=params, **fields)).encode()
    return f"Content-Length: {len(body)}\r\n\r\n".encode() + body


def receive(stream):
    size = stream.readline()
    if not size.startswith(b"Content-Length:") or stream.readline() != b"\r\n":
        raise RuntimeError("invalid LSP framing or premature EOF")
    return json.loads(stream.read(int(size.split(b":")[1])))


def replay(binary, root, burst):
    uri = (root / "src/main.mb").as_uri()
    helpers = "".join(f"fn helper{i}(n: i32) -> i32 {{ n + {i} }}\n" for i in range(100))
    with tempfile.TemporaryFile() as log, subprocess.Popen(
        [binary, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
        env={**os.environ, "MEMOBITS_EDITOR_TIMINGS": "1"},
    ) as server:
        def send(*args, **kwargs):
            server.stdin.write(frame(*args, **kwargs))
            server.stdin.flush()

        def diagnostics(version):
            while True:
                message = receive(server.stdout)
                if message.get("method") != "textDocument/publishDiagnostics":
                    raise AssertionError(message)
                params = message["params"]
                if params.get("version") is None:
                    assert not params["diagnostics"], params
                    continue
                assert params["uri"] == uri and params["version"] == version, message
                return params["diagnostics"]

        send("initialize", dict(rootUri=root.as_uri()), id=1)
        assert receive(server.stdout)["id"] == 1
        send("initialized", {})
        send("textDocument/didOpen", dict(textDocument=dict(
            uri=uri, version=1, text="fn main() -> i32 { 42 }")))
        assert not diagnostics(1)
        outputs = []

        def change(version, text):
            send("textDocument/didChange", dict(
                textDocument=dict(uri=uri, version=version),
                contentChanges=[dict(text=text)]))

        for first in range(2, 112, burst):
            for version in range(first, first + burst):
                change(version, helpers + f"fn main() -> i32 {{ helper1({version}) }}")
            for version in range(first, first + burst):
                outputs.append(diagnostics(version))
        assert not any(outputs)
        # A stale update must neither replace the buffer nor publish a result.
        change(110, "fn stale(")
        for version, text in enumerate([
            "fn main(", "fn main() -> i32 { true }",
            'fn main() { let a := "x".concat(""); let b := a; a.len(); }',
            "fn main() -> i32 { 42 }",
        ], 112):
            change(version, text)
            outputs.append(diagnostics(version))
        assert all(outputs[-4:-1]) and not outputs[-1]
        send("$/cancelRequest", dict(id=2))
        send("textDocument/references", dict(
            textDocument=dict(uri=uri), position=dict(line=0, character=4),
            context=dict(includeDeclaration=True)), id=2)
        canceled = receive(server.stdout)
        assert canceled["id"] == 2 and canceled["error"]["code"] == -32800
        assert "result" not in canceled
        send("shutdown", {}, id=3)
        assert receive(server.stdout)["id"] == 3
        send("exit", {})
        server.stdin.close()
        assert server.wait(timeout=10) == 0
        log.seek(0)
        rows = []
        publication = None
        for line in log:
            prefix, _, body = line.partition(b" ")
            if prefix == b"mb-reuse":
                continue
            if prefix == b"mb-publish":
                publication = json.loads(body)
            elif prefix == b"mb-edit":
                assert publication is not None
                rows.append({**publication, **json.loads(body)})
                publication = None
            else:
                raise RuntimeError(line)
        if not rows:
            raise RuntimeError("build mb with --features editor-timings")
        assert [r["version"] for r in rows] == list(range(2, 116))
        return rows[10:110], outputs


def main(binary, extra_modules="0"):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        (root / "src").mkdir()
        (root / "project.toml").write_text("[package]\nname='edit'\n[host.cli]\nentry='main::main'\n")
        (root / "src/main.mb").write_text("fn main() -> i32 { 42 }")
        for index in range(int(extra_modules)):
            (root / f"src/aux{index}.mb").write_text("".join(
                f"fn other{i}(n: i32) -> i32 {{ n + {i} }}\n" for i in range(20)))
        reference = None
        for burst in (1, 10):
            rows, output = replay(binary, root, burst)
            if reference is None:
                reference = output
            assert reference == output
            print(json.dumps(dict(burst=burst, samples=rows)))
            counts = sorted(set(row["parse_calls"] for row in rows))
            print(f"burst={burst} n={len(rows)} parse_calls={counts}")
            for key in ("queue", "parse", "semantic", "publish", "handler"):
                times = sorted(row[key + "_ns"] / 1e6 for row in rows)
                p95 = times[math.ceil(len(times) * 0.95) - 1]
                print(f"{key:10} median={statistics.median(times):8.3f} p95={p95:8.3f} ms")


if __name__ == "__main__":
    main(*sys.argv[1:])
