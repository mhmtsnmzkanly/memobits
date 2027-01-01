"""Compare ordered editor diagnostics and update latency for two mb binaries."""

import json
from pathlib import Path
import statistics
import subprocess
import tempfile
import time


def session(binary, root, edits, *, memory=False):
    with subprocess.Popen([binary, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as server:
        def send(method, params, **other):
            msg = dict(jsonrpc="2.0", method=method, params=params, **other)
            body = json.dumps(msg).encode()
            server.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
            server.stdin.flush()

        def receive():
            header = server.stdout.readline()
            if not header:
                raise RuntimeError("server closed stdout")
            size = int(header.split(b":")[1])
            assert server.stdout.readline() == b"\r\n"
            return json.loads(server.stdout.read(size))

        send("initialize", {"rootUri": root.as_uri()}, id=1)
        assert receive()["id"] == 1
        send("initialized", {})
        uri = (root / "src/main.mb").as_uri()
        outputs, timings = [], []
        for version, text in enumerate(edits, 1):
            doc = dict(uri=uri, version=version)
            start = time.perf_counter_ns()
            if version == 1:
                send("textDocument/didOpen", dict(textDocument=dict(doc, text=text)))
            else:
                send("textDocument/didChange", dict(textDocument=doc, contentChanges=[dict(text=text)]))
            while True:
                reply = receive()
                params = reply.get("params", {})
                if params.get("uri") != uri or params.get("version") is None:
                    continue
                if params["version"] != version:
                    raise RuntimeError(f"unexpected publication for version {params.get('version')}, wanted {version}")
                timings.append((time.perf_counter_ns() - start) / 1e6)
                outputs.append(params["diagnostics"])
                if memory and version in (1, 101):
                    status = Path(f"/proc/{server.pid}/status").read_text()
                    fields = {k: int(v.split()[0]) for line in status.splitlines()
                              for k, _, v in (line.partition(":"),) if k in ("VmRSS", "VmHWM")}
                    print(json.dumps(dict(binary=str(binary), edits=version-1, responseMs=timings[-1],
                                          memoryKiB=fields)))
                break
        send("shutdown", {}, id=2)
        while receive().get("id") != 2:
            pass
        send("exit", {})
        server.stdin.close()
        assert server.wait(timeout=10) == 0
        return outputs, timings


def main(before, after, *, memory=False):
    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory).resolve()
        (root / "src").mkdir()
        (root / "project.toml").write_text("[package]\nname='edit'\n[host.cli]\nentry='main::main'\n")
        (root / "src/main.mb").write_text("fn main() -> i32 { true }")
        helpers = "".join(f"fn helper{i}(n: i32) -> i32 {{ n + {i} }}\n" for i in range(100))
        edits = [helpers + f"fn main() -> i32 {{ helper1({i}) }}" for i in range(103)]
        edits.extend(["fn main(", "fn main() -> i32 { true }",
                      'fn main() { let a := "x".concat(""); let b := a; a.len(); }',
                      "fn main() -> i32 { 42 }"])
        timings = {before: [], after: []}
        reference = None
        for binary in [before, after, after, before]:
            outputs, elapsed = session(binary, root, edits, memory=memory)
            if reference is None:
                reference = outputs
            assert outputs == reference
            assert not any(outputs[:103]) and all(outputs[103:106]) and not outputs[-1]
            timings[binary].extend(elapsed[3:103])
        for name, values in timings.items():
            print(name, "median ms", statistics.median(values), "p95 ms", sorted(values)[len(values) * 95 // 100 - 1])


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before")
    parser.add_argument("after")
    parser.add_argument("--memory", action="store_true", help="sample Linux RSS at open and after 100 edits")
    main(**vars(parser.parse_args()))
