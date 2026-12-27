"""Measure serial LSP open and edit latency on generated source snapshots."""
import argparse
import json
import math
from pathlib import Path
import resource
import statistics
import subprocess
import tempfile
import threading
import time


def summary(samples):
    ordered = sorted(samples)
    return dict(n=len(samples), raw_ms=samples, p50_ms=statistics.median(samples),
                p95_ms=ordered[math.ceil(len(ordered) * .95) - 1])


def source(count, revision, shape):
    if shape == "functions":
        helpers = "".join(f"fn helper{i}(n: i32) -> i32 {{ n + {i} }}\n"
                          for i in range(count))
        return helpers + f"fn main() -> i32 {{ helper0({revision}) }}\n"
    statements = "".join(
        f'let a{i} := "x".concat(""); let b{i} := a{i}; '
        f'if true {{ b{i}.len(); }}\n' for i in range(count))
    return f"fn main() -> i32 {{\n{statements}{revision}\n}}\n"


def session(binary, root, texts, *, diagnostics=None, definitions=0, ranged=False):
    def limit_memory():
        resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3, 2 * 1024**3))

    with tempfile.TemporaryFile() as log, subprocess.Popen(
        [binary, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
        preexec_fn=limit_memory,
    ) as server:
        watchdog = threading.Timer(120, server.kill)
        watchdog.start()
        try:
            samples = exchange(server, root, texts, diagnostics, definitions, ranged)
            log.seek(0)
            error = log.read()
            if error:
                raise RuntimeError(error.decode(errors="replace"))
            return samples
        finally:
            watchdog.cancel()
            if server.poll() is None:
                server.kill()


def exchange(server, root, texts, diagnostics, definitions, ranged):
    def send(method, params, **fields):
        body = json.dumps(dict(jsonrpc="2.0", method=method, params=params, **fields)).encode()
        server.stdin.write(f"Content-Length: {len(body)}\r\n\r\n".encode() + body)
        server.stdin.flush()

    def receive():
        header = server.stdout.readline()
        if not header.startswith(b"Content-Length:") or server.stdout.readline() != b"\r\n":
            raise RuntimeError("invalid LSP frame or premature EOF")
        return json.loads(server.stdout.read(int(header.split(b":")[1])))

    send("initialize", dict(rootUri=root.as_uri()), id=1)
    assert receive()["id"] == 1
    send("initialized", {})
    uri = (root / "src/main.mb").as_uri()
    timings = []
    for version, text in enumerate(texts, 1):
        started = time.perf_counter_ns()
        if version == 1:
            send("textDocument/didOpen", dict(textDocument=dict(uri=uri, version=version, text=text)))
        else:
            change = dict(text=text)
            if ranged:
                # The generated ASCII programs vary only in the revision literal.
                previous = texts[version - 2]
                offset = previous.rindex(str(version - 2))
                line = previous.count("\n", 0, offset)
                column = offset - previous.rfind("\n", 0, offset) - 1
                end = column + len(str(version - 2))
                change = dict(text=str(version - 1), range=dict(
                    start=dict(line=line, character=column), end=dict(line=line, character=end)))
            send("textDocument/didChange", dict(textDocument=dict(uri=uri, version=version),
                                                contentChanges=[change]))
        while True:
            message = receive()
            assert message.get("method") == "textDocument/publishDiagnostics", message
            params = message["params"]
            if diagnostics is None and params["diagnostics"]:
                raise RuntimeError(f"unexpected diagnostics: {params}")
            if params.get("uri") == uri and params.get("version") == version:
                if diagnostics is not None:
                    diagnostics.append(params["diagnostics"])
                timings.append((time.perf_counter_ns() - started) / 1e6)
                break
    if definitions:
        timings.clear()
        for request in range(3, definitions + 6):
            started = time.perf_counter_ns()
            send("textDocument/definition", dict(textDocument=dict(uri=uri),
                                                 position=dict(line=0, character=texts[0].index("n +"))),
                 id=request)
            reply = receive()
            elapsed = (time.perf_counter_ns() - started) / 1e6
            location = reply["result"]
            if (reply["id"] != request or location["uri"] != uri
                    or location["range"]["start"] != dict(line=0, character=texts[0].index("n:"))):
                raise RuntimeError(reply)
            if request > 5:
                timings.append(elapsed)
    send("shutdown", {}, id=2)
    while True:
        message = receive()
        if message.get("id") == 2:
            if "error" in message:
                raise RuntimeError(message)
            break
        if message.get("method") != "textDocument/publishDiagnostics" or message["params"]["diagnostics"]:
            raise RuntimeError(message)
    send("exit", {})
    server.stdin.close()
    assert server.wait(timeout=10) == 0
    return timings


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary")
    parser.add_argument("--sizes", type=int, nargs="+", default=[10, 30, 100, 300])
    parser.add_argument("--opens", type=int, default=5)
    parser.add_argument("--edits", type=int, default=30)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compare-diagnostics", type=Path, metavar="CANDIDATE")
    mode.add_argument("--definitions", type=int, default=0,
                        help="Measure repeated local definitions after three warmups instead of edits")
    mode.add_argument("--ranged", action="store_true",
                      help="Replace only the revision literal in each edit")
    args = parser.parse_args()
    binary = str(Path(args.binary).resolve())
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        (root / "src").mkdir()
        (root / "project.toml").write_text("[package]\nname='edit'\n[host.cli]\nentry='main::main'\n")
        if args.definitions:
            for count in args.sizes:
                text = source(count, 0, "functions")
                (root / "src/main.mb").write_text(text)
                times = session(binary, root, [text], definitions=args.definitions)
                print(json.dumps(dict(count=count, definition=summary(times))))
            return
        if args.compare_diagnostics:
            valid = source(10, 0, "functions")
            texts = [valid, valid.replace("helper0(0)", "missing(0)"), valid,
                     valid.replace("helper0(0)", "helper0(true)"), valid, valid[:-2], valid]
            (root / "src/main.mb").write_text(valid)
            results = []
            for tool in [binary, str(args.compare_diagnostics.resolve())]:
                diagnostics = []
                session(tool, root, texts, diagnostics=diagnostics)
                if list(map(bool, diagnostics)) != [False, True, False, True, False, True, False]:
                    raise RuntimeError(diagnostics)
                results.append(diagnostics)
            if results[0] != results[1]:
                raise RuntimeError(results)
            print("Identical diagnostics on seven snapshots, including three repairs")
            return
        for shape in ("functions", "ownership"):
            for count in args.sizes:
                if shape == "ownership" and count > 100:
                    print(json.dumps(dict(shape=shape, count=count, skipped="ownership size capped at 100")), flush=True)
                    continue
                texts = [source(count, n, shape) for n in range(args.edits + 1)]
                (root / "src/main.mb").write_text(texts[0])
                opens = [session(binary, root, texts[:1])[0] for _ in range(args.opens)]
                edits = session(binary, root, texts, ranged=args.ranged)[1:]
                print(json.dumps(dict(shape=shape, count=count, cold_open=summary(opens),
                                      serial_edit=summary(edits))), flush=True)


if __name__ == "__main__":
    main()
