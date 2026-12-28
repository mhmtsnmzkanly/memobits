"""Compare client-visible publication and navigation on real projects (Linux)."""
import argparse
import json
import math
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import threading
import time

from editor_profile import frame, receive

ROOT = Path(__file__).resolve().parents[3]
RUNNER = ROOT / "crates/memobits-runner"


def stage(path, root):
    if (path / "project.toml").exists():
        shutil.copytree(path, root, dirs_exist_ok=True, ignore=shutil.ignore_patterns("target"))
    else:
        shutil.copytree(path / "src", root / "src")
        if path.resolve() == RUNNER / "platform/stock-ui":
            shutil.copy(RUNNER / "platform/inventory/src/stock.mb", root / "src")
        sdk = RUNNER / "web/platform"
        for source in sdk.glob("*.mb"):
            assert not (root / "src" / source.name).exists()
            shutil.copy(source, root / "src")
        (root / "project.toml").write_text(
            '[package]\nname = "web-application"\n' + (sdk / "imports.toml").read_text())


def replay(tool, root, count):
    path = root / "src/main.mb"
    text = path.read_text()
    uri = path.as_uri()
    edits = [text] + [text + f"\nfn revision_probe() -> i32 {{ {100+i} }}\n"
                      for i in range(count + 3)]
    edits.extend(["// shift\n" + text, "fn broken(\n" + text, text])
    observations, times, navigation = [], [], []
    with tempfile.TemporaryFile() as log, subprocess.Popen(
            [tool, "lsp"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=log,
            env=dict(os.environ, MEMOBITS_EDITOR_TIMINGS="1")) as server:
        timer = threading.Timer(120, server.kill)
        timer.start()

        def send(*args, **kwargs):
            server.stdin.write(frame(*args, **kwargs))
            server.stdin.flush()

        def wait(predicate):
            while True:
                message = receive(server.stdout)
                if predicate(message):
                    return message
                assert message.get("method") == "textDocument/publishDiagnostics", message
                assert not message["params"]["diagnostics"], message

        try:
            send("initialize", dict(rootUri=root.as_uri()), id=1)
            wait(lambda m: m.get("id") == 1)
            send("initialized", {})
            for version, edit in enumerate(edits, 1):
                doc = dict(uri=uri, version=version)
                start = time.perf_counter_ns()
                if version == 1:
                    send("textDocument/didOpen", dict(textDocument=dict(doc, text=edit)))
                else:
                    send("textDocument/didChange", dict(textDocument=doc, contentChanges=[dict(text=edit)]))
                result = wait(lambda m: m.get("params", {}).get("version") == version)["params"]
                times.append(time.perf_counter_ns() - start)
                assert result["uri"] == uri
                if version != len(edits) - 1:
                    assert not result["diagnostics"], result
                observations.append(result["diagnostics"])
                if 2 <= version <= count + 4 and (version < 5 or version % 5 == 0):
                    start = time.perf_counter_ns()
                    for key in range(2, 6):
                        send("textDocument/definition", dict(textDocument=dict(uri=uri),
                             position=dict(line=edit.count("\n")-1, character=4)), id=key)
                    answers = [wait(lambda m: "id" in m) for _ in range(4)]
                    if version >= 5:
                        navigation.append(time.perf_counter_ns() - start)
                    assert sorted(m["id"] for m in answers) == [2, 3, 4, 5]
                    assert all(m["result"] == answers[0]["result"] for m in answers)
                    assert uri in json.dumps(answers[0]["result"]), answers
                    observations.append(answers[0]["result"])
            assert observations[-2] and observations[-1] == observations[0], observations[-3:]
            memory = {k: int(v.split()[0]) for k, v in (
                line.split(":", 1) for line in Path(f"/proc/{server.pid}/status").read_text().splitlines()
            ) if k in ("VmHWM", "VmRSS")}
            send("shutdown", {}, id=6)
            wait(lambda m: m.get("id") == 6)
            send("exit", {})
            server.stdin.close()
            assert server.wait(timeout=10) == 0
        finally:
            timer.cancel()
            if server.poll() is None:
                server.kill()
        log.seek(0)
        rows = [json.loads(line.split(b" ", 1)[1]) for line in log if line.startswith(b"mb-")]
    if rows:
        assert sum("queue_ns" in r for r in rows) == len(edits) - 1
    # didOpen has a publication and reuse report, but no didChange queue row.
    def samples(key):
        start = 3 if key == "queue_ns" else 4
        return [r[key] for r in rows if key in r][start:start+count]

    fallback = [not (r["semantic"] or r["local_edit"] or r["body_edit"]) for r in rows if "semantic" in r][4:4+count]
    return observations, dict(full_path=sum(fallback) if fallback else None, client_ns=times[4:4+count], burst_ns=navigation, **memory,
                              **{key: samples(key) for key in
                                 ("queue_ns", "parse_calls", "semantic_ns", "parse_ns", "typed_bodies", "structural_proofs", "ownership_proofs")})


def summarize(values):
    if not values:
        return None
    return dict(median=statistics.median(values), p95=sorted(values)[math.ceil(.95 * len(values))-1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reference")
    parser.add_argument("candidate")
    parser.add_argument("projects", nargs="+", type=Path)
    parser.add_argument("--count", type=int, default=60)
    args = parser.parse_args()
    if not __debug__ or args.count < 50:
        parser.error("use assertions and at least 50 measured changes")
    for project in args.projects:
        with tempfile.TemporaryDirectory() as work:
            root = Path(work).resolve()
            stage(project, root)
            expected = None
            for tool in (args.reference, args.candidate, args.candidate, args.reference):
                observed, data = replay(tool, root, args.count)
                if expected is None:
                    expected = observed
                assert observed == expected, project
                print(json.dumps(dict(project=str(project), tool=tool, initial=len(expected[0]),
                                      **{k: summarize(v) if isinstance(v, list) else v
                                         for k, v in data.items()})), flush=True)


if __name__ == "__main__":
    main()
