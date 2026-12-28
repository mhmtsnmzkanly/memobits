"""Linux release probes. Supply old/new mb and old/new verify_edits binaries."""
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time

repeat = sys.argv[-1] == "--repeat"
if repeat:
    sys.argv.pop()
old, new, *editors = [Path(arg).resolve() for arg in sys.argv[1:]]
if editors:
    editor_old, editor_new = editors


def cpu_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def timed(*args):
    cpu = cpu_ms()
    start = time.perf_counter_ns()
    result = subprocess.run(["/usr/bin/time", "-o", work / "rss", "-f", "%M", *args],
                            capture_output=True, text=True, check=True)
    point = [(time.perf_counter_ns() - start) / 1e6, int((work / "rss").read_text())]
    if repeat:
        point.append(cpu_ms() - cpu)
    return point, result


def measure(project):
    data = {"project": str(project), "old": [], "new": []}
    editors = {"old": editor_old, "new": editor_new}
    tools = {"old": old, "new": new}
    for i in range(14):
        for side in (reversed(tools) if i % 2 else tools):
            point, result = timed(tools[side], "build", "--core", "--optimize",
                                  "--project", project / "project.toml",
                                  "--output", work / side, "--explain-optimizations")
            stats, editor = timed(editors[side], project)
            edits = [list(map(int, row.split())) for row in editor.stdout.splitlines()]
            assert len(edits) == 31
            if i >= 3:
                data[side].append(dict(build_ms_rss=point, editor_rss=stats[1], edits=edits))
            if side == "old":
                before = result.stderr
            else:
                after = result.stderr
        assert before == after
        assert (work / "old").read_bytes() == (work / "new").read_bytes()
    data["trace"] = after
    print(json.dumps(data), flush=True)


def builds(project):
    flags = ["--optimize"] if repeat else ["--fold-constants", "--dead-code", "--inline-comparisons",
             "--fixed-indices", "--return-copies"]
    data = {"project": str(project), "old": [], "new": []}
    tools = {"old": old, "new": new}
    for i in range(34 if repeat else 14):
        for side in (reversed(tools) if i % 2 else tools):
            point, _ = timed(tools[side], "build", "--core", *flags,
                             "--project", project / "project.toml", "--output", work / side)
            if i >= 3:
                data[side].append(point)
        assert (work / "old").read_bytes() == (work / "new").read_bytes()
    print(json.dumps(data), flush=True)


with tempfile.TemporaryDirectory() as folder:
    work = Path(folder)
    probe = measure if editors else builds
    for name in ["stock-ledger", "event-replay", "nbody", "bigint", "mini-games", "xor-mlp"]:
        probe(Path("examples/apps") / name)
    probe(Path("examples/guide"))
