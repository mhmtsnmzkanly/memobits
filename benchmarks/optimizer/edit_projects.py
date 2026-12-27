"""Measure edits of the same width in private copies of the example projects."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile
import time

old, new = (Path(arg).resolve() for arg in sys.argv[1:])


def measure(name, root):
    sample = Path("examples/apps") / name
    shutil.copytree(sample / "src", root / "src")
    shutil.copy(sample / "project.toml", root / "project.toml")
    source = root / "src/main.mb"
    original = source.read_text()

    def run(*cmd):
        return subprocess.run(cmd, cwd=root, capture_output=True, check=True)

    def edit(value):
        source.write_text(original + "\nfn measure_revision()->i32 { " + str(value) + " }\n")

    samples = {"old": [], "new": []}
    for i in range(34):
        edit(40 + i)
        for side in (reversed(samples) if i % 2 else samples):
            start = time.perf_counter_ns()
            result = run("/usr/bin/time", "-o", "rss", "-f", "%M", old if side == "old" else new,
                         "build", "--core", "--optimize", "--cache-dir", side,
                         "--output", side + ".wasm")
            ms = (time.perf_counter_ns() - start) / 1e6
            assert b"Build cache hit" not in result.stderr
            if i >= 3:
                samples[side].append([round(ms, 3), int((root / "rss").read_text())])
        assert (root / "new.wasm").read_bytes() == (root / "old.wasm").read_bytes()
    edit(74)
    log = run(new, "build", "--core", "--optimize", "--cache-dir", "new",
              "--output", "new.wasm", "--explain-optimizations").stderr.decode()
    run(new, "build", "--core", "--optimize", "--output", "clean.wasm")
    assert (root / "clean.wasm").read_bytes() == (root / "new.wasm").read_bytes()
    return {"name": name, "samples": samples, "trace": log}


for app in ["stock-ledger", "event-replay", "nbody", "bigint", "mini-games"]:
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(measure(app, Path(temp))), flush=True)
