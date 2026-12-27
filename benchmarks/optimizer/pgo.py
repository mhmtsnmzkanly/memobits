"""Linux release probes. Provide the previous and current release CLIs and an empty folder."""
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
OLD, NEW, OUTPUT = (Path(v).resolve() for v in sys.argv[1:])
OUTPUT.mkdir(exist_ok=True, parents=True)
ROOT = HERE.parents[1]


def run(*cmd):
    result = subprocess.run(cmd, cwd=work, capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError((cmd, result.stderr))
    return result


def timed(*args):
    start = time.perf_counter_ns()
    result = run("/usr/bin/time", "-o", "rss", "-f", "%M", *args)
    ms = (time.perf_counter_ns() - start) / 1e6
    return (round(ms, 3), int((work / "rss").read_text())), result.stderr


def record(case, samples, **extra):
    print(case, {k: list(map(statistics.median, zip(*v))) for k, v in samples.items()},
          flush=True)
    (OUTPUT / (case + ".json")).write_text(json.dumps({
        "wall_ms_rss_kib": samples, **extra
    }) + "\n")


def training(case, project):
    source = ["--project", project]
    expected = run(NEW, "run", *source).stdout
    samples = {"train": [], "before": [], "after": []}
    train = ["build", *source, "--profile-generate", "counts"]
    profile = ["--profile-use", "counts"]
    for i in range(14):
        (work / "counts").unlink(missing_ok=True)
        point, _ = timed(NEW, *train)
        if i >= 3:
            samples["train"].append(point)
        for side in (["after", "before"] if i % 2 else ["before", "after"]):
            flags = profile if side == "after" else []
            point, _ = timed(NEW, "build", *source, "--core", "--optimize", *flags,
                             "--output", side + ".wasm")
            if i >= 3:
                samples[side].append(point)
    trace = {}
    sizes = {}
    for side in ["before", "after"]:
        flags = profile if side == "after" else []
        name = side + ".wasm"
        for engine in ["wasmi", "wasmtime"]:
            assert run(NEW, "run", name, "--engine", engine).stdout == expected
        run(NEW, "build", *source, "--optimize", *flags, "--output", "component.wasm")
        assert run(NEW, "run", "component.wasm").stdout == expected
        trace[side] = run(NEW, "build", *source, "--optimize", "--core", *flags,
                          "--explain-optimizations", "--output", "check.wasm").stderr
        data = (work / name).read_bytes()
        assert (work / "check.wasm").read_bytes() == data
        assert b"__mb_training_" not in data
        sizes[side] = len(data)
        if expected.strip() == "Result: Ok(i32(42))":
            (OUTPUT / f"{case}.{side}.wasm").write_bytes(data)
    cli = {}
    if case == "xor-mlp":
        for engine in ("wasmi", "wasmtime"):
            runs = {"before": [], "after": []}
            for i in range(14):
                for side in (reversed(runs) if i % 2 else runs):
                    point, _ = timed(NEW, "run", side + ".wasm", "--engine", engine)
                    if i >= 3:
                        runs[side].append(point)
            cli[engine] = runs
    record(case, samples, trace=trace, core_bytes=sizes,
           profile_bytes=(work / "counts").stat().st_size, cli_ms_rss_kib=cli)


def edits(count):
    helpers = "".join(f"fn step{i}(x:i32)->i32 {{ var y:=x; y+=2; y+=4; y+=6; y }}\n"
                      for i in range(count))
    calls = "".join(f"n = step{i}(n);\n" for i in range(count))
    samples = {"old": [], "new": [], "clean": [], "exact": []}
    for i in range(14):
        src.write_text(helpers + "fn main()->i32 {var n:=" + str(40+i) + ";\n" + calls + "n}\n")
        for side in (["old", "new"] if i % 2 else ["new", "old"]):
            cmd = [OLD if side == "old" else NEW, "build", "--core", "--optimize",
                   "--cache-dir", f"{count}-{side}", "--output", side + ".wasm"]
            point, log = timed(*cmd)
            assert "Build cache hit" not in log
            if side == "new":
                warm = cmd
            if i >= 3:
                samples[side].append(point)
        clean, _ = timed(NEW, "build", "--core", "--optimize", "--output", "clean.wasm")
        exact, log = timed(*warm)
        assert "Build cache hit" in log
        if i >= 3:
            samples["clean"].append(clean)
            samples["exact"].append(exact)
        assert len({(work / (x + ".wasm")).read_bytes() for x in ("old", "new", "clean")}) == 1
    src.write_text(src.read_text().replace("var n:=53;", "var n:=54;"))
    trace = run(*warm, "--explain-optimizations").stderr
    assert "Optimization cache:" in trace
    record(f"edit-{count}", samples, trace=trace,
           cache_bytes={s: (work / f"{count}-{s}/memobits-v1.bodies").stat().st_size
                        for s in ["old", "new"]})


with tempfile.TemporaryDirectory() as temp:
    work = Path(temp)
    src = work / "src/main.mb"
    src.parent.mkdir()
    project = work / "project.toml"
    project.write_bytes((HERE.parent / "task-flow/project.toml").read_bytes())
    # Force a static decline by surrounding one hot helper with checked additions.
    src.write_text((HERE / "repeat.mb").read_text().replace(
        "    Ok(42)", "    assert(pad(1) == 257);\n    Ok(42)") +
        "fn pad(x:i32)->i32 { var n := x;\n" + "n += 1;\n" * 256 + "n }\n")
    training("hot", project)
    for case in ["collection", "text", "loop"]:
        src.write_bytes((HERE / (case + ".mb")).read_bytes())
        training(case, project)
    for case in ["reading-parser", "stock-ledger", "event-replay", "xor-mlp", "tree"]:
        training(case, ROOT / "examples/apps" / case / "project.toml")
    training("async", HERE.parent / "task-flow/project.toml")
    for count in (10, 100, 400):
        edits(count)
