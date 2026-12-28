"""Produce paired Core inputs for optimization_measure.rs and browser.cjs on Linux."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
BENCH = ROOT / "benchmarks"
FLOW = BENCH / "task-flow"
WARMUPS = 3
SAMPLES = 11
OK = "Result: Ok(i32(42))\n"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(work, *command, stale=False):
    result = subprocess.run(command, cwd=work, text=True, stdin=subprocess.DEVNULL,
                            capture_output=True, timeout=120)
    if stale:
        require(result.returncode > 0 and "stale" in result.stderr, result)
    else:
        require(result.returncode == 0, result)
    return result


def timed(work, *command):
    started = time.perf_counter_ns()
    result = run(work, "/usr/bin/time", "-o", "rss", "-f", "%M", *command)
    return result, [(time.perf_counter_ns() - started) / 1e6, int((work / "rss").read_text())]


def record(out, case, samples, **info):
    row = dict(case=case, warmups=WARMUPS, wall_ms_rss_kib=samples, **info)
    (out / (case + ".json")).write_text(json.dumps(row) + "\n")
    print(case, info.get("bytes", {}), {k: tuple(map(statistics.median, zip(*v)))
                                       for k, v in samples.items()}, flush=True)


def switches(arms, skew):
    # Derive all shapes from the checked six-arm fixture. Keep every arm live.
    text = (BENCH / "optimizer/dense.mb").read_text()
    if arms == 4:
        text = (BENCH / "optimizer/dispatch.mb").read_text()
    elif arms == 5:
        text = text.replace(", Restart]", "]").replace("        Event::Restart => 3,\n", "")
        text = text.replace("        n += apply(Event::Restart);\n", "").replace("896", "512")
    if skew:
        hot = "Open(2)" if skew == "first" else "Restart"
        total = 896 + (2 if skew == "first" else 3) * 128 * 24
        text = text.replace("    }\n    assert", f"        n += apply(Event::{hot});\n" * 24 +
                            "    }\n    assert").replace("896", str(total))
    return text


def pair(out, work, case, manifest, modes, expected, grants=()):
    new = modes["after"][0]
    samples = {k: [] for k in modes}
    hashes, sizes, traces = {}, {}, {}
    real = bool(grants)
    directory = out / ("app" if real else "pairs")
    directory.mkdir(exist_ok=True)
    for i in range(WARMUPS + SAMPLES):
        for key in (reversed(modes) if i % 2 else modes):
            cli, flags = modes[key]
            path = directory / f"{case}.{key}.wasm"
            command = cli, "build", "--project", manifest, "--core", *flags, "--output", path
            result, sample = timed(work, *command)
            require(not result.stderr, result)
            data = path.read_bytes()
            digest = hashlib.sha256(data).hexdigest()
            require(hashes.setdefault(key, digest) == digest, "unstable output")
            require(b"__mb_training_" not in data, "private counter exported")
            if i >= WARMUPS:
                samples[key].append(sample)
            if i == 0:
                sizes[key] = len(data)
                trace = run(work, *command, "--explain-optimizations")
                traces[key] = trace.stderr
                require(path.read_bytes() == data, "trace changed bytes")
                for engine in ("wasmi", "wasmtime"):
                    cmd = new, "run", path, "--engine", engine, *grants
                    result = run(work, *cmd)
                    require(result.stdout == expected and not result.stderr, result)
                    exhausted = subprocess.run([*cmd, "--fuel", "1"], cwd=work, text=True,
                                               capture_output=True, timeout=120)
                    require(exhausted.returncode > 0 and "fuel exhausted" in exhausted.stderr
                            and not exhausted.stdout, exhausted)
    identical = hashes["before"] == hashes["after"]
    if case == "pgo":
        require(not identical and "ReuseScalar: applied" in traces["after"]
                and "ReuseScalar: applied" not in traces["before"], "missing PGO contrast")
    else:
        require(traces["before"] == traces["after"], "planner changed")
    if case in ("arms4", "scalar"):
        require(identical, "negative control changed")
    if case in ("arms5", "arms6", "first", "last"):
        require(not identical, "expected dense rewrite for " + case)
    if real:
        # The log analyzer uses the console, which the import-free harness cannot link.
        for engine in ("wasmi", "wasmtime"):
            for i in range(WARMUPS + SAMPLES):
                for side in (reversed(modes) if i % 2 else modes):
                    path = directory / f"{case}.{side}.wasm"
                    result, point = timed(work, new, "run", path, "--engine", engine, *grants)
                    require(result.stdout == expected and not result.stderr, result)
                    if i >= WARMUPS:
                        samples.setdefault(engine + "-" + side, []).append(point)
    record(out, case, samples, sha256=hashes, bytes=sizes, equal=identical, trace=traces,
           stdout_sha256=hashlib.sha256(expected.encode()).hexdigest())


def compare(out, work, case, manifest, off, on):
    grants = ("--allow", "console") if case == "log-analyzer" else ()
    baseline = work / "baseline.wasm"
    outputs = []
    for cli in [off, on]:
        run(work, cli, "build", "--core", "--project", manifest, "--output", baseline)
        outputs.append(baseline.read_bytes())
    require(outputs[0] == outputs[1], "baseline encoder changed")
    reference = run(work, on, "run", baseline, *grants)
    require(reference.stdout.endswith("Result: Ok(i32(0))\n") if grants else reference.stdout == OK,
            reference)
    pair(out, work, case, manifest, {"before": (off, ["--optimize"]), "after": (on, ["--optimize"])},
         reference.stdout, grants)


def profile(out, work, manifest, src, on):
    # Follow the positive ReuseScalar control in tests/profile.rs.
    source = (BENCH / "optimizer/repeat.mb").read_text()
    src.write_text(source.replace("    Ok(42)", "    assert(pad(1) == 257);\n    Ok(42)") +
                   "fn pad(x:i32)->i32 { var n := x;\n" + "n += 1;\n" * 256 + "n }\n")
    counts = work / "counts"
    samples = []
    for i in range(WARMUPS + SAMPLES):
        counts.unlink(missing_ok=True)
        _, sample = timed(work, on, "build", "--project", manifest, "--profile-generate", counts)
        if i >= WARMUPS:
            samples.append(sample)
    record(out, "training", {"train": samples}, profile_bytes=counts.stat().st_size)
    flags = ["--optimize", "--profile-use", counts]
    pair(out, work, "pgo", manifest, {"before": (on, ["--optimize"]), "after": (on, flags)}, OK)
    cache = work / "cache"
    command = on, "build", "--project", manifest, "--core", *flags, "--cache-dir", cache, "--output"
    run(work, *command, work / "original.wasm")
    src.write_text(source)
    rejected = work / "stale.wasm"
    run(work, *command, rejected, stale=True)
    require(not rejected.exists(), "stale profile published an artifact")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    tools, out = args.tools.resolve(), args.output.resolve()
    off, on = tools / "off", tools / "on"
    out.mkdir(parents=True, exist_ok=False)
    with tempfile.TemporaryDirectory(prefix="mb-switch-") as tmp:
        work = Path(tmp)
        manifest = work / "project.toml"
        shutil.copyfile(FLOW / "project.toml", manifest)
        src = work / "src/main.mb"
        src.parent.mkdir()
        cases = {f"arms{n}": switches(n, None) for n in [4, 5, 6]}
        cases.update(first=switches(6, "first"), last=switches(6, "last"),
                     scalar=(BENCH / "optimizer/scalar.mb").read_text(),
                     async_task=(FLOW / "src/main.mb").read_text())
        for case, text in cases.items():
            src.write_text(text)
            compare(out, work, "async" if case == "async_task" else case, manifest, off, on)
        compare(out, work, "log-analyzer", ROOT / "examples/apps/log-analyzer/project.toml", off, on)
        profile(out, work, manifest, src, on)


if __name__ == "__main__":
    main()
