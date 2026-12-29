"""Linux fresh-process comparisons. Run from the repository root, redirect stdout to JSONL.

Use --samples 31 --warmups 3 --mode auto for the verification.py repeat counts.
Each row covers one starting order. --control adds a same-source rebuild comparison.
Disk cache and profile options are deliberately absent. Only the two synthetic
controls execute guest code by default. --run-core also runs real Core builds
with console authority and closed stdin outside the timer.
"""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import signal
import statistics
import subprocess
import tempfile
import time

PROJECTS = ("stock-ledger", "event-replay", "nbody", "bigint", "mini-games", "xor-mlp", "guide")
MANUAL = ("fold-constants", "dead-code", "inline-comparisons", "fixed-indices", "return-copies")
MODES = {
    "check": ["check"],
    "core": ["build", "--core"],
    "component": ["build"],
    "auto": ["build", "--core", "--optimize"],
    **{name: ["build", "--core", "--" + name] for name in MANUAL},
    "manual": ["build", "--core", *("--" + name for name in MANUAL)],
}
# Same positive rewrite case as crates/memobits-cli/tests/optimizer.rs.
FIXTURES = {
    "no-rule": "fn main()->i32 { 42 }",
    "rewrite": "fn main()->i32 { if 6 * 7 == 42 { 42 } else { 0 } }",
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def cpu_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def summarize(points):
    result = {}
    for metric in points[0]:
        values = sorted(p[metric] for p in points)
        result[metric] = dict(median=statistics.median(values),
                              p95=values[math.ceil(0.95 * len(values)) - 1],
                              minimum=values[0], maximum=values[-1],
                              spread=values[-1] - values[0])
    return result


def project_path(name, root):
    if name not in FIXTURES:
        return (Path("examples/guide") if name == "guide" else Path("examples/apps") / name)
    project = root / name
    (project / "src").mkdir(parents=True)
    (project / "project.toml").write_text("[package]\nname='probe'\n[host.cli]\nentry='main::main'\n")
    (project / "src/main.mb").write_text(FIXTURES[name])
    return project


def invoke(command, rss=None):
    # Match verification.py's GNU time wrapper, including its startup and CPU cost.
    args = command if rss is None else ["/usr/bin/time", "-o", rss, "-f", "%M", *command]
    cpu = cpu_ms()
    start = time.perf_counter_ns()
    process = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, start_new_session=True)
    try:
        stdout, stderr = process.communicate(timeout=120)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        process.communicate()
        raise
    wall = (time.perf_counter_ns() - start) / 1e6
    used = cpu_ms() - cpu
    streams = dict(stdout=stdout.decode(), stderr=stderr.decode())
    if process.returncode:
        raise RuntimeError((command, process.returncode, streams))
    point = None if rss is None else dict(wall_ms=wall, cpu_ms=used, rss_kib=int(rss.read_text()))
    return streams, point


def compare(name, project, mode, tools, order, root, options):
    manifest = project / "project.toml"
    flags = [*MODES[mode], "--project", manifest]
    samples = {side: [] for side in tools}
    with tempfile.TemporaryDirectory(dir=root) as directory:
        work = Path(directory)
        rss = root / "rss"
        wasm = work / "app.wasm"
        if mode != "check":
            flags.extend(["--output", wasm])

        seed = {}
        if mode != "check":
            # A different valid artifact exercises replacement and ownership
            # checks without relying on inode changes. Keep companion files
            # together so publication can verify the destination.
            seed_project = root / "seed"
            (seed_project / "src").mkdir(parents=True, exist_ok=True)
            (seed_project / "project.toml").write_text(
                "[package]\nname='seed'\n[host.cli]\nentry='main::main'\n")
            (seed_project / "src/main.mb").write_text("fn main()->i32 { 0 }")
            seed_command = [tools["old"], "build", "--project", seed_project / "project.toml",
                            "--output", wasm]
            if mode != "component":
                seed_command.append("--core")
            invoke(seed_command)
            seed = {p.name: p.read_bytes() for p in work.iterdir() if p.is_file()}
            for file in work.iterdir():
                file.unlink()

        def trial(side, timed=False):
            command = [tools[side], *flags]
            if not timed and mode == "auto":
                command.append("--explain-optimizations")
            # An unchanged build may retain the destination inode. Restore a
            # different valid artifact before timing replacement instead.
            for file in work.iterdir():
                file.unlink()
            if timed:
                for filename, contents in seed.items():
                    (work / filename).write_bytes(contents)
            streams, point = invoke(command, rss if timed else None)
            artifacts = {str(p.relative_to(work)): digest(p)
                         for p in sorted(work.rglob("*")) if p.is_file()}
            if mode != "check":
                required = {"app.wasm", "app.json"}
                if mode == "component":
                    required.add("app.wit")
                if not required.issubset(artifacts):
                    raise RuntimeError((command, "missing output", artifacts))
                if timed and wasm.read_bytes() == seed["app.wasm"]:
                    raise RuntimeError((command, "stale output"))
            guest = None
            if not timed and "--core" in flags and (name in FIXTURES or options.run_core):
                guest, _ = invoke([tools[side], "run", wasm, "--allow", "console"])
                if name in FIXTURES and guest["stdout"] != "Result: i32(42)\n":
                    raise RuntimeError((name, guest))
            return dict(streams=streams, artifacts=artifacts, guest=guest), point

        # Use the same output name for both sides, including path-bearing JSON.
        first, second = order
        before, _ = trial(first)
        after, _ = trial(second)
        if before != after:
            raise RuntimeError((name, mode, order, before, after))
        trace = before["streams"]["stderr"]
        applied = None
        if mode == "auto":
            if "Optimization: Fold:" not in trace and "Skipped optimization: IR size limit" not in trace:
                raise RuntimeError((name, "missing optimizer decisions", trace))
            applied = [line for line in trace.splitlines() if ": applied" in line]
            if name == "no-rule" and applied:
                raise RuntimeError((name, trace))
            if name == "rewrite" and not all(rule + ": applied" in trace for rule in ("Fold", "Prune")):
                raise RuntimeError((name, trace))

        expected = None
        for i in range(options.warmups + options.samples):
            for side in (order if i % 2 == 0 else order[::-1]):
                output, point = trial(side, timed=True)
                if expected is None:
                    expected = output
                if output != expected or output["artifacts"] != before["artifacts"]:
                    raise RuntimeError((name, mode, i, side, before, expected, output))
                if i >= options.warmups:
                    samples[side].append(point)
        stats = {side: summarize(points) for side, points in samples.items()}
        candidate = next(side for side in tools if side != "old")
        delta = {metric: 100 * (stats[candidate][metric]["median"] / old["median"] - 1)
                 for metric, old in stats["old"].items() if old["median"]}
        print(json.dumps(dict(project=name, mode=mode, flags=MODES[mode], starting_order=order,
                              first_measured_order=order[::-1] if options.warmups % 2 else order,
                              cpu=options.cpu, warmups=options.warmups, measured=options.samples,
                              preflight=before, applied=applied, streams=expected["streams"],
                              samples=samples, summary=stats, median_change_pct=delta)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("old", type=Path)
    parser.add_argument("new", type=Path)
    parser.add_argument("--control", type=Path, help="second baseline build, or OLD for A/A")
    parser.add_argument("--project", action="append", choices=(*PROJECTS, *FIXTURES))
    parser.add_argument("--mode", action="append", choices=MODES)
    parser.add_argument("--samples", type=int, default=10)
    parser.add_argument("--warmups", type=int, default=3)
    parser.add_argument("--cpu", type=int, default=min(os.sched_getaffinity(0)))
    parser.add_argument("--run-core", action="store_true")
    options = parser.parse_args()
    if options.samples < 1 or options.warmups < 0 or options.cpu not in os.sched_getaffinity(0):
        parser.error("require positive samples, nonnegative warmups and an available CPU")
    if (options.project and set(options.project) <= FIXTURES.keys()
            and options.mode and "auto" not in options.mode):
        parser.error("synthetic controls require --mode auto")
    os.sched_setaffinity(0, {options.cpu})
    binaries = dict(old=options.old.resolve(), new=options.new.resolve())
    if options.control:
        binaries["control"] = options.control.resolve()
    print(json.dumps(dict(cpu=options.cpu, binaries={
        key: dict(path=str(path), sha256=digest(path)) for key, path in binaries.items()
    })), flush=True)
    with tempfile.TemporaryDirectory(prefix="mb-paired-") as folder:
        root = Path(folder)
        for name in dict.fromkeys(options.project or (*PROJECTS, *FIXTURES)):
            project = project_path(name, root)
            for mode in options.mode or MODES:
                if name in FIXTURES and mode != "auto":
                    continue
                for side in list(binaries)[1:]:
                    tools = {"old": binaries["old"], side: binaries[side]}
                    for order in (tuple(tools), tuple(reversed(tools))):
                        compare(name, project, mode, tools, order, root, options)


if __name__ == "__main__":
    main()
