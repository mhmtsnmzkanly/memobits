"""Compare release SHA-256 drivers in balanced pairs with a same-artifact control."""
import argparse
import json
import os
from pathlib import Path
import platform
import random
import statistics
import subprocess
import tempfile

from compare import compiler
from run import BATCH, FUEL, HERE, MIB, checked, command, project, sha

# Each adjacent pair includes both arms. Reverse the starting order in session 2.
ORDER = "ABBABAAB" * 3


def prepare(mb, folder, case, size):
    folder.mkdir()
    expected = project(folder, case, size)
    files = {}
    for kind in ("core", "component"):
        output = folder / (kind + ".wasm")
        flags = ["--core"] if kind == "core" else []
        _, ms = command(mb, "build", "--project", folder / "project.toml", *flags, "--output", output)
        data = output.read_bytes()
        files[kind] = dict(path=output, sha256=sha(data), bytes=len(data), buildMs=ms)
    descriptor = json.loads(command(mb, "web-descriptor", files["core"]["path"])[0])
    if descriptor != dict(sha256=files["core"]["sha256"], required=["console"], optional=[]):
        raise ValueError(descriptor)
    job = dict(artifact=str(files["core"]["path"]), descriptor=descriptor, workerOnly=True,
               samples=3, warmup=3, value=0, expected=expected.removesuffix("Result: Ok(i32(0))\n"))
    return files, expected.encode(), job


def run_cli(mb, engine, artifact, profile=False):
    files, expected, _ = artifact
    flags = ["--engine", "wasmtime"] if engine == "wasmtime" else []
    path = files["component" if engine == "component" else "core"]["path"]
    args = [mb, "run", *flags, path]
    if not profile:
        return checked(args, expected, FUEL)
    stats = path.with_suffix(".time")
    checked(["/usr/bin/time", "-o", stats, "-f", "%M %U %S", *args], expected, FUEL)
    rss, user, system = stats.read_text().split()
    return dict(peakRssKiB=int(rss), userSec=float(user), systemSec=float(system))


def summary(order, times):
    groups = {}
    for arm in "AB":
        values = [t for a, t in zip(order, times, strict=True) if a == arm]
        q1, median, q3 = statistics.quantiles(values, method="inclusive")
        groups[arm] = dict(medianMs=median, iqrMs=q3-q1)
    ratios = []
    for i in range(0, len(order), 2):
        pair = dict(zip(order[i:i+2], times[i:i+2]))
        if min(pair.values()) <= 0:
            return dict(groups=groups, resolutionLimited=True)
        ratios.append(pair["B"] / pair["A"])
    rng = random.Random(42)
    boot = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(4000))
    return dict(groups=groups, medianRatio=statistics.median(ratios), ci95=[boot[99], boot[3899]])


def emit(**data):
    print(json.dumps(data, default=str), flush=True)


def experiment(mb, size, folder):
    cases = ("after", "direct") if size <= 119 else ("sha256", "stream")
    artifacts = {case: prepare(mb, folder / case, case, size) for case in cases}
    if artifacts[cases[0]][1] != artifacts[cases[1]][1]:
        raise ValueError("different reference outputs")
    for case, (files, expected, _) in artifacts.items():
        emit(case=case, size=size, repeat=BATCH if size <= 119 else 1,
             files=files, stdoutSha256=sha(expected))
    engines = ["wasmi", "wasmtime", "component", "worker"] if size <= MIB else ["worker"]
    for session, order in enumerate((ORDER, ORDER.translate(str.maketrans("AB", "BA"))), 1):
        for control in ([True, False] if session == 1 else [False, True]):
            labels = [cases[int(a == "B" and not control)] for a in order]
            for engine in engines:
                info = {}
                if engine == "worker":
                    jobs = [artifacts[label][2] for label in labels]
                    raw = json.loads(command("node", HERE / "browser.cjs", data=json.dumps(jobs).encode())[0])
                    runs = [r["worker"] for r in raw["runs"]]
                    times = [statistics.median(r["timesMs"]) for r in runs]
                    info.update(chromium=raw["chromium"], runs=runs)
                else:
                    times = [run_cli(mb, engine, artifacts[label]) for label in labels]
                    if not control:
                        info["separateProfile"] = {case: run_cli(mb, engine, artifacts[case], True)
                                                   for case in cases}
                emit(session=session, control=control, engine=engine, size=size, order=order,
                     timesMs=times, load=os.getloadavg(), **summary(order, times), **info)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mb", default="mb", type=compiler)
    parser.add_argument("sizes", nargs="+", type=int, choices=(3, 55, 56, 63, 64, 65, 119, 4096, MIB, 16*MIB))
    options = parser.parse_args()
    emit(revision=command("git", "-C", HERE, "rev-parse", "HEAD")[0].decode().strip(),
         rust=subprocess.check_output(["rustc", "-V"]).decode().strip(), compiler=sha(options.mb.read_bytes()),
         system=platform.platform(), cpus=sorted(os.sched_getaffinity(0)), fuel=FUEL, load=os.getloadavg())
    for length in options.sizes:
        with tempfile.TemporaryDirectory(prefix="mb-paired-") as tmp:
            experiment(options.mb, length, Path(tmp))
