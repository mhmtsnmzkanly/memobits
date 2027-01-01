"""Compare Mini source or compiler revisions with one fixed runner on Linux."""
import argparse
import json
from pathlib import Path
import tempfile
import subprocess
import time
from statistics import median

from compute import MB, ORDER, ROOT, CASES, digest, trial


def fuel(path, case):
    data, status, expected, stderr = case
    low, high = 0, 100_000_000
    while low + 1 < high:
        mid = (low + high) // 2
        run = subprocess.run([MB, "run", path, "--allow", "console", "--exit-code",
                              "--fuel", str(mid)], input=data, capture_output=True, timeout=30)
        if (run.returncode, run.stdout, run.stderr) == (status, expected, stderr):
            high = mid
        elif run.returncode and b"RE006" in run.stderr:
            low = mid
        else:
            raise ValueError(run)
    if high == 100_000_000:
        raise RuntimeError("fuel search cap")
    return high


def run(before, temp, baseline):
    case = CASES["mini-vm"][0]
    report = dict(compiler=digest(MB), runner=digest(MB), order=ORDER, input=case[0].decode())
    files = {}
    builds = {}
    for arm, folder in [("A", before), ("B", ROOT / "examples/apps/mini-vm")]:
        compiler = baseline if arm == "A" else MB
        builds[arm] = [compiler, "build", "--project", folder / "project.toml",
                       "--core", "--output"]
        report[arm] = dict(compiler=digest(compiler), buildMs=[])
    for i, arm in enumerate(ORDER):
        path = temp / f"{arm}-{i}.wasm"
        start = time.perf_counter_ns()
        # With no pipes, Python's POSIX wait(timeout) polls with exponential
        # backoff. Read to EOF instead so a 33 ms build does not time as 64 ms.
        result = subprocess.run([*builds[arm], path], capture_output=True, timeout=30)
        if result.returncode:
            raise RuntimeError((arm, result.returncode, result.stdout, result.stderr))
        report[arm]["buildMs"].append((time.perf_counter_ns() - start) / 1e6)
        if arm in files and digest(path) != report[arm]["sha256"]:
            raise ValueError(f"non-deterministic build in arm {arm}")
        report[arm].update(sha256=digest(path), bytes=path.stat().st_size)
        files[arm] = path
    for arm, path in files.items():
        report[arm].update(minimumFuel=fuel(path, case),
                           medianBuildMs=median(report[arm]["buildMs"]))
    for engine in ("wasmi","wasmtime"):
        samples = {"A": [], "B": []}
        for arm in ORDER:
            samples[arm].append(trial(temp, ["run", files[arm], "--engine", engine,
                                               "--allow", "console", "--exit-code"], case))
        for arm, values in samples.items():
            report[arm][engine] = dict(medianMs=median(x for x,_ in values),
                                       medianRssKiB=median(y for _,y in values), samples=values)
    print(json.dumps(report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("--baseline-mb", type=Path, default=MB)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(args.before.resolve(), Path(tmp), args.baseline_mb.resolve(strict=True))
