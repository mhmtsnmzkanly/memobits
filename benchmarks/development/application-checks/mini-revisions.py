"""Compare two Mini source trees with a single release compiler on Linux."""
import argparse
import json
from pathlib import Path
import tempfile
import subprocess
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


def run(before, temp):
    case = CASES["mini-vm"][0]
    report = dict(compiler=digest(MB), order=ORDER, input=case[0].decode())
    files = {}
    for arm, folder in [("A", before), ("B", ROOT / "examples/apps/mini-vm")]:
        path = temp / (arm + ".wasm")
        subprocess.run([MB, "build", "--project", folder / "project.toml", "--core",
                        "--output", path], check=True, stdout=subprocess.DEVNULL)
        report[arm] = dict(sha256=digest(path), bytes=path.stat().st_size,
                           minimumFuel=fuel(path,case))
        files[arm] = path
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
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        run(args.before.resolve(), Path(tmp))
