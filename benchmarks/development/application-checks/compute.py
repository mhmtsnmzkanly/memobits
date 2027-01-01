"""Compare opt-in codegen with default release mb using fresh Linux processes."""
import hashlib
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
MB = Path(os.environ.get("MEMOBITS_MB") or shutil.which("mb")).resolve(strict=True)
ORDER = "ABBABAAB" * 3
CASES = {
    "cpu-raster": [(b"", 0, b"Result: i32(42)\n", b"")],
    "mini-vm": [
        (b"a=0;b=0;W a<500{b=b+a;a=a+1;}R b;", 0, b"124750\n", b""),
        (b"W 1 {} R 0;", 7, b"", b"error 7 at 0\n"),
        (b"R 1/0;", 6, b"", b"error 6 at 3\n"),
        (b"R 1;\x00", 2, b"", b"error 2 at 4\n"),
    ],
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def trial(temp, command, case):
    data, status, out, err = case
    stats = temp / "rss"
    start = time.perf_counter_ns()
    result = subprocess.run(["/usr/bin/time", "-q", "-o", stats, "-f", "%M", MB, *command],
                            input=data, capture_output=True, timeout=30)
    elapsed = (time.perf_counter_ns() - start) / 1e6
    if (result.returncode, result.stdout, result.stderr) != (status, out, err):
        raise ValueError((command, data, result.returncode, result.stdout[:200], result.stderr[:200]))
    return elapsed, int(stats.read_text())


def compare(name, cases, temp):
    manifest = ROOT / "examples/apps" / name / "project.toml"
    flags = ["--allow", "console"] + (["--exit-code"] if name == "mini-vm" else [])
    for case in cases:
        trial(temp, ["run", "--project", manifest, *flags], case)
    artifacts = {}
    rows = {}
    for arm in "AB":
        for kind in ("core", "component"):
            path = temp / f"{name}-{arm}-{kind}.wasm"
            args = ["build", "--project", manifest, "--output", path]
            if arm == "B":
                args.append("--optimize")
            if kind == "core":
                args.append("--core")
            hashes = set()
            for _ in range(2):
                subprocess.run([MB, *args], stdout=subprocess.DEVNULL, check=True, timeout=60)
                hashes.add(digest(path))
            if len(hashes) != 1:
                raise RuntimeError("non-deterministic build")
            artifacts[path.name] = dict(bytes=path.stat().st_size, sha256=hashes.pop())
            for engine in (["wasmi", "wasmtime"] if kind == "core" else ["wasmtime"]):
                command = ["run", path, "--engine", engine, *flags]
                for case in cases:
                    trial(temp, command, case)
                rows.setdefault(kind + "-" + engine, {})[arm] = command
    results = {}
    for label, commands in rows.items():
        samples = {"A": [], "B": []}
        for arm in ORDER:
            samples[arm].append(trial(temp, commands[arm], cases[0]))
        results[label] = {arm: dict(samples=values, medianMs=median(v[0] for v in values),
                                    medianRssKiB=median(v[1] for v in values))
                          for arm, values in samples.items()}
    return dict(artifacts=artifacts, results=results, cases=len(cases))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(dict(compiler=digest(MB), order=ORDER,
                              workloads={k: compare(k, v, Path(tmp)) for k, v in CASES.items()})))
