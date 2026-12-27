"""Compare optimized Core builds and CLI runs across the example corpus on Linux."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import time


def run(*args):
    p = subprocess.run(args, check=True, capture_output=True, stdin=subprocess.DEVNULL)
    return p.stdout, p.stderr


def sample(action):
    samples = {"old": [], "new": []}
    for i in range(14):
        for side in (reversed(samples) if i % 2 else samples):
            observation = action(side)
            if i >= 3:
                samples[side].append(observation)
    return samples


def compare(project, tools, directory):
    cores = {side: directory / f"{side}.wasm" for side in tools}
    memory = directory / "rss"

    def build(side, explain=False):
        cmd = [tools[side], "build", "--core", "--optimize", "--project", project,
               "--output", cores[side]]
        if explain:
            return run(*cmd, "--explain-optimizations")[1].decode()
        start = time.perf_counter_ns()
        run("/usr/bin/time", "-f", "%M", "-o", memory, *cmd)
        elapsed = (time.perf_counter_ns() - start) / 1e6
        return round(elapsed, 3), int(memory.read_text())

    build("old", True)
    trace = build("new", True)
    if cores["old"].read_bytes() == cores["new"].read_bytes():
        return None
    result = {
        "bytes": {side: path.stat().st_size for side, path in cores.items()},
        "declined": [line for line in trace.splitlines() if "skipped:" in line],
        "build_ms_rss_kib": sample(build),
    }
    expected = run(tools["new"], "run", "--project", project, "--allow", "console")[0]

    def execute(side):
        start = time.perf_counter_ns()
        actual = run(tools["new"], "run", cores[side], "--engine", engine,
                     "--allow", "console")[0]
        elapsed = (time.perf_counter_ns() - start) / 1e6
        if actual != expected:
            raise ValueError((project, side, engine, actual, expected))
        return round(elapsed, 3)

    for engine in ("wasmi", "wasmtime"):
        result[engine + "_cli_ms"] = sample(execute)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("current", type=Path)
    args = parser.parse_args()
    tools = {"old": args.baseline.resolve(), "new": args.current.resolve()}
    projects = [Path("examples/guide/project.toml")]
    for group in ("topics", "apps"):
        projects.extend(sorted(Path("examples", group).glob("*/project.toml")))
    with tempfile.TemporaryDirectory() as folder:
        for project in projects:
            data = compare(project, tools, Path(folder))
            print(json.dumps({"project": str(project), "change": data}), flush=True)


if __name__ == "__main__":
    main()
