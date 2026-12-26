"""Linux compiler baseline. Run at repository root with glibc memusage and GNU time."""
import argparse
import contextlib
import io
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
import compiler_baseline as baseline


def heap(command, expected=None):
    # Instrument separately, never report instrumented timing as normal wall time.
    result = subprocess.run(["memusage", *command], capture_output=True, check=True,
                            env={**os.environ, "LC_ALL": "C"}, timeout=120)
    if expected is not None and result.stdout.decode().strip() != expected:
        raise RuntimeError(result.stdout)
    log = re.sub(r"\x1b\[[0-9;]*m", "", result.stderr.decode())
    summary = re.search(r"heap total: (\d+), heap peak: (\d+)", log)
    calls = re.findall(r"^\s*(malloc|calloc|realloc)\|\s*(\d+)", log, re.M)
    if not summary or len(calls) != 3:
        raise RuntimeError(log[:500])
    return {**{k: int(v) for k, v in calls}, "heap_total": int(summary[1]),
            "heap_peak": int(summary[2])}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary")
    parser.add_argument("--test-check", action="store_true",
                        help="Measure just the test target of each project")
    args = parser.parse_args()
    modes = [("check", ["check"]), ("core", ["build", "--core"]),
             ("component", ["build"])]
    if args.test_check:
        modes = [("check-tests", ["check", "--tests"])]
    with tempfile.TemporaryDirectory() as tmp:
        for project in ("topics/basics", "apps/csv", "guide"):
            for kind, options in modes:
                command = [args.binary, *options, "--project", f"examples/{project}/project.toml"]
                artifact = None
                if kind in ("core", "component"):
                    artifact = Path(tmp) / f"{kind}.wasm"
                    command += ["--output", str(artifact)]
                output = io.StringIO()
                with contextlib.redirect_stdout(output):
                    baseline.measure(command, Path(tmp), artifact)
                row = json.loads(output.getvalue())
                del row["command"]
                samples = [heap(command) for _ in range(3)]
                row.update(project=project, kind=kind,
                           heap_median={k: statistics.median(s[k] for s in samples)
                                        for k in samples[0]})
                print(json.dumps(row), flush=True)


if __name__ == "__main__":
    main()
