"""Alternate release CLIs on short Core builds, checking output after each run."""
import json
from pathlib import Path
import resource
import subprocess
import sys
import tempfile
import time


def cpu_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return (usage.ru_utime + usage.ru_stime) * 1000


def main(old, new):
    with tempfile.TemporaryDirectory() as directory:
        artifact = Path(directory) / "output.wasm"
        for project in ("topics/basics", "apps/csv", "guide"):
            expected = None
            data = {"old": [], "new": []}
            for trial in range(44):
                pair = [("old", old), ("new", new)]
                for label, binary in pair[::(-1 if trial % 2 else 1)]:
                    command = [binary, "build", "--core", "--project",
                               f"examples/{project}/project.toml", "--output", artifact]
                    cpu = cpu_ms()
                    start = time.perf_counter_ns()
                    subprocess.run(command, check=True, stdout=subprocess.PIPE, timeout=120)
                    wall = (time.perf_counter_ns() - start) / 1e6
                    used = cpu_ms() - cpu
                    actual = artifact.read_bytes()
                    if expected is None:
                        expected = actual
                    if expected != actual:
                        raise RuntimeError(f"changed bytes in {project} at trial {trial}")
                    if trial >= 4:
                        data[label].append(dict(cpu_ms=used, wall_ms=wall))
            print(json.dumps(dict(metric="paired-core", project=project, **data)))


if __name__ == "__main__":
    main(*sys.argv[1:])
