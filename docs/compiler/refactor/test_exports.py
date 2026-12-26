"""Compare filter sizes on one precompiled guide artifact at the pinned revision."""
import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def main(mb):
    with tempfile.TemporaryDirectory() as tmp:
        artifact = Path(tmp) / "guide.wasm"
        subprocess.run([mb, "build", "--tests", "--project", "examples/guide/project.toml",
                        "--output", artifact], check=True, stdout=subprocess.DEVNULL)
        digest = hashlib.sha256(artifact.read_bytes()).hexdigest()
        for count, pattern in [(0, "no-such-export"), (1, "tuple_array_values"),
                               (13, "tuples::"), (412, None)]:
            command = [mb, "test", artifact]
            if pattern:
                command.append(pattern)
            samples = []
            for i in range(13):
                start = time.perf_counter_ns()
                result = subprocess.run(command, capture_output=True, text=True, timeout=120, check=True)
                elapsed = (time.perf_counter_ns() - start) / 1e6
                summary = f"test result: ok. {count} passed; 0 failed; {412-count} filtered out"
                if result.stdout.strip().splitlines()[-1] != summary or result.stderr:
                    raise RuntimeError(result)
                if i >= 3:
                    samples.append(elapsed)
            print(json.dumps(dict(sha256=digest, selected=count, median_ms=statistics.median(samples),
                                  trials_ms=samples)), flush=True)


if __name__ == "__main__":
    main(*sys.argv[1:])
