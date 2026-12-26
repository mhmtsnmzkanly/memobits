"""Time the default workspace suite and rank test binaries by libtest duration."""
import json
import os
import re
import subprocess
import sys
import time


def main():
    command = ["cargo", "test", "--locked", "--workspace", "--no-fail-fast"]
    start = time.monotonic()
    rows = []
    label = None
    with subprocess.Popen(command, env={**os.environ, "CARGO_TERM_COLOR": "never"},
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True) as proc:
        for line in proc.stdout:
            print(line, file=sys.stderr, end="", flush=True)
            running = re.match(r"\s*Running (.+) \((.+)\)\s*$", line)
            if running:
                label = running[1] + " / " + os.path.basename(running[2]).rsplit("-", 1)[0]
            if line.strip().startswith("Doc-tests "):
                label = line.strip()
            summary = re.match(r"test result: ok\. (\d+) passed; 0 failed; (\d+) ignored;"
                               r".*finished in ([0-9.]+)s", line)
            if summary:
                if not label:
                    raise RuntimeError("missing test executable name")
                rows.append(dict(target=label, passed=int(summary[1]), ignored=int(summary[2]),
                                 seconds=float(summary[3])))
                label = None
    if proc.returncode or not rows:
        raise SystemExit(proc.returncode or 1)
    print(json.dumps(dict(wall_seconds=round(time.monotonic() - start, 3),
                          test_seconds=sum(row["seconds"] for row in rows),
                          passed=sum(row["passed"] for row in rows),
                          ignored=sum(row["ignored"] for row in rows),
                          slowest=sorted(rows, key=lambda r: -r["seconds"])[:10]), indent=2))


if __name__ == "__main__":
    main()
