"""Compare ownership status and exact output on the same tracked CLI fixtures."""
import argparse
from collections import Counter
from pathlib import Path
import subprocess


def observe(binary, path):
    result = subprocess.run([binary, "ownership", path], capture_output=True, timeout=30)
    if result.returncode not in (0, 1):
        raise RuntimeError((path, result.returncode, result.stderr[:500]))
    return result.returncode, result.stdout, result.stderr


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    paths = subprocess.check_output(
        ["git", "ls-files", "-z", "crates/memobits-cli/tests/fixtures/cli/*.mb"]
    ).decode().split("\0")
    counts = Counter()
    for path in filter(None, paths):
        before = observe(args.baseline.resolve(), path)
        after = observe(args.candidate.resolve(), path)
        if before != after:
            raise RuntimeError(f"{path}: {before!r} != {after!r}")
        counts[before[0]] += 1
    if not counts[0] or not counts[1]:
        raise RuntimeError("expected both accepted and rejected inputs")
    print(f"{counts[0]} accepted, {counts[1]} rejected, all observations identical")


if __name__ == "__main__":
    main()
