"""Shared paths, hashing and process checks."""
import hashlib
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
OK = "Result: Ok(i32(42))"


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(*args, cwd, expected=None, rejection=None, env=None):
    proc = subprocess.run(args, cwd=cwd, capture_output=True, timeout=180,
                          encoding="utf-8", errors="replace", env=env, stdin=subprocess.DEVNULL)
    if rejection:
        good = proc.returncode > 0 and rejection in proc.stderr and not proc.stdout
    else:
        good = proc.returncode == 0 and (expected is None or
                                         (proc.stdout == expected + "\n" and not proc.stderr))
    require(good, f"{args}: exit {proc.returncode}\n{proc.stdout[-800:]}\n{proc.stderr[-800:]}")
    return proc.stdout.strip()
