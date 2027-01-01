"""Compare exclusive compiler scopes in fresh processes, with artifact parity."""
import argparse
import hashlib
import json
import os
from pathlib import Path
from statistics import median
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
PHASES = "Driver Resolve Lex Parse Semantics Lower Verify Ownership Wasm Encode Package Publish".split()


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def measure(tool, project, flags, out):
    p = subprocess.run([tool, "build", "--core", *flags, "--project",
                        project / "project.toml", "--output", out],
                       env=dict(os.environ, MEMOBITS_PHASES="1"),
                       capture_output=True, text=True, timeout=60)
    rows = {}
    for line in p.stderr.splitlines():
        if line.startswith("mb-phase "):
            _, name, ns, calls, size = line.split()
            if name in rows:
                raise RuntimeError("duplicate phase " + name)
            rows[name] = [int(ns), int(calls), int(size)]
    if p.returncode or list(rows) != PHASES:
        raise RuntimeError((tool, p.stderr, "build with --features compiler-metrics"))
    return digest(out), rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tools", nargs="+", type=lambda p: Path(p).resolve(strict=True))
    parser.add_argument("--fixtures", type=Path, help="directory with RGB Studio and Gelgit V2")
    parser.add_argument("--rounds", type=int, default=12)
    args = parser.parse_args()
    if args.rounds < 2 or args.rounds % 2:
        parser.error("use a positive even number of rounds")
    apps = {"mini": (ROOT / "examples/apps/mini-vm", [])}
    if args.fixtures:
        apps.update(art=(args.fixtures / "rgb-studio/art", ["--lib", "--strip"]),
                    gelgit=(args.fixtures / "gelgit-v2/game", ["--lib", "--strip"]))
    report = {"columns": ["ns", "allocation_requests", "requested_bytes"],
              "compilers": [digest(t) for t in args.tools], "projects": {}}
    with tempfile.TemporaryDirectory() as folder:
        for app, (project, flags) in apps.items():
            hashes = set()
            samples = [[] for _ in args.tools]
            for n in range(-2, args.rounds):
                for i in range(len(args.tools))[::(-1 if n % 2 else 1)]:
                    out = Path(folder) / f"{app}-{i}-{n}.wasm"
                    sha, rows = measure(args.tools[i], project.resolve(), flags, out)
                    hashes.add(sha)
                    if n >= 0:
                        samples[i].append(rows)
            if len(hashes) != 1:
                raise RuntimeError(f"{app} artifact mismatch: {hashes}")
            report["projects"][app] = dict(sha256=hashes.pop(), samples=samples, medians=[
                {k: list(map(median, zip(*(row[k] for row in arm)))) for k in PHASES}
                for arm in samples])
    print(json.dumps(report))


if __name__ == "__main__":
    main()
