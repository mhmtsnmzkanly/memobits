"""Interleave SHA-256 implementations on the same messages and check retained code."""
import argparse
import json
from pathlib import Path
import shutil
import tempfile

from run import MIB, measure, sha


def compiler(path):
    return Path(shutil.which(path) or path).resolve(strict=True)


def compare(opts, size):
    short = size <= 119
    generic = "after" if short else "sha256"
    cases = [
        ("previous", opts.previous_mb, generic),
        ("generic", opts.mb, generic),
        ("dedicated", opts.mb, "direct" if short else "stream"),
    ]
    if short:
        cases.insert(0, ("fixed", opts.previous_mb, "before"))
    hashes = {mb: sha(mb.read_bytes()) for _, mb, _ in cases}
    artifacts = {}
    transcript = None
    for cycle in range(opts.rounds):
        for label, mb, case in cases:
            # A separate process and fresh browser per variant. Check fuel once
            # per artifact for small cases, outside the reported timings.
            job = argparse.Namespace(mb=mb, functions=True, cli_only=False, worker_only=False,
                                     minimum_fuel=cycle == 0 and size <= 4096, samples=3, warmup=1)
            with tempfile.TemporaryDirectory(prefix="mb-sha256-") as folder:
                row = measure(job, Path(folder), case, size, previous=label == "previous")
            if transcript is None:
                transcript = row["stdoutSha256"]
            core = row["core"]
            if transcript != row["stdoutSha256"] or artifacts.setdefault(label, core["sha256"]) != core["sha256"]:
                raise ValueError(f"{label}: changed transcript or unstable Core artifact")
            if label == "dedicated":
                modules = {name.split("::")[1] for name in core["functions"] if name.startswith("hashing@")}
                if modules != {"sha"}:
                    raise ValueError(f"unexpected hashing modules in the dedicated build: {modules}")
            print(json.dumps({"variant": label, "round": cycle + 1, "compiler": hashes[mb], **row}), flush=True)
        cases.append(cases.pop(0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mb", default="mb", type=compiler)
    parser.add_argument("--previous-mb", type=compiler, help="release compiler for the two historical packages")
    parser.add_argument("--rounds", default=3, type=int)
    parser.add_argument("sizes", type=int, choices=(3, 119, 4096, MIB), nargs="+")
    options = parser.parse_args()
    if options.rounds < 1:
        parser.error("rounds must be positive")
    options.previous_mb = options.previous_mb or options.mb
    for length in options.sizes:
        compare(options, length)
