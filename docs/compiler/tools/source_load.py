"""Compare two Linux release mb binaries on identical source packages using GNU time."""

import argparse
import hashlib
import json
from pathlib import Path
import re
from statistics import median
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[3]
APPS = ("embedded-config", "reading-parser", "collection-report",
        "cargo-index", "stream-report", "batch-summary")  # Last is dependency-free.
ORDER = ("before", "after", "after", "before")
HIT = re.compile(r"^Build cache hit\. Wasm bodies reused: ([1-9]\d*)/\1$", re.M)


def summary(values):
    return dict(median=median(values), minimum=min(values), maximum=max(values), raw=values)


def build(mb, source_root, app, directory, cached, expect_hit, *, logs=None, strip=False,
          keep_output=False):
    artifact = directory / "app.wasm"
    # Build from a clean output directory while retaining this side's cache.
    # The CLI rejects orphaned locators to protect unrelated output files.
    if not keep_output:
        for path in (artifact, artifact.with_suffix(".json")):
            path.unlink(missing_ok=True)
    rss = directory / "rss"
    command = ["/usr/bin/time", "-f", "%M", "-o", rss, mb, "build", "--core",
               "--project", f"examples/apps/{app}/project.toml", "--output", artifact]
    if cached:
        command.extend(["--cache-dir", directory / "cache"])
    if strip:
        command.append("--strip")
    start = time.perf_counter_ns()
    result = subprocess.run(command, cwd=source_root, stdout=subprocess.DEVNULL,
                            stderr=subprocess.PIPE, text=True, timeout=60)
    elapsed_ms = (time.perf_counter_ns() - start) / 1e6
    if logs is not None:
        logs.append(result.stderr)
    hit = HIT.search(result.stderr)
    if result.returncode or bool(hit) != expect_hit:
        raise RuntimeError(f"{command} exited {result.returncode}, expected hit={expect_hit}\n"
                           f"{result.stderr}")
    wasm = artifact.read_bytes()
    locator = json.loads(artifact.with_suffix(".json").read_text())
    if locator["module"]["sha256"] != hashlib.sha256(wasm).hexdigest():
        raise ValueError(f"Locator mismatch for {app}")
    return wasm, elapsed_ms, int(rss.read_text()), int(hit[1]) if hit else 0


def measure(app, binaries, root, source_root):
    report = {}
    reference = None
    for mode in ("uncached", "exact_hit"):
        directories = {side: root / app / mode / side for side in binaries}
        samples = {side: [] for side in binaries}
        for directory in directories.values():
            directory.mkdir(parents=True)
        # Match the V3 comparison. The first ABBA round warms each side twice.
        for i, side in enumerate(ORDER * 6):
            cached = mode == "exact_hit"
            artifact, ms, rss, reused = build(
                binaries[side], source_root, app, directories[side], cached, cached and i >= 2)
            if reference is None:
                reference = artifact
                report.update(core_bytes=len(artifact), sha256=hashlib.sha256(artifact).hexdigest())
            elif artifact != reference:
                raise ValueError(f"Core changed for {app}, {mode}, {side}, iteration {i}")
            if i >= len(ORDER):
                samples[side].append((ms, rss, reused))
        report[mode] = {}
        for side, runs in samples.items():
            wall, memory, hits = zip(*runs)
            report[mode][side] = dict(wall_ms=summary(wall), peak_rss_kib=summary(memory),
                                      wasm_bodies_reused=hits)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--source-root", type=Path, default=ROOT,
                        help="Checkout or archive containing examples and their source packages")
    parser.add_argument("--projects", nargs="+", choices=APPS, default=APPS)
    args = parser.parse_args()
    binaries = {"before": args.before.resolve(strict=True), "after": args.after.resolve(strict=True)}
    source_root = args.source_root.resolve(strict=True)
    digests = {side: hashlib.sha256(mb.read_bytes()).hexdigest() for side, mb in binaries.items()}
    with tempfile.TemporaryDirectory() as temp:
        results = {app: measure(app, binaries, Path(temp), source_root)
                   for app in dict.fromkeys(args.projects)}
    for side, mb in binaries.items():
        if hashlib.sha256(mb.read_bytes()).hexdigest() != digests[side]:
            raise RuntimeError(f"{side} compiler changed during measurement")
    print(json.dumps(dict(compiler_sha256=digests, warmups_per_side=2, order=ORDER,
                          measured_rounds=5, projects=results), indent=2))


if __name__ == "__main__":
    main()
