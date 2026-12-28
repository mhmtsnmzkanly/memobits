"""Paired Linux build trials on disposable copies, including real single-file edits."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
import re
import resource
import shutil
import sys
import tempfile

from source_load import APPS, ORDER, ROOT, build

# The first occurrence in each entry changes code without moving later spans.
EDITS = {
    "reading-parser": (b"        50,", b"        51,"),
    "batch-summary": (b"12, 18, 12", b"12, 19, 12"),
    "stream-report": (b"summarize(FEED, 7)", b"summarize(FEED, 8)"),
    "semver-resolver": (b"    Ok(0)\n}", b"    Ok(1)\n}"),
}
CONTROL = "batch-selected"
PROJECTS = (*APPS, "semver-resolver", CONTROL, "mini-games")
REUSE = re.compile(r"^Syntax reused: (\d+) export indexes, (\d+) module trees$", re.M)


def copy_sources(base, apps):
    for package in ("portable", "unicode"):
        path = Path("crates/memobits-core") / package
        shutil.copytree(ROOT / path, base / path, ignore=shutil.ignore_patterns("target"))
    for app in apps:
        dest = base / "examples/apps" / app
        source = ROOT / "examples/apps" / ("batch-summary" if app == CONTROL else app)
        shutil.copytree(source, dest, ignore=shutil.ignore_patterns("target"))
        if app == CONTROL:
            # The dependency changes the graph but adds no reachable source files.
            deps = (ROOT / "examples/apps/reading-parser/project.toml").read_text()
            with (dest / "project.toml").open("a") as manifest:
                manifest.write(deps[deps.index("[dependencies.portable]"):])


def child_cpu_ms():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return 1000 * (usage.ru_utime + usage.ru_stime)


def measure(root, app, compilers, writer, modes):
    entry = root / "examples/apps" / app / "src/main.mb"
    original = entry.read_bytes()
    references = {}
    for mode in modes:
        if mode == "edit" and app not in EDITS:
            continue
        if app == "mini-games" and mode != "hit":
            continue
        directories = {key: root / "out" / app / mode / key for key in compilers}
        for directory in directories.values():
            directory.mkdir(parents=True)
        # Each compiler sees identical alternating contents in ABBA order.
        for i, side in enumerate(ORDER * 7):
            trial = i // 2
            changed = mode == "edit" and trial % 2 == 1
            content = original.replace(*EDITS[app], 1) if changed else original
            if changed and content == original:
                raise ValueError(f"Edit anchor missing for {app}")
            entry.write_bytes(content)
            directory = directories[side]
            path = directory / "cache/memobits-v1.bodies"
            if mode == "fill":
                path.unlink(missing_ok=True)
            exact = mode == "hit" and trial > 0
            cached = mode != "off"
            logs = []
            started = child_cpu_ms()
            wasm, ms, rss, _ = build(compilers[side], root, app, directory, cached,
                                      exact, logs=logs)
            cpu_ms = child_cpu_ms() - started
            matches = REUSE.findall(logs[0])
            if len(matches) != int(side == "after" and cached):
                raise RuntimeError(logs[0])
            indexes, trees = matches[0] if matches else ("", "")
            if matches:
                populated = mode != "fill" and trial > 0
                has_exports = app not in ("batch-summary", "semver-resolver", "mini-games")
                has_tree = mode != "edit" or app != "batch-summary"
                if ((int(indexes) > 0) != (populated and has_exports)
                        or (int(trees) > 0) != (populated and has_tree)):
                    raise ValueError(f"Unexpected syntax counts for {app} {mode} trial {trial}: {matches}")
            if references.setdefault(changed, wasm) != wasm:
                raise ValueError(f"Wasm mismatch for {app} {mode} {side} trial {trial}")
            if trial >= 4:
                writer.writerow([app, mode, side, trial - 3, f"{ms:.4f}", rss,
                                 path.stat().st_size if cached else 0, indexes, trees,
                                 sha256(wasm).hexdigest(), f"{cpu_ms:.4f}"])
        if mode == "edit" and references[True] == references[False]:
            raise ValueError(f"Edit did not change code for {app}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--projects", nargs="+", choices=PROJECTS, default=PROJECTS)
    parser.add_argument("--modes", nargs="+", choices=("off", "fill", "hit", "edit"),
                        default=("off", "fill", "hit", "edit"))
    args = parser.parse_args()
    compilers = {key: getattr(args, key).resolve(strict=True) for key in ("before", "after")}
    digests = {key: sha256(binary.read_bytes()).hexdigest() for key, binary in compilers.items()}
    print(digests, file=sys.stderr)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["app", "mode", "side", "trial", "ms", "rss_kib", "cache_bytes",
                     "indexes", "trees", "wasm_sha256", "cpu_ms"])
    with tempfile.TemporaryDirectory() as tmp:
        apps = list(dict.fromkeys(args.projects))
        copy_sources(Path(tmp), apps)
        for app in apps:
            measure(Path(tmp), app, compilers, writer, dict.fromkeys(args.modes))
            sys.stdout.flush()
    for key, binary in compilers.items():
        if digests[key] != sha256(binary.read_bytes()).hexdigest():
            raise ValueError(f"{key} tool changed during measurement")


if __name__ == "__main__":
    main()
