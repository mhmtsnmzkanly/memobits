"""Alternate source inventories and output settings on real Linux CLI projects."""

import argparse
import csv
from hashlib import sha256
from pathlib import Path
import re
import sys
import tempfile

from source_load import ORDER, build
from syntax_reuse import EDITS, PROJECTS, REUSE, child_cpu_ms, copy_sources

MOVED = re.compile(r"^Source IDs reassigned: (\d+) module trees$", re.M)
CHECKED = re.compile(r"^Checked bodies reused: (\d+)$", re.M)


def measure(root, app, compilers, mode, writer, reference_rebinds, trials):
    source = root / "examples/apps" / app / "src"
    entry = source / "main.mb"
    original = entry.read_bytes()
    extras = [source / name for name in ("aaa.mb", "aab.mb")]
    if any(file.exists() for file in extras):
        raise ValueError(f"Inventory probe would overwrite a module in {source}")
    outputs = {side: root / "out" / app / mode / side for side in compilers}
    for output in outputs.values():
        output.mkdir(parents=True)

    # Compare each variant to an uncached build of the original compiler.
    cold = root / "out" / app / mode / "cold"
    cold.mkdir()
    references = {}
    # Each ABBA group contains two trials per compiler, including warmups.
    for i, side in enumerate(ORDER * (2 + trials // 2)):
        trial = i // 2
        alternate = trial % 2 == 1
        # Encode at the original ID once, then alternate two different
        # inventories so every measured move must actually rebind spans.
        shift = (1 if alternate else 2) if mode == "move" and trial else 0
        for index, file in enumerate(extras):
            if index < shift:
                file.write_text("// Shift IDs without changing reachable code.\n")
            else:
                file.unlink(missing_ok=True)
        if mode == "edit":
            entry.write_bytes(original.replace(*EDITS[app], 1) if alternate else original)
        strip = mode == "strip" and alternate
        variant = shift if mode == "move" else alternate
        if variant not in references:
            references[variant], *_ = build(compilers["before"], root, app, cold,
                                              False, False, strip=strip)
        logs = []
        start = child_cpu_ms()
        wasm, wall, rss, _ = build(compilers[side], root, app, outputs[side], True,
                                    mode in ("hit", "retained") and trial > 0, logs=logs,
                                    strip=strip, keep_output=mode == "retained")
        cpu = child_cpu_ms() - start
        if wasm != references[variant]:
            raise ValueError(f"Wasm changed for {app} {mode} {side} {trial}")
        (_, trees), = REUSE.findall(logs[0])
        counts = [int(trees)]
        for pattern in (MOVED, CHECKED):
            match = pattern.search(logs[0])
            counts.append(int(match[1]) if match else 0)
        hits, moved, checked = counts
        if mode == "move" and trial:
            expected = side == "after" or reference_rebinds
            if bool(hits) != expected or moved != hits or checked:
                raise ValueError(f"Unexpected move counts for {app} {side}: {logs}")
        if mode == "strip" and trial and (not hits or moved or (side == "before" and not reference_rebinds and checked)):
            raise ValueError(f"Unexpected switch counts for {app} {side}: {logs}")
        if trial >= 4:
            writer.writerow([app, mode, side, trial - 3, f"{wall:.4f}", f"{cpu:.4f}", rss,
                             *counts, sha256(wasm).hexdigest()])
    if mode == "edit":
        entry.write_bytes(original)
        if references[True] == references[False]:
            raise ValueError(f"Edit did not change {app}")
    for file in extras:
        file.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--projects", nargs="+", choices=PROJECTS,
                        default=["reading-parser", "stream-report", "semver-resolver", "batch-summary"])
    parser.add_argument("--reference-rebinds", action="store_true",
                        help="the baseline already supports source ID moves and checked bodies")
    modes = ("move", "strip", "edit", "hit")
    parser.add_argument("--modes", nargs="+", choices=(*modes, "retained"), default=modes,
                        help="hit clears output before each build, retained keeps the Wasm and locator")
    parser.add_argument("--trials", type=int, default=10,
                        help="measured trials per compiler after four warmups, positive and even")
    args = parser.parse_args()
    if args.trials <= 0 or args.trials % 2:
        parser.error("--trials must be a positive even number to balance execution order")
    compilers = {side: getattr(args, side).resolve(strict=True) for side in ("before", "after")}

    def digests():
        return {side: sha256(path.read_bytes()).hexdigest() for side, path in compilers.items()}

    initial = digests()
    print(initial, file=sys.stderr)
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["app", "mode", "side", "trial", "wall_ms", "cpu_ms", "rss_kib",
                     "trees", "rebased", "checked", "wasm_sha256"])
    with tempfile.TemporaryDirectory() as tmp:
        apps = list(dict.fromkeys(args.projects))
        copy_sources(Path(tmp), apps)
        for app in apps:
            for mode in dict.fromkeys(args.modes):
                if mode != "edit" or app in EDITS:
                    measure(Path(tmp), app, compilers, mode, writer,
                            args.reference_rebinds, args.trials)
                    sys.stdout.flush()
    if digests() != initial:
        raise ValueError("A compiler changed during the run")


if __name__ == "__main__":
    main()
