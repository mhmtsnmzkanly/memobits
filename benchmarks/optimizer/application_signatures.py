"""Compare two Linux release edit_matrix binaries on application signature edits.

Each case checks cold parity in both binaries before alternating live sessions.
Iteration zero loads the original, odd iterations edit it and even ones undo.
Process CPU is repeated for each row of a (case, pair, tool) session.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from source_scale import paired


ROOT = Path(__file__).resolve().parents[2]
# Require exact match counts so fixture drift cannot silently reduce coverage.
EDITS = {
    "reading-parser": [
        ("offset: u32) -> u32 {", "offset: u32, sentinel: u32) -> u32 {", 1),
        ("None => 256,", "None => sentinel,", 1),
        ("byte(input, position)", "byte(input, position, 256)", 4),
    ],
    "event-replay": [
        ("report: share Report) {", "report: share Report, scale: i32) {", 1),
        ("let amount := event.amount;", "let amount := event.amount * scale;", 1),
        ("totals.share(), report.share());", "totals.share(), report.share(), 1);", 2),
    ],
    "stock-ledger": [
        ("fn run_demo()", "fn run_demo(initial: i32)", 1),
        ("if !ledger.receive(101, 30)", "if !ledger.receive(101, initial)", 1),
        ("match run_demo()", "match run_demo(30)", 1),
    ],
}


def stage(root, relative):
    directory = root / relative
    shutil.copytree(ROOT / relative / "src", directory / "src")
    shutil.copyfile(ROOT / relative / "project.toml", directory / "project.toml")
    return directory


def verify(directory, cli):
    """Run both input revisions independently of the editor timers."""
    browser = ROOT / "crates/memobits-runner/web/verify-browser.cjs"
    for version in ("input0", "input1"):
        shutil.copyfile(directory / version, directory / "src/main.mb")
        manifest = directory / "project.toml"
        core = directory / f"{version}.wasm"
        component = directory / f"{version}.component.wasm"
        descriptor = directory / f"{version}.web.json"
        subprocess.run([cli, "test", "--project", manifest], stdout=sys.stderr, check=True)
        for output, flags in ((core, ["--core"]), (component, [])):
            subprocess.run([cli, "build", "--project", manifest, *flags, "--output", output],
                           stdout=sys.stderr, check=True)
        for args in (["--project", manifest], [core], ["--engine", "wasmtime", core], [component]):
            result = subprocess.check_output([cli, "run", *args], text=True)
            if result.strip() != "Result: i32(42)":
                raise RuntimeError(f"{version} {args}: {result}")
        descriptor.write_bytes(subprocess.check_output([cli, "web-descriptor", core]))
        subprocess.run(["node", browser, core, "42", descriptor], check=True, stdout=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("--verify-with", type=Path, metavar="MB",
                        help="also check both variants with the default CLI and Chromium after timing")
    parser.add_argument("--pairs", type=int, default=4)
    parser.add_argument("--rounds", type=int, default=17)
    parser.add_argument("--cases", choices=EDITS, nargs="+", default=list(EDITS))
    args = parser.parse_args()
    if args.pairs < 2 or args.pairs % 2 or args.rounds < 3 or args.rounds % 2 == 0:
        parser.error("use a positive even pair count and odd rounds starting at three")
    binaries = {side: getattr(args, side).resolve(strict=True) for side in ("before", "after")}
    print("lines,case,tool,iteration,ns,rss_kib,functions,errors,semantic,reused,moved,"
          "structural,ownership,declaration_edit,pair,process_cpu_us", flush=True)
    for case in args.cases:
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            if case == "reading-parser":
                # Preserve the manifest's relative dependency path.
                stage(root, Path("crates/memobits-core/portable"))
            directory = stage(root, Path("examples/apps") / case)
            original = (directory / "src/main.mb").read_bytes()
            edited = original.decode("utf-8")
            for old, new, count in EDITS[case]:
                if edited.count(old) != count:
                    raise ValueError(f"{case}: expected {count} occurrences of {old!r}")
                edited = edited.replace(old, new)
            (directory / "input0").write_bytes(original)
            (directory / "input1").write_bytes(edited.encode("utf-8"))
            paired(directory, binaries, len(original.splitlines()), args.rounds, case, args.pairs)
            if args.verify_with:
                verify(directory, args.verify_with.resolve(strict=True))


if __name__ == "__main__":
    main()
