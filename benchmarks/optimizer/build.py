"""Build verified before/after Core pairs on Linux. Use a private output directory."""
import argparse
import json
import pathlib
import statistics
import subprocess
import tempfile
import time

Path = pathlib.Path
here = Path(__file__).resolve().parent
args = argparse.ArgumentParser(description=__doc__)
args.add_argument("baseline", type=Path)
args.add_argument("output", type=Path)
args.add_argument("--current", type=Path, default=Path("target/debug/mb"))
args.add_argument("--baseline-optimized", action="store_true",
                  help="compare both planners with --optimize instead of using the baseline default")
options = args.parse_args()
old, new = options.baseline.resolve(), options.current.resolve()
output = options.output.resolve()
output.mkdir(exist_ok=True, parents=True)


def run(*cmd):
    p = subprocess.run(cmd, cwd=root, capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError((cmd, p.stderr))
    return p.stdout.strip()


def check(*cmd):
    result = run(new, "run", *cmd)
    if result != "Result: Ok(i32(42))":
        raise RuntimeError((cmd, result))


with tempfile.TemporaryDirectory() as work:
    root = Path(work)
    (root / "src").mkdir()
    flow = here.parent / "task-flow"
    (root / "project.toml").write_bytes((flow / "project.toml").read_bytes())
    sources = {p.stem: p for p in sorted(here.glob("*.mb"))}
    # One removable return copy surrounded by many checked additions.
    sparse = root / "sparse.mb"
    sparse.write_text(
        "fn count(x:i32)->i32 { var n := x;\n" + "n += 1;\n" * 256 +
        "n }\nfn main()->i32 ! Error { assert(count(1) == 257); Ok(42) }\n"
    )
    sources["sparse"] = sparse
    sources["async"] = flow / "src/main.mb"
    for name, path in sources.items():
        (root / "src/main.mb").write_bytes(path.read_bytes())
        check()
        samples = {key: [] for key in ("before", "after")}
        modes = {"before": (old, ["--optimize"] if options.baseline_optimized else []),
                 "after": (new, ["--optimize"])}
        for i in range(14):
            for key in (reversed(samples) if i % 2 else samples):
                wasm = output / f"{name}.{key}.wasm"
                cli, flags = modes[key]
                start = time.perf_counter()
                run("/usr/bin/time", "-o", "mem", "-f", "%M", cli,
                    "build", "--core", *flags, "--output", wasm)
                elapsed = (time.perf_counter() - start) * 1000
                if i >= 3:
                    samples[key].append((elapsed, int((root / "mem").read_text())))
        for key, values in samples.items():
            wasm = output / f"{name}.{key}.wasm"
            cli, flags = modes[key]
            run(cli, "build", "--core", *flags,
                "--output", "again.wasm")
            if wasm.read_bytes() != (root / "again.wasm").read_bytes():
                raise RuntimeError(f"{name} {key} changed output")
            check(wasm)
            check("--engine", "wasmtime", wasm)
            run(cli, "build", *flags,
                "--output", "app.wasm")
            check("app.wasm")
            (output / f"{name}.{key}.samples.json").write_text(json.dumps({
                "wall_ms_rss_kib": values,
                "component_bytes": (root / "app.wasm").stat().st_size,
            }) + "\n")
            ms, rss = map(statistics.median, zip(*values))
            print(name, key, wasm.stat().st_size, round(ms, 2), rss, flush=True)
        # Also verify that the default artifact has not changed.
        for cli, side in ((old, "old"), (new, "new")):
            run(cli, "build", "--core", "--output", f"{side}.wasm")
        if (root / "old.wasm").read_bytes() != (root / "new.wasm").read_bytes():
            raise RuntimeError(f"{name} changed default output")
