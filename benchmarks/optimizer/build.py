"""Build verified before/after Core pairs on Linux. Use a private output directory."""
import argparse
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
    sources["async"] = flow / "src/main.mb"
    for name, path in sources.items():
        (root / "src/main.mb").write_bytes(path.read_bytes())
        check()
        samples = {key: [] for key in ("before", "after")}
        for i in range(6):
            for key in (reversed(samples) if i % 2 else samples):
                wasm = output / f"{name}.{key}.wasm"
                flags = ["--optimize"] if key == "after" else []
                cli = new if flags else old
                start = time.perf_counter()
                run("/usr/bin/time", "-o", "mem", "-f", "%M", cli,
                    "build", "--core", *flags, "--output", wasm)
                elapsed = (time.perf_counter() - start) * 1000
                if i:
                    samples[key].append((elapsed, int((root / "mem").read_text())))
        for key, values in samples.items():
            wasm = output / f"{name}.{key}.wasm"
            run(new, "build", "--core", *(["--optimize"] if key == "after" else []),
                "--output", "again.wasm")
            if wasm.read_bytes() != (root / "again.wasm").read_bytes():
                raise RuntimeError(f"{name} {key} changed output")
            check(wasm)
            check("--engine", "wasmtime", wasm)
            run(new, "build", *(["--optimize"] if key == "after" else []),
                "--output", "app.wasm")
            check("app.wasm")
            ms, rss = map(statistics.median, zip(*values))
            print(name, key, wasm.stat().st_size, round(ms, 2), rss, flush=True)
