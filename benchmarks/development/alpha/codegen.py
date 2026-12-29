"""Measure code selection from two release CLIs. Only the candidate needs mb size."""
import argparse
import hashlib
import json
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
CASES = {
    "control": "fn main() -> i32 { 42 }",
    "never": """use portable;
fn main() -> i32 { if false { let result := portable::sin(1.0); result as i32 } else { 42 } }""",
    "list": """use alloc::List;
fn main() -> i32 { var values: List<i32> = [42]; values[0] }""",
    "integer": 'fn main() -> i32 { let x := 42; let s := "{x}"; s.len() as i32 + 40 }',
    "bool": 'fn main() -> i32 { let x := true; let s := "{x}"; s.len() as i32 + 38 }',
    "decimal": 'fn main() -> i32 { let x := 1.25; let s := "{x:.2}"; s.len() as i32 + 38 }',
    "unused": "fn main()->i32 { let a := 1; let b := a; let c := b < 3; let d := !c; 42 }",
}
SIDES = ("before", "after")


def run(*args):
    result = subprocess.run(args, capture_output=True, timeout=60)
    if result.returncode or result.stderr:
        raise ValueError((args, result.stderr, result.stdout[:120]))
    return result.stdout


def modules(report):
    if report["encoding"] == "core":
        yield report
    for section in report["sections"]:
        if "nested" in section:
            yield from modules(section["nested"])


def inspect(reader, path, sidecar=False, expected=b"Result: i32(42)\n", grants=()):
    data = path.read_bytes()
    report = json.loads(run(reader, "size", path, "--json"))
    if len(data) != report["total_bytes"]:
        raise ValueError("size mismatch")
    debug = Path(str(path) + ".debug")
    flags = ["--debug-file", debug] if sidecar else []
    engines = ("wasmi", "wasmtime") if report["encoding"] == "core" else ("wasmtime",)
    for engine in engines:
        out = run(reader, "run", path, "--engine", engine, *flags, *grants)
        if out != expected:
            raise ValueError((path, out))
    functions = [f for module in modules(report) for f in module["functions"]]
    return dict(sha256=hashlib.sha256(data).hexdigest(), bytes=len(data),
                debug_bytes=debug.stat().st_size if sidecar else 0,
                code_bytes=sum(s["total_bytes"] for m in modules(report) for s in m["sections"] if s["kind"] == "code"),
                bodies=len(functions), memories=[mem for m in modules(report) for mem in m["memories"]],
                named=sum(f["name"] is not None for f in functions))


def timed(commands):
    samples = {s: [] for s in SIDES}
    for i in range(-3, 10):
        for side in (reversed(SIDES) if i % 2 else SIDES):
            start = time.perf_counter_ns()
            run(*commands[side])
            ms = (time.perf_counter_ns() - start) / 1e6
            if i >= 0:
                samples[side].append(ms)
    return {s: dict(samples_ms=t, median_ms=statistics.median(t)) for s, t in samples.items()}


def applications(folder, tools):
    results = {}
    for app in ("pid-robot", "xor-mlp", "stream-report"):
        root = ROOT / "examples/apps" / app
        block = (root / "README.md").read_bytes().split(b"## Expected output\n", 1)[1]
        expected = block.split(b"```text\n", 1)[1].split(b"```", 1)[0]
        grants = ["--allow", "console"] if app == "pid-robot" else []
        row = results[app] = {}
        for name, core in (("core", ["--core"]), ("component", [])):
            stats = row[name] = {}
            for mode, flags in (("before", []), ("after", []), ("stripped", ["--strip"]),
                                ("split", ["--split-debug"]),
                                ("named", ["--split-debug", "--function-names"])):
                path = folder / f"{app}-{name}-{mode}.wasm"
                run(tools.get(mode, tools["after"]), "build", "--project", root / "project.toml",
                    "--optimize", "--output", path, *core, *flags)
                stats[mode] = inspect(tools["after"], path, "--split-debug" in flags, expected, grants)
            if not stats["named"]["named"]:
                raise ValueError((app, name, "missing name section"))
            if stats["split"]["sha256"] != stats["stripped"]["sha256"]:
                raise ValueError((app, name, "split changed the public file"))
    return results


def compare(folder, tools):
    data = {"cases": {}, "cli_sha256": {s: hashlib.sha256(t.read_bytes()).hexdigest()
                                       for s, t in tools.items()}}
    for key, source in CASES.items():
        root = folder / key
        (root / "src").mkdir(parents=True)
        (root / "src/main.mb").write_text(source + "\n")
        config = '[package]\nname="size-case"\n[host.cli]\nentry="main::main"\n'
        if key == "never":
            portable = ROOT / "crates/memobits-core/portable"
            config += f'[dependencies.portable]\ntype="source"\npath={json.dumps(str(portable))}\nimport=[]\n'
        manifest = root / "project.toml"
        manifest.write_text(config)
        row = data["cases"][key] = {}
        reader = tools["after"]
        for mode, flags in (("normal", []), ("optimized", ["--optimize"]),
                            ("stripped", ["--optimize", "--strip"]),
                            ("split", ["--optimize", "--split-debug"]),
                            ("named", ["--optimize", "--function-names"])):
            commands = {}
            results = row[mode] = {}
            for side, tool in tools.items():
                if side == "before" and mode in ("split", "named"):
                    continue
                path = root / f"{mode}-{side}.wasm"
                commands[side] = [tool, "build", "--core", "--project", manifest,
                                  "--output", path, *flags]
                run(*commands[side])
                results[side] = inspect(reader, path, mode == "split")
            if mode == "optimized":
                row["build"] = timed(commands)
                row["run"] = timed({s: [reader, "run", cmd[6], "--engine", "wasmi"]
                                    for s, cmd in commands.items()})
                for side, cmd in commands.items():
                    if inspect(reader, cmd[6]) != results[side]:
                        raise ValueError((key, side, "unstable build"))
        if row["split"]["after"]["sha256"] != row["stripped"]["after"]["sha256"]:
            raise ValueError((key, "split changed the public file"))
        if row["named"]["after"]["named"] != row["named"]["after"]["bodies"]:
            raise ValueError((key, "missing names"))
    data["applications"] = applications(folder, tools)
    return data


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for which in SIDES:
        parser.add_argument("--" + which, type=Path, required=True)
    with tempfile.TemporaryDirectory(prefix="mb-sizes-") as tmp:
        print(json.dumps(compare(Path(tmp), vars(parser.parse_args())), indent=2))
