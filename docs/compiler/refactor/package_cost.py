"""Compare two release CLIs on isolated package calls. Run at the repository root."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import time


def run(tool, *args):
    result = subprocess.run([tool, *args], capture_output=True, timeout=90)
    if result.returncode:
        raise RuntimeError((args, result.stderr.decode()))
    return result.stdout, result.stderr


def build(tool, root):
    binary = root / "binary"
    if not binary.exists():
        shutil.copytree("examples/apps/binary-package", binary,
                        ignore=shutil.ignore_patterns("target", "memobits.lock"))
    app = binary / "app"
    codec = app / "target/codec.wasm"
    core = app / "target/app.wasm"
    run(tool, "build", "--core", "--lib", "--project", binary / "codec/project.toml",
        "--output", codec)
    run(tool, "lock", "--project", app / "project.toml")
    run(tool, "build", "--core", "--locked", "--project", app / "project.toml",
        "--output", core)
    fixed = root / "fixed"
    files = {
        "project.toml": """[package]
name='app'
[host.cli]
entry='main::run'
allocator='fixed'
[dependencies.codec]
type='source'
memory='isolated'
path='codec'
import=[]
""",
        "codec/project.toml": """[package]
name='codec'
[host.cli]
allocator='fixed'
[exports]
echo='api::echo'
""",
        "codec/src/api.mb": "pub fn echo(value: string) -> string { value }\n",
        "src/main.mb": """use codec::echo;
fn run() -> i32 {
    loop _ in 0..1000 {
        let text := echo("şeker 🌍".concat(""));
        assert(text.len() == 11);
        assert(text.starts_with("şeker 🌍"));
    }
    42
}
""",
    }
    for path, text in files.items():
        dest = fixed / path
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8")
    for target in ("core", "component"):
        flags = ["--core"] if target == "core" else []
        run(tool, "build", *flags, "--project", fixed / "project.toml",
            "--output", fixed / (target + ".wasm"))
    return {"borrow": core, "fixed": fixed / "core.wasm",
            "component": fixed / "component.wasm", "codec": codec}


def measure_emission(tools, root):
    # Same declared outcome as the Component primitive payload regression.
    project = root / "project.toml"
    project.write_text("[package]\nname='component-variant-error'\n[host.cli]\nentry='main::main'\n")
    (root / "src").mkdir()
    (root / "src/main.mb").write_text(
        "pub type Stage [ Queued, InFlight(i32), Done(i32) ]\n"
        "pub type Derived: Error { pub stage: Stage }\n"
        "fn main() -> i32 ! Derived { Err(Derived { code: 17, stage: Stage::InFlight(42) }) }\n")
    for target in ("core", "component"):
        flags = ["--core"] if target == "core" else []
        samples = [[], []]
        expected = None
        out = root / "artifacts"
        for trial in range(23):
            for side in (trial % 2, 1 - trial % 2):
                out.mkdir()
                start = time.perf_counter_ns()
                run(tools[side], "build", *flags, "--project", project,
                    "--output", out / "error.wasm")
                elapsed = time.perf_counter_ns() - start
                files = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in out.iterdir()}
                if expected is None:
                    expected = files
                if files != expected:
                    raise RuntimeError((expected, files))
                if trial == 0:
                    actual = run(tools[side], "run", out / "error.wasm")
                    if actual != (b"Result: Err(component-variant-error::main::Derived, "
                                  b"code=17, stage=variant(InFlight, i32(42)))\n", b""):
                        raise RuntimeError(actual)
                shutil.rmtree(out)
                if trial >= 3:
                    samples[side].append(elapsed)
        print(json.dumps(dict(case="build-error", engine=target, artifacts=expected,
                              before_ns=samples[0], after_ns=samples[1])), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        tools = [args.before.resolve(), args.after.resolve()]
        measure_emission(tools, root)
        records = []
        for index, tool in enumerate(tools):
            paths = build(tool, root)
            records.append({str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
                            for p in sorted(root.rglob("*")) if p.is_file()
                            and p.suffix in (".wasm", ".json", ".lock", ".wit")})
            if index == 0:
                shutil.rmtree(root / "binary")
                shutil.rmtree(root / "fixed")
        if records[0] != records[1]:
            raise RuntimeError(records)
        print(json.dumps(dict(artifacts=records[0])), flush=True)
        for case in ("borrow", "fixed", "component"):
            for engine in (["component"] if case == "component" else ["wasmi", "wasmtime"]):
                flags = [] if engine == "component" else ["--engine", engine]
                samples = [[], []]
                for trial in range(23):
                    for side in (trial % 2, 1 - trial % 2):
                        start = time.perf_counter_ns()
                        result = run(tools[side], "run", *flags, paths[case])
                        elapsed = time.perf_counter_ns() - start
                        if result != (b"Result: i32(42)\n", b""):
                            raise RuntimeError((case, engine, result))
                        if trial >= 3:
                            samples[side].append(elapsed)
                print(json.dumps(dict(case=case, engine=engine, before_ns=samples[0],
                                      after_ns=samples[1])), flush=True)


if __name__ == "__main__":
    main()
