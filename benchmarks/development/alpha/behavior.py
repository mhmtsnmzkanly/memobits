"""Frozen A1 source, artifact upgrade and rollback checks for two extracted pairs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile


# Keep the inputs here so a change to a guide or a compiler cannot silently
# change either the source of a saved probe or its expected output.
SOURCES = {
    "cancel": """async fn survey(items: List<u32>) -> u32 {
    var sum: u32 = 0;
    loop item in items {
        sum += (await item) + (await 2u32);
    }
    sum
}

fn main() -> i32 {
    loop _ in 0..128u32 {
        var items: List<u32> = [];
        assert(items.try_reserve(512));
        items.push(7);
        var job := survey(items);
        match job.poll(None) {
            surveyStep::Pending(id, key) => { assert(id == 1); assert(key == 7); }
            _ => assert(false),
        }
        match job.poll(Some((2, 99))) {
            surveyStep::Waiting(id) => assert(id == 1),
            _ => assert(false),
        }
        job.cancel();
    }
    var numbers: List<u32> = List::with_capacity(100);
    numbers.push(42);
    let previous := numbers.capacity();
    assert(!numbers.try_reserve(200_000));
    assert(numbers.len() == 1);
    assert(numbers.capacity() == previous);
    assert(numbers[0] == 42);
    assert(numbers.try_reserve(4096));
    numbers[0] as i32
}
""",
    "console": """use host::cli::io;
use host::cli::io::write_i32;

fn main() -> i32 {
    write_i32(42);
    io::flush(1);
    7
}
""",
    "overflow": """fn increment(x: i32) -> i32 {
    x + 1
}

fn main() -> i32 { increment(2_147_483_647) }
""",
    "division": """fn divide(x: i32) -> i32 {
    42 / x
}

fn main() -> i32 { divide(0) }
""",
    "zeros": """fn signs(x: f32, y: f64) -> i32 {
    assert(x == 0.0f32);
    assert(y == 0.0f64);
    assert(1.0f32 / x < 0.0f32);
    assert(1.0f64 / y > 0.0f64);
    assert(1.0f32 / (-x) > 0.0f32);
    assert(1.0f64 / (-y) < 0.0f64);
    42
}

fn main() -> i32 { signs(-0.0f32, 0.0f64) }
""",
    "powers": """fn render(x: f32, y: f64) -> string {
    "{x:.0}|{x:.2}|{y:.0}|{y:.2}"
}

fn main() -> string { render(1e11f32, 1e23f64) }
""",
    "u32": "fn main() -> u32 { 4294967295 }\n",
    "u64": "fn main() -> u64 { 18446744073709551615 }\n",
}
MANIFEST = """[package]
name = "frozen"
version = "0.1.0"

[host.cli]
entry = "main::main"
"""
FIXED = 'allocator = "fixed"\nfixed_heap_pages = 1\n'
REQUIRED = 'permissions.required = ["console"]\n'
EXPECTED = {
    "cancel": "Result: i32(42)\n",
    "zeros": "Result: i32(42)\n",
    "powers": 'Result: String("99999997952|99999997952.00|99999999999999991611392|99999999999999991611392.00")\n',
    "console": "Host i32: 42\nResult: i32(7)\n",
    "u32": "Result: u32(4294967295)\n",
    "u64": "Result: u64(18446744073709551615)\n",
}
RAW = {"u32": "Result: i32(-1)\n", "u64": "Result: i64(-1)\n"}
TRAPS = {
    "overflow": ("integer overflow in addition", "x + 1", "^^^^^"),
    "division": ("division by zero", "42 / x", "^^^^^^"),
}
LIGHT = ("Components require Wasmtime, built without the wasmtime feature. "
         "Install the default runner or rebuild from source with mb build --core")
DENIED = "missing required capability 'console'; grant with --allow console"


def usage(tool, message):
    prefix = "error[PE004]: " if tool.stem == "mb" else ""
    return prefix + message + "\n"


def sha256(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def invoke(cwd, tool, *args, output=None, error=""):
    result = subprocess.run([tool, *args], cwd=cwd, stdin=subprocess.DEVNULL,
                            capture_output=True, encoding="utf-8", timeout=120)
    stderr = result.stderr.replace("\\", "/")
    expected_status = 1 if error else 0
    if (result.returncode != expected_status
            or (output is not None and result.stdout != output)
            or stderr != error):
        raise RuntimeError(
            f"{cwd}: {tool} {args}\nexpected exit {expected_status}, stdout {output!r}, "
            f"stderr {error!r}\ngot exit {result.returncode}, "
            f"stdout {result.stdout[-1500:]!r}, stderr {stderr[-1500:]!r}")
    return result.stdout


def identity(cwd, directory, mode, engines):
    pair = tuple(directory.resolve(strict=True) / (name + (".exe" if os.name == "nt" else ""))
                 for name in ("mb", "mb-runtime"))
    hashes = {tool.stem: sha256(tool) for tool in pair}
    versions = []
    for tool in pair:
        info = json.loads(invoke(cwd, tool, "--version", "--json"))
        if (info.pop("tool"), info["profile"], info["engines"]) != (tool.stem, mode, engines):
            raise RuntimeError(f"wrong tool or profile for {tool}: {info}")
        versions.append(info)
    if versions[0] != versions[1]:
        raise RuntimeError(f"mismatched tools in {directory}: {versions}")
    return pair, versions[0], hashes


def check_case(cwd, case, tool, *args, source=False):
    command = (tool, "run", *args)
    if case in TRAPS:
        reason, expression, carets = TRAPS[case]
        if tool.stem == "mb":
            diagnostic = (f"error[RE007]: {reason}\n"
                          " --> src/main.mb:2:5\n"
                          f" 2 |     {expression}\n"
                          f"   |     {carets}\n")
        else:
            diagnostic = f"{reason} at src/main.mb:2:5\n"
        invoke(cwd, *command, output="", error=diagnostic)
    elif case == "console":
        invoke(cwd, *command, output="", error=usage(tool, DENIED))
        invoke(cwd, *command, "--allow", "console", output=EXPECTED[case])
    elif case in RAW and not source:
        invoke(cwd, *command, output=RAW[case])
        invoke(cwd, *command, "--display-unsigned", output=EXPECTED[case])
    else:
        invoke(cwd, *command, output=EXPECTED[case])


def write_artifacts(root, side, mb, ledger):
    artifacts = []
    for case, source in SOURCES.items():
        project = root / side / case
        (project / "src").mkdir(parents=True)
        extra = REQUIRED if case == "console" else FIXED if case in ("cancel", "powers") else ""
        (project / "project.toml").write_text(MANIFEST + extra, encoding="utf-8")
        (project / "src/main.mb").write_text(source, encoding="utf-8")
        check_case(project, case, mb, source=True)
        for kind, flags in (("core", ("--core",)), ("component", ())):
            artifact = root / "published" / side / f"{case}.{kind}.wasm"
            artifact.parent.mkdir(parents=True, exist_ok=True)
            invoke(project, mb, "build", *flags, "--output", artifact)
            companions = [artifact, artifact.with_suffix(".json")]
            if kind == "component":
                companions.append(artifact.with_suffix(".wit"))
            magic = b"\0asm\x01\0\0\0" if kind == "core" else b"\0asm\x0d\0\x01\0"
            if not artifact.read_bytes().startswith(magic):
                raise RuntimeError(f"wrong Wasm encoding for {artifact}")
            for path in companions:
                ledger[path] = sha256(path)
            artifacts.append((case, kind, artifact))
    return artifacts


def exercise(root, options):
    engines = ["wasmi", "wasmtime"] if options.mode == "default" else ["wasmi"]
    readers = root / "standalone"
    readers.mkdir()
    pairs, versions, binaries, artifacts, ledger = {}, {}, {}, {}, {}
    for side in ("before", "after"):
        pairs[side], versions[side], binaries[side] = identity(
            readers, getattr(options, side), options.mode, engines)
    if binaries["before"] == binaries["after"]:
        raise RuntimeError(f"identical executable pairs cannot establish an upgrade: {binaries}")
    if versions["before"]["target"] != versions["after"]["target"]:
        raise RuntimeError(f"target mismatch: {versions}")
    for side, pair in pairs.items():
        artifacts[side] = write_artifacts(root, side, pair[0], ledger)
    counts = {}
    for writer, files in artifacts.items():
        for reader, pair in pairs.items():
            count = 0
            for case, kind, path in files:
                for tool in pair:
                    if kind == "component" and options.mode == "light":
                        flags = ("--allow", "console") if case == "console" else ()
                        invoke(readers, tool, "run", path, *flags, output="", error=usage(tool, LIGHT))
                        count += 1
                        continue
                    for engine in engines if kind == "core" else ["wasmtime"]:
                        check_case(readers, case, tool, path, "--engine", engine)
                        count += 1
            counts[f"{writer}->{reader}"] = count
    for side, pair in pairs.items():
        for tool in pair:
            if sha256(tool) != binaries[side][tool.stem]:
                raise RuntimeError(f"executable changed during the run: {tool}")
    for path, digest in ledger.items():
        if sha256(path) != digest:
            raise RuntimeError(f"reader changed published file {path}")
    return {"profiles": versions, "binary_sha256": binaries, "cases": list(SOURCES),
            "artifact_reader_checks": counts,
            "sha256": {str(path.relative_to(root)): digest for path, digest in ledger.items()}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("default", "light"), required=True)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    with tempfile.TemporaryDirectory(prefix="memobits A1 ") as temp:
        report = exercise(Path(temp).resolve(), parser.parse_args())
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"Frozen behavior failure: {exc}")
