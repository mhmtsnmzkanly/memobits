"""Run frozen source and CLI examples against a supplied installation."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
EXE = ".exe" if os.name == "nt" else ""
OK = "Result: Ok(i32(42))\n"
GRANTED = "Host i32: 42\nResult: i32(7)\n"
DENIED = "missing required capability 'console'"
TESTS = """running 4 tests
test main::checked_addition ... ok
test main::recover_owner ... ok
test main::try_reserve_failure_preserves_contents_and_capacity ... ok
test main::utf8_offsets ... ok

test result: ok. 4 passed; 0 failed; 0 filtered out
"""
FILTERED = """running 1 test
test main::utf8_offsets ... ok

test result: ok. 1 passed; 0 failed; 3 filtered out
"""
FAILED = """running 1 test
test main::deliberate_failure ... FAILED
    assertion failed
     --> src/main.mb:4:5
     4 |     assert(1 == 2);
       |     ^^^^^^^^^^^^^^

test result: FAILED. 0 passed; 1 failed; 0 filtered out
"""
# Primary and related spans in display order (line, column, caret width).
ERRORS = {
    "move": ("BE001", [(4, 5, 6)]),
    "loan": ("BE005", [(4, 5, 14), (3, 17, 6), (5, 5, 4)]),
    "constant": ("LE001", [(1, 17, 9)]),
    "overflow": ("RE007", [(2, 5, 5)]),
}


def check(work, *args, status=0, stdout=None, error="", diagnostic=None):
    proc = subprocess.run(args, cwd=work, stdin=subprocess.DEVNULL, capture_output=True,
                          encoding="utf-8", timeout=60)
    out, err = (s.replace("\\", "/") for s in (proc.stdout, proc.stderr))
    command = " ".join(str(x) for x in args)

    def expect(label, expected, actual):
        if expected != actual:
            raise RuntimeError(f"{command}\n{label}: expected {expected!r}, got {actual!r}"
                               f"\nstdout: {out[-1000:]}\nstderr: {err[-1000:]}")

    expect("exit", status, proc.returncode)
    if stdout is not None or error or diagnostic:
        expect("stdout", stdout or "", out)
    if diagnostic:
        code, expected = ERRORS[diagnostic]
        expect("diagnostic", [code], re.findall(r"^error\[(\w+)\]", err, re.M))
        spans = re.findall(r"--> (?:.*/)?src/main\.mb:(\d+):(\d+)\n[^\n]*\n *\| *(\^+)", err)
        expect("source spans", expected, [(int(l), int(c), len(mark)) for l, c, mark in spans])
    if error:
        expect("stderr contains " + error, True, error in err)
    elif not diagnostic:
        expect("stderr", "", err)
    return out


def exercise(work, options):
    engines = ["wasmi", "wasmtime"] if options.mode == "default" else ["wasmi"]
    mb, runtime = [work / (name + EXE) for name in ("mb", "mb-runtime")]
    identity = None
    for tool in (mb, runtime):
        shutil.copy2(options.bin / tool.name, tool)
        info = json.loads(check(work, tool, "--version", "--json"))
        if (info["tool"], info["profile"], info["engines"]) != (tool.stem, options.mode, engines):
            raise RuntimeError(f"expected {tool.name} {options.mode} {engines}, got {info}")
        del info["tool"]
        if identity is not None and info != identity:
            raise RuntimeError(f"tool identity mismatch: mb {identity}, mb-runtime {info}")
        identity = info

    def project(name):
        folder = work / name
        (folder / "src").mkdir(parents=True)
        manifest = folder / "project.toml"
        shutil.copyfile(HERE / ("console.toml" if name == "console" else "project.toml"), manifest)
        shutil.copyfile(HERE / "cases" / (name + ".mb"), folder / "src/main.mb")
        return "--project", manifest

    def build(name, source, *flags):
        artifact = work / (name + ".wasm")
        check(work, mb, "build", *flags, *source, "--output", artifact)
        if not artifact.is_file() or not artifact.with_suffix(".json").is_file():
            raise RuntimeError(f"missing Wasm or JSON output for {name}")
        return artifact

    values = project("values")
    check(work, mb, "check", *values)
    check(work, mb, "run", *values, stdout=OK)
    check(work, mb, "test", *values, stdout=TESTS)
    tests = build("tests", values, "--tests")
    check(work, mb, "test", tests, stdout=TESTS)
    check(work, mb, "test", tests, "utf8", stdout=FILTERED)
    check(work, mb, "test", *project("failure"), status=1, stdout=FAILED)

    for name in ("move", "loan", "constant"):
        check(work, mb, "check", *project(name), status=1, diagnostic=name)
    overflow = project("overflow")
    check(work, mb, "run", *overflow, status=1, diagnostic="overflow", error="integer overflow")
    console = project("console")
    check(work, mb, "run", *console, status=1, error="error[PE004]: " + DENIED)
    check(work, mb, "run", *console, "--allow", "console", stdout=GRANTED)

    component = build("component", values)
    wit = component.with_suffix(".wit")
    if "export main:" not in wit.read_text(encoding="utf-8"):
        raise RuntimeError(f"missing main export in {wit}")
    for tool in (mb, runtime):
        if options.mode == "default":
            check(work, tool, "run", component, stdout=OK)
        else:
            check(work, tool, "run", component, status=1,
                  error="built without the wasmtime feature")

    core = build("result", values, "--core")
    if core.with_suffix(".wit").exists():
        raise RuntimeError(f"unexpected WIT companion for {core}")
    trap = build("trap", overflow, "--core")
    host = build("host", console, "--core")
    for engine in engines:
        select = "--engine", engine
        check(work, runtime, "run", core, *select, stdout=OK)
        check(work, mb, "run", trap, *select, status=1, diagnostic="overflow", error="integer overflow")
        check(work, runtime, "run", trap, *select, status=1,
              error="integer overflow in addition at src/main.mb:2:5")
        check(work, runtime, "run", host, *select, status=1, error=DENIED)
        check(work, runtime, "run", host, *select, "--allow", "console", stdout=GRANTED)
    check(work, runtime, "run", core, "--engine", "unknown", status=1,
          error="--engine requires wasmi or wasmtime")
    if options.mode == "light":
        check(work, runtime, "run", core, "--engine", "wasmtime", status=1,
              error="built without the wasmtime feature")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--mode", choices=("default", "light"), required=True)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="memobits contracts ") as temp:
        exercise(Path(temp).resolve(), options)
    print(f"Proposed beta contracts passed ({options.mode})")


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, ValueError, KeyError, subprocess.TimeoutExpired) as exc:
        sys.exit(f"Contract failure: {exc}")
