#!/usr/bin/env python3
"""A0 operation witnesses for an installed Linux tool pair and Web SDK."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[3]
DEV = ROOT / "benchmarks/development"
IGNORE = shutil.ignore_patterns("target", "node_modules", "__pycache__", ".git")
OK = "Result: Ok(i32(42))\n"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(path):
    return {p.relative_to(path).as_posix(): digest(p) for p in sorted(path.rglob("*")) if p.is_file()}


def exercise(work, install, mode):
    mb, runtime = [work / tool for tool in ("mb", "mb-runtime")]
    for tool in (mb, runtime):
        shutil.copy2(install / tool.name, tool)
    sdk = Path("share/memobits/web")
    shutil.copytree(install / sdk, work / sdk, ignore=IGNORE)
    for source, name in [(ROOT / "examples/guide", "guide"),
                         (ROOT / "examples/topics/numeric", "numeric"),
                         (ROOT / "crates/memobits-core/portable", "portable"),
                         (DEV / "contracts", "contracts"), (DEV / "dispatch-desk", "desk")]:
        shutil.copytree(source, work / name, ignore=IGNORE)
    env = dict(os.environ, HOME=str(work), PYTHONDONTWRITEBYTECODE="1")
    env["PLAYWRIGHT_BROWSERS_PATH"] = os.environ.get(
        "PLAYWRIGHT_BROWSERS_PATH",
        str(Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "ms-playwright"))
    report = {"schema": 1, "mode": mode, "python": platform.python_version(),
              "tools": {p.name: digest(p) for p in (mb, runtime)}, "sdk": tree(work / sdk),
              "fixtures": {name: tree(work / name) for name in ("guide", "numeric", "portable", "contracts", "desk")},
              "checks": []}

    def run(case, *args, refusal=None, stdin="", expected=None, timeout=180):
        proc = subprocess.run(args, cwd=work, env=env, encoding="utf-8", input=stdin,
                              capture_output=True, timeout=timeout)
        out, err = proc.stdout, proc.stderr
        success = (proc.returncode == 0 and not err if refusal is None else
                   proc.returncode == 1 and refusal in err and not out)
        require(success and (expected is None or out == expected),
                f"{case}: exit {proc.returncode}\n{out[-1200:]}\n{err[-1200:]}")
        report["checks"].append({"case": case, "exit": proc.returncode,
                                 "stdout_sha256": hashlib.sha256(out.encode()).hexdigest(),
                                 "refusal": refusal})
        return out

    for tool in (mb, runtime):
        info = json.loads(run(tool.name, tool, "--version", "--json"))
        require(info.pop("tool") == tool.name and info["profile"] == mode
                and info["target"] == "x86_64-unknown-linux-gnu", info)
        require(info == report.setdefault("identity", info), "tool version mismatch")

    run("contracts", sys.executable, "contracts/run.py", "--bin", work, "--mode", mode,
        expected=f"Proposed beta contracts passed ({mode})\n", timeout=600)
    run("guide-main", mb, "run", "--project", "guide/project.toml", expected=OK)
    for name, tests in [
        ("guide", ["checked_arithmetic", "explicit_drop", "key_map_replaces_values_and_takes_owned_entries",
                   "nested_requests_are_delivered_once", "resume_loop_without_replaying_work",
                   "file_input_uses_only_mapped_names", "file_creation_never_accepts_a_guest_path"]),
        ("portable", ["ordered_bounded_tasks_cancel_and_wake", "fixed_decimal_rounds_once_to_nearest_even",
                      "fixed_decimal_bounds", "scan_significant_digits_and_exponent",
                      "scan_requires_complete_ascii_input", "power_precision_and_extremes"])]:
        log = run(name, mb, "test", "--project", name + "/project.toml", timeout=600)
        for test in tests:
            require("::" + test + " ... ok" in log, "missing witness " + test)
        report[name] = {"witnesses": tests, "summary": log.strip().splitlines()[-1]}

    (work / "input.txt").write_text("fixture", encoding="utf-8")
    log = run("mapped-path-denial", mb, "test", "--project", "guide/project.toml",
              "--allow-read", "source=input.txt", "--allow-write", "report=output.txt", "host_services")
    for name in ("file_input_uses_only_mapped_names", "file_creation_never_accepts_a_guest_path"):
        require("::" + name + " ... ok" in log, name)
    require(not (work / "output.txt").exists() and not (work / "report").exists(), "unexpected file creation")

    # Required mappings complement the guide's optional grant probes.
    files = work / "files"
    (files / "src").mkdir(parents=True)
    (files / "project.toml").write_text(
        "[package]\nname='files'\n[host.cli]\nentry='main::main'\n"
        "permissions.required=['fs_read','fs_write']\n", encoding="utf-8")
    (files / "src/main.mb").write_text("""
use host::cli::{fs};
fn main() -> i32 {
    let value := fs::read("source") ?? "missing";
    if fs::create("report", value.borrow()) != 1 { return 1; }
    if fs::create("report", "overwrite") != 0 { return 2; }
    42
}
""", encoding="utf-8")
    report["fixtures"]["files"] = tree(files)
    read = ("--allow-read", "source=" + str(work / "input.txt"))
    write = ("--allow-write", "report=" + str(work / "output.txt"))
    for missing, granted in [("fs_read", write), ("fs_write", read)]:
        run("missing-" + missing, mb, "run", "--project", files / "project.toml", *granted,
            refusal=f"missing required capability '{missing}'")
        require(not (work / "output.txt").exists(), "write before grants")
    run("named-copy", mb, "run", "--project", files / "project.toml", *read, *write, expected="Result: i32(42)\n")
    require((work / "output.txt").read_bytes() == b"fixture", "unexpected copy contents")

    project = ("--project", "numeric/project.toml")
    trace = run("debug", mb, "debug", *project, "--break", "main:4",
                stdin="stats\nstep\nclear\ncontinue\n")
    require(trace.count("Stopped ") >= 2 and all(s in trace for s in
            ("Stopped main:4", "linear bytes", "Completed ")), trace)
    run("bad-line", mb, "debug", *project, "--break", "main:999", refusal="no executable line")
    run("optimized-split", mb, "build", *project, "--core", "--optimize", "--split-debug",
        "--output", "answer.wasm")
    debug = work / "answer.wasm.debug"
    run("debug-pair", runtime, "run", "answer.wasm", "--debug-file", debug, expected=OK)
    size = json.loads(run("size", mb, "size", "answer.wasm", "--json"))
    require(size["total_bytes"] == (work / "answer.wasm").stat().st_size, size)
    report["artifact"] = {"bytes": size["total_bytes"], "sha256": digest(work / "answer.wasm"),
                          "debug_sha256": digest(debug)}
    damaged = bytearray(debug.read_bytes())
    damaged[-1] ^= 1
    (work / "broken.debug").write_bytes(damaged)
    run("bad-debug", runtime, "run", "answer.wasm", "--debug-file", "broken.debug",
        refusal="debug file checksum mismatch")
    (work / "broken.wasm").write_bytes(b"invalid!")
    run("bad-size", mb, "size", "broken.wasm", "--json", refusal="cannot measure Wasm")

    run("desk-build", mb, "build", "--web", "--project", "desk/app", "--output", "site")
    report["site"] = tree(work / "site")
    report["node"] = run("node", "node", "--version").strip()
    browser = json.loads(run("browser-pin", "node", "-e", """
const path = require('node:path');
const pkg = require.resolve('playwright/package.json');
const core = require.resolve('playwright-core/package.json', {paths:[path.dirname(pkg)]});
const browser = require(path.join(path.dirname(core), 'browsers.json')).browsers
    .find(b => b.name === 'chromium');
console.log(JSON.stringify({playwright:require(pkg).version, chromium:browser.browserVersion,
    revision:browser.revision}));
"""))
    require(browser == {"playwright": "1.66.1", "chromium": "161.0.8219.4", "revision": "1260"},
            f"browser differs from the A0 pin: {browser}")
    line = run("desk-worker", "node", "desk/check.cjs", mb, work / "site")
    require(line.startswith("Dispatch Desk passed save retry") and
            line.strip().endswith(" " + browser["chromium"]), line)
    report["browser"] = browser
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--mode", choices=["light", "default"], required=True)
    args = parser.parse_args()
    require(sys.platform == "linux" and platform.machine() == "x86_64", "Linux x86-64 required")
    with tempfile.TemporaryDirectory(prefix="mb-scope-") as temp:
        print(json.dumps(exercise(Path(temp).resolve(), args.bin.resolve(), args.mode), sort_keys=True))
