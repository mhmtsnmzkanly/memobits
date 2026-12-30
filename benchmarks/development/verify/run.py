"""Exercise installed tools in a fresh temporary directory and print one JSON report."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import runpy
import shutil
import sqlite3
import sys
import tempfile
import threading

from compatibility import hashes, rehearse
from support import ROOT, OK, digest, require, run

NATIVE = ROOT / "crates/memobits-runner/platform"
WEB = NATIVE.parent / "web/platform"
APP = NATIVE / "inventory"
EXE = ".exe" if os.name == "nt" else ""
SDK = Path("share/memobits/web")


def candidate_identity(mb, runtime, work, report):
    identity = None
    for name, tool in (("mb", mb), ("mb-runtime", runtime)):
        info = json.loads(run(tool, "--version", "--json", cwd=work))
        require(info.pop("tool") == name, f"wrong executable for {name}")
        require(info["profile"] == report["mode"] and info["engines"] == report["engines"],
                f"unexpected candidate profile or engines: {info}")
        require(info["formats"] == {"artifact": 2, "package": 12, "provider": 1},
                f"review changed compatibility boundaries: {info}")
        require(info["version"] and info["target"] and "revision" in info,
                f"incomplete candidate identity: {info}")
        require(identity is None or info == identity, "candidate tool identities differ")
        identity = info
    return identity


def smoke(work, mb, runtime, report, label="current", previous_guide=None):
    for name in ["topics/numeric", "guide"]:
        project = work / Path(name).name
        source = ROOT / "examples" / name
        if name == "guide" and previous_guide is not None:
            source = previous_guide
        shutil.copytree(source, project, ignore=shutil.ignore_patterns("target"))
        if name == "guide":
            files = {path.as_posix(): sha for path, sha in hashes(project).items()}
            report["guides"][label] = {
                "source": "previous-guide" if previous_guide is not None else "checkout",
                "sha256": hashlib.sha256(json.dumps(files, sort_keys=True).encode()).hexdigest(),
            }
        manifest = project / "project.toml"
        artifact = project.with_suffix(".wasm")
        run(mb, "run", "--project", manifest, cwd=work, expected=OK)
        run(mb, "build", "--core", "--project", manifest, "--output", artifact, cwd=work)
        require(artifact.with_suffix(".json").is_file() and not artifact.with_suffix(".wit").exists(),
                f"invalid Core companion set for {name}")
        for engine in report["engines"]:
            run(runtime, "run", artifact, "--engine", engine, cwd=work, expected=OK)
        report["checks"].append(name)
    summary = run(mb, "test", "--project", manifest, cwd=work).splitlines()[-1]
    count = re.fullmatch(r"test result: ok\. (\d+) passed; 0 failed; 0 filtered out", summary)
    require(count and int(count[1]) and summary in (project / "README.md").read_text(encoding="utf-8"),
            f"guide summary does not match README: {summary}")
    report["guide_tests"] = int(count[1])
    report["guides"][label]["tests"] = report["guide_tests"]
    component = work / "component.wasm"
    run(mb, "build", "--project", manifest, "--output", component, cwd=work)
    require(component.with_suffix(".json").is_file() and
            "export main:" in component.with_suffix(".wit").read_text(), "missing Component companions")
    light = report["mode"] == "light"
    for tool in [mb, runtime]:
        run(tool, "run", component, cwd=work, expected=OK,
            rejection="built without the wasmtime feature" if light else None)
    report["checks"].append("component-refused" if light else "component")


def inventory(work, mb, runtime, options, report):
    site = work / "site"
    env = dict(os.environ, MEMOBITS_MB=str(mb))
    if options.browser:
        if (options.bin / SDK).is_dir():
            installed = mb.parent / SDK
            shutil.copytree(options.bin / SDK, installed)
            report["tools"]["web_builder"] = digest(installed / "platform/build.py")
            run(mb, "build", "--web", "--project", APP, "--output", site, cwd=work)
        else:
            descriptor = options.bin / "examples" / ("web_descriptor" + EXE)
            report["tools"]["web_descriptor"] = digest(descriptor)
            env["MEMOBITS_DESCRIPTOR"] = str(descriptor)
            run(sys.executable, WEB / "build.py", APP, site, cwd=work, env=env)
        (site / "blank.html").write_text("<!doctype html><body></body>")
        version = """(async()=>{const b=await require('playwright').chromium.launch();
            console.log(b.version());await b.close()})().catch(e=>{console.error(e);process.exit(1)})"""
        report["browser"] = "Chromium " + run("node", "-e", version, cwd=NATIVE)
    else:
        report["skipped"]["browser"] = "pass --browser for Chromium page and Worker"
        shutil.copytree(APP / "public", site)
        run(sys.executable, NATIVE / "build.py", APP, site / "app.wasm", cwd=work, env=env)
    wasm = site / "app.wasm"
    report["inventory_wasm"] = digest(wasm)
    report["input"] = digest(site / "stock.txt")
    report["policy"] = {"fixture": str((APP / "policy.json").relative_to(ROOT)),
                        "sha256": digest(APP / "policy.json")}
    requested = threading.Event()
    serve = runpy.run_path(str(NATIVE / "verify.py"))["serve"]
    with serve(site, requested) as base:
        cfg = json.loads((APP / "policy.json").read_text())
        cfg.update(origins=[base.rstrip("/")], endpoints={"1": base + "stock.txt"}, idleMs=3000)
        stock = site / "stock.txt"
        good = stock.read_bytes()
        report["inputs"] = {}
        for case, result, payload in [
            ("stock", 42, good), ("stock-zero", 131069, bytes(4)), ("stock-short", -2, good[:3]),
            ("stock-unknown", -3, b"\xff\xff\x00\x00"),
            ("stock-absent", -1, None), ("stock-denied", -1, good)
        ]:
            if payload is None:
                stock.unlink()
            else:
                stock.write_bytes(payload)
            report["inputs"][case] = digest(stock) if payload is not None else None
            allowed = case != "stock-denied"
            if not allowed:
                cfg["grants"].remove("network")
            cfg["stopOnResult"] = result
            for engine in report["engines"]:
                requested.clear()
                db = work / f"{case}-{engine}.sqlite"
                cfg["storage"]["path"] = str(db)
                policy = work / "private.json"
                policy.write_text(json.dumps(cfg))
                run(runtime, "platform", wasm, "--policy", policy, "--engine", engine, cwd=work,
                    expected=f"Result: i32({result})")
                require(requested.is_set() == allowed, f"unexpected HTTP effect: {case}")
                conn = sqlite3.connect(db)
                try:
                    row = conn.execute("SELECT value FROM mb_values WHERE key=7").fetchone()
                    require(row == ((payload,) if result > 0 else None),
                            f"unexpected storage effect: {case}")
                finally:
                    conn.close()
                report["checks"].append(f"{engine}/{case}/{result}")
            if options.browser:
                requested.clear()
                run("node", NATIVE / "verify.cjs", case, base, report["inventory_wasm"], str(result), cwd=work)
                require(requested.is_set() == allowed, f"unexpected browser HTTP effect: {case}")
                report["checks"].append(f"page+worker/{case}/{result}")
            require(digest(wasm) == report["inventory_wasm"], "inventory Wasm changed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--mode", choices=["default", "light"], required=True)
    parser.add_argument("--browser", action="store_true")
    parser.add_argument("--compat", action="store_true")
    parser.add_argument("--previous-bin", type=Path,
                        help="repeat with the previous writer and current reader, then reverse")
    parser.add_argument("--previous-guide", type=Path, metavar="DIR",
                        help="use this guide tree only with the previous writer during upgrade")
    options = parser.parse_args()
    if options.previous_guide is not None:
        if not (options.compat and options.previous_bin):
            parser.error("--previous-guide requires --compat and --previous-bin")
        for name in ("project.toml", "README.md", "src/main.mb"):
            if not (options.previous_guide / name).is_file():
                parser.error(f"--previous-guide missing {name} in {options.previous_guide}")
    if options.previous_bin and not options.compat:
        parser.error("--previous-bin requires --compat")
    options.bin = options.bin.resolve()
    report = dict(schema=1, mode=options.mode, system=platform.system(), machine=platform.machine(),
                  engines=["wasmi"] + (["wasmtime"] if options.mode == "default" else []),
                  checks=[], guides={}, tools={}, skipped={}, status="failed")
    try:
        report["source"] = run("git", "rev-parse", "HEAD", cwd=ROOT)
        report["dirty"] = bool(run("git", "status", "--porcelain", cwd=ROOT))
        with tempfile.TemporaryDirectory(prefix="mb-install-") as tmp:
            work = Path(tmp).resolve()
            require(ROOT not in work.parents, "set TMPDIR outside the checkout")
            install = work / "bin"
            install.mkdir()
            for name in ["mb", "mb-runtime"]:
                path = Path(shutil.copy2(options.bin / (name + EXE), install))
                report["tools"][name] = digest(path)
            mb, runtime = (install / (name + EXE) for name in ["mb", "mb-runtime"])
            report["candidate"] = candidate_identity(mb, runtime, work, report)
            smoke(work, mb, runtime, report)
            inventory(work, mb, runtime, options, report)
            if options.compat:
                rehearse(work, mb, runtime, report)
                if options.previous_bin:
                    previous = work / "previous"
                    previous.mkdir()
                    for name in ["mb", "mb-runtime"]:
                        path = Path(shutil.copy2(options.previous_bin / (name + EXE), previous))
                        report["tools"]["previous-" + name] = digest(path)
                    for label, writer, reader in [
                        ("upgrade", previous / ("mb" + EXE), runtime),
                        ("rollback", mb, previous / ("mb-runtime" + EXE))
                    ]:
                        folder = work / label
                        folder.mkdir()
                        row = {**report, "checks": []}
                        smoke(folder, writer, reader, row, label,
                              options.previous_guide if label == "upgrade" else None)
                        rehearse(folder, writer, reader, row)
                        report[label] = row["checks"]
                else:
                    report["skipped"]["cross-build"] = "supply --previous-bin with a matching profile"
            else:
                report["skipped"]["compatibility"] = "pass --compat for package rollback"
        report["status"] = "passed"
    except Exception as error:
        print(error, file=sys.stderr)
        report["error"] = type(error).__name__
    print(json.dumps(report, sort_keys=True))
    return int(report["status"] != "passed")


if __name__ == "__main__":
    sys.exit(main())
