"""Bundle a native Memobits tool pair and its SDK, then test the extracted ZIP."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[2]
WEB = ROOT / "crates/memobits-runner/web"
SDK = Path("share/memobits/web")
TOOLS = ("mb", "mb-runtime")
SESSIONS = ("task-group.mjs", "list-session.mjs", "worker-session.mjs", "state-worker.mjs")
EXE = ".exe" if os.name == "nt" else ""


def run(tool, cwd, *args):
    env = os.environ.copy()
    for key in ("MEMOBITS_MB", "MEMOBITS_DESCRIPTOR"):
        env.pop(key, None)
    env["PATH"] = os.pathsep.join((str(Path(sys.executable).parent), env.get("PATH", "")))
    return subprocess.check_output([tool, *args], cwd=cwd, env=env, timeout=120).decode("utf-8")


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def files(binaries):
    for name in TOOLS:
        yield binaries / (name + EXE), Path(name + EXE), 0o755
    for pattern in (
        "host.mjs", "isolated-limits.mjs", *SESSIONS, "platform/*.mb", "platform/*.mjs",
        "platform/imports.toml", "platform/build.py", "platform/index.html",
        "platform/offline.js", "platform/example/src/main.mb", "platform/example/policy.json",
    ):
        sources = sorted(WEB.glob(pattern))
        require(sources, f"missing Web SDK input: {pattern}")
        for path in sources:
            yield path, SDK / path.relative_to(WEB), 0o644


def write_archive(path, binaries):
    with zipfile.ZipFile(path, "x") as archive:
        for source, relative, mode in files(binaries):
            require(source.is_file() and not source.is_symlink(), f"invalid input: {source}")
            info = zipfile.ZipInfo(relative.as_posix())
            info.create_system = 3  # Unix mode bits also survive Windows packaging.
            info.external_attr = (0o100000 | mode) << 16
            info.compress_type = zipfile.ZIP_DEFLATED
            with source.open("rb") as src, archive.open(info, "w") as dest:
                shutil.copyfileobj(src, dest)


def verify(path, work, args):
    install = work / "installed tools"
    with zipfile.ZipFile(path) as archive:
        archive.extractall(install)
        for name in TOOLS:
            filename = name + EXE
            mode = (archive.getinfo(filename).external_attr >> 16) & 0o777
            require(mode == 0o755, f"missing executable mode on {filename}")
            # Python's zipfile does not apply stored Unix modes during extraction.
            (install / filename).chmod(mode)
    pair = []
    for name in TOOLS:
        report = json.loads(run(install / (name + EXE), work, "--version", "--json"))
        require(report.pop("tool") == name, f"wrong tool in {name}")
        pair.append(report)
    mb, runtime = (install / (name + EXE) for name in TOOLS)
    require(pair[0] == pair[1], f"tool versions differ: {pair}")
    build = pair[0]
    require(build["profile"] == args.profile, f"wrong profile: {build}")
    engines = ["wasmi", "wasmtime"] if args.profile == "default" else ["wasmi"]
    require(build["engines"] == engines, f"wrong engines: {build}")
    if args.target:
        require(build["target"] == args.target, f"wrong target: {build}")
    if args.revision:
        require(build["revision"] == args.revision, f"wrong revision: {build}")
    require(re.fullmatch(r"[a-zA-Z0-9_.-]+", build["target"]), "invalid target triple")

    # Test the extracted executables against expectations independent of
    # the generated starters and the current compiler's output.
    subprocess.run(
        [sys.executable, "-B", ROOT / "benchmarks/development/contracts/run.py",
         "--bin", install, "--mode", args.profile],
        cwd=work, check=True, timeout=300,
    )
    require("key files present" in run(mb, work, "doctor"), "SDK discovery failed")
    for name in SESSIONS:
        require((install / SDK / name).read_bytes() == (WEB / name).read_bytes(),
                f"session SDK file changed during packaging: {name}")
    run(mb, work, "init", "--lib", "library")
    run(mb, work / "library", "check", "--lib")
    run(mb, work / "library", "build", "--core", "--lib", "--output", "answer.wasm")
    run(mb, work, "init", "sample")
    sample = work / "sample"
    run(mb, sample, "check")
    lock = sample / "memobits.lock"
    require(json.loads(run(mb, sample, "lock", "--diff"))["status"] == "missing"
            and not lock.exists(), "lock review modified the starter")
    run(mb, sample, "lock")
    saved = lock.read_bytes()
    run(mb, sample, "lock", "--check")
    run(mb, sample, "build", "--locked", "--profile-generate", "trial.prof")
    counters = json.loads(run(mb, sample, "build", "--locked", "--profile-report", "trial.prof"))
    require(any(row["name"] == "main" and row["calls"] == "1" for row in counters["functions"]),
            "new profile cannot be attributed to the starter")
    original = (sample / "src/main.mb").read_bytes()
    (sample / "src/main.mb").write_bytes(original + b"\n// local upgrade\n")
    change = json.loads(run(mb, sample, "lock", "--diff"))
    require(change["status"] == "changed" and change["packages"] and lock.read_bytes() == saved,
            "local input change was missed or the lock was modified")
    (sample / "src/main.mb").write_bytes(original)
    require(json.loads(run(mb, sample, "lock", "--diff"))["status"] == "unchanged",
            "restoring inputs did not restore the locked graph")
    require("1 passed" in run(mb, work / "sample", "test"), "missing starter test")
    run(mb, work / "sample", "build", "--core", "--output", "sample.wasm")
    result = run(runtime, work / "sample", "run", "sample.wasm")
    require(result.strip() == "Result: i32(42)", f"unexpected result: {result}")
    run(mb, work, "init", "--web", "notebook")
    run(mb, work / "notebook", "check")
    require("1 passed" in run(mb, work / "notebook", "test"), "missing Web unit test")
    run(mb, work / "notebook", "build", "--core", "--output", "../direct.wasm")
    run(mb, work / "notebook", "build", "--web", "--output", "../site")
    site = work / "site"
    for name in ("index.html", "worker.mjs", "boot.mjs", "policy.json"):
        require((site / name).is_file(), f"missing Web output: {name}")
    inventory = json.loads((site / ".mb-preview.json").read_bytes())
    require(inventory == {path.name: hashlib.sha256(path.read_bytes()).hexdigest()
                          for path in site.iterdir() if path.name != ".mb-preview.json"},
            "preview inventory differs from published files")
    wasm = site / "app.wasm"
    require(wasm.read_bytes() == (work / "direct.wasm").read_bytes(),
            "direct and packaged Notebook modules differ")
    metadata = json.loads((site / "app.web.json").read_bytes())
    require(metadata["sha256"] == hashlib.sha256(wasm.read_bytes()).hexdigest(),
            "Web descriptor does not match Wasm")
    return f'mb-{build["target"]}-{args.profile}.zip'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin", type=Path, required=True)
    parser.add_argument("--profile", choices=["default", "light"], required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--target")
    parser.add_argument("--revision")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mb-release-") as directory:
        work = Path(directory).resolve()
        path = work / "tools.zip"
        write_archive(path, args.bin)
        name = verify(path, work, args)
        args.output.mkdir(parents=True, exist_ok=True)
        archive = args.output / name
        digest = args.output / (name + ".sha256")
        require(not digest.exists(), f"already exists: {digest}")
        with path.open("rb") as src, archive.open("xb") as dest:
            shutil.copyfileobj(src, dest)
        with archive.open("rb") as data:
            checksum = hashlib.file_digest(data, "sha256").hexdigest()
        with digest.open("x", encoding="ascii", newline="\n") as dest:
            dest.write(f"{checksum}  {name}\n")
        print(f"Verified {archive} ({checksum})")


if __name__ == "__main__":
    main()
