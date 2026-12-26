"""Build each trusted Core guest once and compare both native and browser hosts."""

from hashlib import sha256
import json
import os
import argparse
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
BIN = Path(os.environ.get("MB_BIN_DIR", ROOT / "target/debug")).resolve()
WEB = ROOT / "crates/memobits-runner/web"
MB = BIN / "mb"


def run(*args, cwd):
    return subprocess.run(args, cwd=cwd, capture_output=True, text=True,
                          timeout=120, check=True).stdout.strip()


def integer(data):
    value = 0
    for shift in range(0, 35, 7):
        byte = next(data)
        value |= (byte & 127) << shift
        if byte < 128:
            return value
    raise ValueError("oversized Wasm integer")


def memory_limits(module):
    # These fixtures have a single defined wasm32 memory and no memory import.
    sections = iter(module[8:])
    for kind in sections:
        length = integer(sections)
        if kind == 5:
            assert integer(sections) == 1
            flags = integer(sections)
            assert flags in (0, 1)
            return [integer(sections), integer(sections) if flags else None]
        for _ in range(length):
            next(sections)
    raise ValueError("missing memory")


def verify(name, expected, folder):
    project = folder / "examples/apps" / name
    shutil.copytree(ROOT / "examples/apps" / name, project,
                    ignore=shutil.ignore_patterns("target"))
    source = ["--project", project / "project.toml"]
    result = f"Result: i32({expected})"
    assert run(MB, "run", *source, cwd=folder) == result
    # Recompilation must observe changes to resource files alone.
    assets = list((project / "assets").glob("*"))
    if assets:
        asset = assets[0]
        original = asset.read_bytes()
        if asset.suffix == ".png":
            changed = original[:-1] + bytes([original[-1] ^ 1])
        else:
            changed = original.replace(b"12", b"13", 1)
        assert changed != original
        probe = folder / f"{name}.resource-probe.wasm"
        try:
            run(MB, "build", "--core", *source, "--output", probe, cwd=folder)
            original_digest = sha256(probe.read_bytes()).digest()
            asset.write_bytes(changed)
            run(MB, "build", "--core", *source, "--output", probe, cwd=folder)
            assert sha256(probe.read_bytes()).digest() != original_digest
            changed_result = expected + (sum(changed) - sum(original) if asset.suffix == ".png" else 1)
            assert run(MB, "run", *source, cwd=folder) == f"Result: i32({changed_result})"
            for engine in ("wasmi", "wasmtime"):
                assert run(MB, "run", probe, "--engine", engine, cwd=folder) == f"Result: i32({changed_result})"
        finally:
            asset.write_bytes(original)
            probe.unlink(missing_ok=True)
            probe.with_suffix(".json").unlink(missing_ok=True)
    wasm = folder / f"{name}.wasm"
    component = folder / f"{name}.component.wasm"
    run(MB, "build", "--core", *source, "--output", wasm, cwd=folder)
    run(MB, "build", *source, "--output", component, cwd=folder)
    module = wasm.read_bytes()
    assert str(project).encode() not in module
    digest = sha256(module).hexdigest()
    inputs = {}
    for asset in (project / "assets").glob("*"):
        content = asset.read_bytes()
        assert module.count(content) == 1
        inputs[asset.name] = sha256(content).hexdigest()
        if asset.suffix == ".png":
            assert sum(content) == expected
        else:
            assert sum(json.loads(content).values()) == expected
    shutil.rmtree(project)
    if name == "embedded-config":
        shutil.rmtree(folder / "crates/memobits-core/portable")
    descriptor = folder / f"{name}.web.json"
    descriptor.write_text(run(BIN / "examples/web_descriptor", wasm, cwd=folder))
    assert json.loads(descriptor.read_text()) == dict(sha256=digest, required=[], optional=[])
    for engine in ("wasmi", "wasmtime"):
        assert run(MB, "run", wasm, "--engine", engine, cwd=folder) == result
    assert run(MB, "run", component, cwd=folder) == result
    browser = json.loads(run("node", WEB / "verify-browser.cjs", wasm,
                             str(expected), descriptor, cwd=folder))
    assert browser["sha256"] == sha256(wasm.read_bytes()).hexdigest() == digest
    browser.update(artifact=wasm.name, inputs=inputs, size=len(module),
                   pages=memory_limits(module))
    return browser


def verify_png(folder):
    project = folder / "docs/compiler/tools/png"
    shutil.copytree(ROOT / "docs/compiler/tools/png", project,
                    ignore=shutil.ignore_patterns("target", "assets"))
    asset = project / "assets/pixel.png"
    asset.parent.mkdir()
    original = (ROOT / "examples/apps/embedded-image/assets/pixel.png").read_bytes()
    asset.write_bytes(original)
    source = ["--project", project / "project.toml"]
    denied = subprocess.run([MB, "run", *source, "--exit-code"], cwd=folder,
                            capture_output=True, timeout=120)
    assert denied.returncode and b"missing required capability 'console'" in denied.stderr
    def output(*args):
        result = subprocess.run([MB, "run", *args, "--allow", "console", "--exit-code"],
                                cwd=folder, capture_output=True, timeout=120, check=True)
        assert not result.stderr, result.stderr
        return result.stdout
    assert output(*source) == original
    changed = original[:-1] + bytes([original[-1] ^ 1])
    probe = folder / "png-resource-probe.wasm"
    try:
        run(MB, "build", "--core", *source, "--output", probe, cwd=folder)
        original_digest = sha256(probe.read_bytes()).digest()
        asset.write_bytes(changed)
        run(MB, "build", "--core", *source, "--output", probe, cwd=folder)
        assert sha256(probe.read_bytes()).digest() != original_digest
        assert output(*source) == changed
        for engine in ("wasmi", "wasmtime"):
            assert output(probe, "--engine", engine) == changed
    finally:
        asset.write_bytes(original)
        probe.unlink(missing_ok=True)
        probe.with_suffix(".json").unlink(missing_ok=True)
    wasm = folder / "png-output.wasm"
    run(MB, "build", "--core", *source, "--output", wasm, cwd=folder)
    digest = sha256(original).hexdigest()
    descriptor = folder / "png-output.web.json"
    descriptor.write_text(run(BIN / "examples/web_descriptor", wasm, cwd=folder))
    assert json.loads(descriptor.read_text())["required"] == ["console"]
    shutil.rmtree(project)
    for engine in ("wasmi", "wasmtime"):
        assert output(wasm, "--engine", engine) == original
    browser = json.loads(run("node", WEB / "verify-png.cjs", wasm, descriptor, digest, cwd=folder))
    browser.update(artifact=wasm.name, sha256=sha256(wasm.read_bytes()).hexdigest(),
                   inputs={"pixel.png": digest}, size=wasm.stat().st_size,
                   pages=memory_limits(wasm.read_bytes()))
    return browser


def verify_denial(folder):
    # Required environment access cannot be granted by a web host.
    (folder / "src").mkdir()
    (folder / "project.toml").write_text(
        "[package]\nname='cwd'\n[host.cli]\nentry='main::main'\npermissions.required=['env']\n")
    (folder / "src/main.mb").write_text(
        'use host::cli::env; fn main() -> i32 { '
        'if (env::get("WORKDIR") ?? "").len() > 0 { 42 } else { 0 } }')
    wasm = folder / "cwd.wasm"
    run(MB, "build", "--core", "--output", wasm, cwd=folder)
    descriptor = folder / "cwd.web.json"
    descriptor.write_text(run(BIN / "examples/web_descriptor", wasm, cwd=folder))
    for engine in ("wasmi", "wasmtime"):
        args = [MB, "run", wasm, "--engine", engine]
        assert run(*args, "--allow-cwd", "WORKDIR", cwd=folder) == "Result: i32(42)"
        denied = subprocess.run([*args, "--allow", "all"], cwd=folder,
                                capture_output=True, text=True, timeout=120)
        assert denied.returncode and "missing required capability 'env'" in denied.stderr
    result = json.loads(run("node", WEB / "verify-browser.cjs", wasm,
                            "deny:env", descriptor, cwd=folder))
    result.update(artifact=wasm.name, size=wasm.stat().st_size,
                  pages=memory_limits(wasm.read_bytes()))
    return result


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save", type=Path, help="new directory for artifacts and results")
    options = parser.parse_args()
    if options.save:
        options.save.mkdir()
    records = []
    with tempfile.TemporaryDirectory() as temp:
        portable = Path(temp) / "crates/memobits-core/portable"
        shutil.copytree(ROOT / "crates/memobits-core/portable", portable,
                        ignore=shutil.ignore_patterns("target"))
        for case, value in [("batch-summary", 42), ("embedded-config", 42),
                            ("embedded-image", 4282)]:
            records.append(verify(case, value, Path(temp)))
        records.append(verify_png(Path(temp)))
        records.append(verify_denial(Path(temp)))
        for record in records:
            print(json.dumps(record))
        if options.save:
            for file in Path(temp).iterdir():
                if file.suffix in {".wasm", ".json", ".wit"}:
                    shutil.copyfile(file, options.save / file.name)
            (options.save / "results.json").write_text(json.dumps(records, indent=2) + "\n")
