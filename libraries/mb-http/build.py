#!/usr/bin/env python3
"""Build a dedicated native HTTP event guest from a source project."""
import argparse
import os
from pathlib import Path
import json
import tomllib
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PLATFORM = ROOT / "crates/memobits-runner"


def build(project, output=None, mode="build"):
    project = project.resolve()
    output = output.resolve() if output else None
    if mode == "build" and (output is None or output.suffix != ".wasm" or output.exists() or output.with_suffix(".json").exists()):
        raise ValueError("Use a fresh .wasm output path")
    manifest = tomllib.loads((project / "project.toml").read_text())
    for dependency in manifest.get("dependencies", {}).values():
        if isinstance(dependency, dict) and "path" in dependency:
            dependency["path"] = str((project / dependency["path"]).resolve())

    # Inline tables preserve TOML structure without rewriting arbitrary text.
    def toml_value(value):
        if isinstance(value, str):
            return json.dumps(value, ensure_ascii=False)
        if isinstance(value, bool):
            return "true" if value else "false"
        if isinstance(value, (int, float)):
            return str(value)
        if isinstance(value, list):
            return "[" + ", ".join(map(toml_value, value)) + "]"
        if isinstance(value, dict):
            return "{ " + ", ".join(json.dumps(k) + " = " + toml_value(v)
                                     for k, v in value.items()) + " }"
        raise ValueError("Unsupported manifest value")
    manifest = "\n".join(json.dumps(k) + " = " + toml_value(v) for k, v in manifest.items())
    mb = os.environ.get("MEMOBITS_MB", str(ROOT / "target/release/mb"))
    compiler = Path(shutil.which(mb) or mb).resolve()
    candidates = [Path(os.environ["MEMOBITS_SDK"])] if "MEMOBITS_SDK" in os.environ else [
        compiler.parent / "share/memobits/web/platform"
    ]
    if "MEMOBITS_SDK" not in os.environ and compiler in [
        ROOT / "target/debug/mb", ROOT / "target/release/mb"
    ]:
        candidates.append(PLATFORM / "web/platform")
    sdk = next((p.resolve() for p in candidates if (p / "imports.toml").is_file()), None)
    if sdk is None:
        raise ValueError("Platform SDK not found; set MEMOBITS_SDK")
    with tempfile.TemporaryDirectory(prefix="mb-http-") as tmp:
        stage = Path(tmp)
        src = stage / "src"
        src.mkdir()
        for directory in (sdk, HERE / "adapter", project / "src"):
            for file in directory.glob("*.mb"):
                target = src / file.name
                if file.is_symlink() or not file.is_file() or target.exists():
                    raise ValueError("Duplicate or unsupported module " + file.name)
                shutil.copyfile(file, target)
        assets = project / "assets"
        if assets.exists():
            if assets.is_symlink() or any(p.is_symlink() for p in assets.rglob("*")):
                raise ValueError("Symlinks are not supported in assets")
            shutil.copytree(assets, stage / "assets")
        (stage / "project.toml").write_text(
            manifest + "\n" + (sdk / "imports.toml").read_text()
        )
        command = [mb, mode, "--project", str(stage / "project.toml")]
        if mode == "build":
            command += ["--core", "--output", str(output)]
        subprocess.run(command, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("project", type=Path)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--test", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("output", type=Path, nargs="?")
    args = parser.parse_args()
    if (args.test or args.check) and args.output:
        parser.error("Output is only valid for a build")
    build(args.project, args.output, "test" if args.test else "check" if args.check else "build")
