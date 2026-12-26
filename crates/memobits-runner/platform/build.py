#!/usr/bin/env python3
"""Stage a native event guest without putting its private policy in a web bundle."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WEB = HERE.parent / "web" / "platform"
ROOT = HERE.parents[2]


def build(project, output):
    src = project / "src"
    if src.is_symlink() or not (src / "main.mb").is_file():
        raise ValueError("expected a source directory with main.mb")
    if output.exists() or output.is_symlink() or output.suffix != ".wasm" or output.with_suffix(".json").exists() or output.with_suffix(".json").is_symlink():
        raise ValueError("use a fresh .wasm path and locator")
    with tempfile.TemporaryDirectory(prefix="mb-platform-") as stage:
        stage = Path(stage)
        target = stage / "src"
        target.mkdir()
        for directory in [WEB, HERE / "sdk", src]:
            for file in directory.glob("*.mb"):
                if file.is_symlink() or not file.is_file() or (target / file.name).exists():
                    raise ValueError("duplicate or unsupported module " + file.name)
                shutil.copyfile(file, target / file.name)
        manifest = stage / "project.toml"
        manifest.write_text('[package]\nname = "platform-guest"\n\n' + (WEB / "imports.toml").read_text())
        mb = os.environ.get("MEMOBITS_MB", str(ROOT / "target/debug/mb"))
        subprocess.run([mb, "build", "--core", "--project", str(manifest), "--output", str(output)], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("project", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    build(args.project, args.output)
