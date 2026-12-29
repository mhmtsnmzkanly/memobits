#!/usr/bin/env python3
"""Run pure model tests without registering native host callbacks."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def main():
    with tempfile.TemporaryDirectory(prefix="mb-stock-model-") as directory:
        project = Path(directory)
        source = project / "src"
        source.mkdir()
        shutil.copyfile(HERE / "src/model.mb", source / "model.mb")
        (source / "main.mb").write_text("fn main() -> i32 { 0 }\n")
        (project / "project.toml").write_text(f"""
[package]
name = "stock-model-tests"
version = "0.1.0"
[host.cli]
entry = "main::main"
[dependencies.http]
type = "source"
path = "{ROOT}/examples/libraries/mb-http"
import = []
memory = "internal"
[dependencies.portable]
type = "source"
path = "{ROOT}/crates/memobits-core/portable"
import = ["json::quoted_string"]
memory = "internal"
""")
        subprocess.run([os.environ.get("MEMOBITS_MB", str(ROOT / "target/debug/mb")),
                        "test", "--project", str(project / "project.toml")], check=True)


if __name__ == "__main__":
    main()
