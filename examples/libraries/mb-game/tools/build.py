#!/usr/bin/env python3
"""Build a trusted Memobits game into a fresh, self-contained browser site."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[4]
LIB = ROOT / "examples" / "libraries" / "mb-game"
SDK_NAMES = ("list-session.mjs", "worker-session.mjs", "state-worker.mjs")
ASSETS = ("atlas.png", "models.json", "palette.png")


def config_check(path):
    if path.stat().st_size > 16384:
        raise ValueError("game.json exceeds the configuration limit")
    config = json.loads(path.read_text(encoding="utf-8"))
    fields = {"version", "id", "title", "description", "objective", "action",
              "seed", "renderer", "grants"}
    if not isinstance(config, dict) or not fields <= set(config) or set(config) - fields - {"controls", "ground"}:
        raise ValueError("game.json must contain the documented fields")
    if ("ground" in config and config["ground"] not in ("grass", "island")) or (
            config.get("ground") == "island" and config.get("renderer") != "gl"):
        raise ValueError("Invalid ground appearance")
    controls = config.get("controls", [])
    if (not isinstance(controls, list) or any(not isinstance(c, str) or
            c not in {"jump", "place", "interact", "zoom"} for c in controls)
            or len(set(controls)) != len(controls)):
        raise ValueError("Invalid game controls")
    if type(config["version"]) is not int or config["version"] != 1:
        raise ValueError("Unsupported game configuration version")
    if not isinstance(config["id"], str) or not re.fullmatch(r"[a-z][a-z0-9-]{0,63}", config["id"]):
        raise ValueError("Invalid game id")
    for field in ("title", "description", "objective", "action"):
        value = config[field]
        if not isinstance(value, str) or not value.strip() or len(value) > 512:
            raise ValueError("Invalid game text: " + field)
    if type(config["seed"]) is not int or not 0 <= config["seed"] <= 0xffffffff:
        raise ValueError("Invalid game seed")
    if config["renderer"] not in ("iso", "gl"):
        raise ValueError("Invalid renderer")
    grants = config["grants"]
    allowed = {"draw.iso", "draw.gl", "input", "storage", "sound"}
    if (not isinstance(grants, list) or any(not isinstance(g, str) or g not in allowed for g in grants)
            or len(set(grants)) != len(grants)
            or "draw." + config["renderer"] not in grants
            or "draw." + ("gl" if config["renderer"] == "iso" else "iso") in grants):
        raise ValueError("Invalid or incompatible game grants")
    return config


def sdk_directory(bin_dir):
    sdk = bin_dir / "share" / "memobits" / "web"
    if not sdk.is_dir() and bin_dir.resolve() in {
            (ROOT / "target" / "debug").resolve(), (ROOT / "target" / "release").resolve()}:
        sdk = ROOT / "crates" / "memobits-runner" / "web"
    for name in SDK_NAMES:
        if not (sdk / name).is_file():
            raise ValueError("Matching Web SDK is missing: " + str(sdk / name))
    return sdk


def build(bin_dir, project, destination):
    if destination.is_symlink():
        raise ValueError("Destination must not be a symlink")
    bin_dir, project, destination = (p.resolve() for p in (bin_dir, project, destination))
    compiler = bin_dir / "mb"
    if not compiler.is_file() or not os.access(compiler, os.X_OK):
        raise ValueError("Executable mb is missing: " + str(compiler))
    sdk = sdk_directory(bin_dir)
    if not (project / "project.toml").is_file():
        raise ValueError("Missing project.toml")
    config_check(project / "game.json")
    if destination.exists() or destination.is_symlink():
        raise ValueError("Destination must be fresh: " + str(destination))
    if destination == project or project in destination.parents or destination == LIB or LIB in destination.parents:
        raise ValueError("Destination must be outside the project and shared library")
    if not destination.parent.is_dir():
        raise ValueError("Destination parent must exist")
    with tempfile.TemporaryDirectory(prefix=".mb-game-", dir=destination.parent) as scratch:
        site = Path(scratch) / "site"
        site.mkdir()
        subprocess.run([str(compiler), "build", "--lib", "--core", "--session",
                        "--project", str(project / "project.toml"),
                        "--output", str(site / "state.wasm")], check=True)
        if not (site / "state.wasm").is_file() or not (site / "state.json").is_file():
            raise ValueError("Compiler did not produce the session and its locator")
        for name in ("index.html", "boot.mjs", "style.css", "render.mjs"):
            shutil.copyfile(LIB / "web" / name, site / name)
        for source in sorted((LIB / "web").glob("render-*.mjs")):
            shutil.copyfile(source, site / source.name)
        for name in SDK_NAMES:
            shutil.copyfile(sdk / name, site / name)
        shutil.copyfile(project / "game.json", site / "game.json")
        (site / "assets").mkdir()
        for name in ASSETS:
            shutil.copyfile(LIB / "art" / "assets" / name, site / "assets" / name)
        if destination.exists() or destination.is_symlink():
            raise ValueError("Destination appeared during build: " + str(destination))
        site.rename(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", required=True, type=Path, help="directory containing mb and its matching SDK")
    parser.add_argument("project", type=Path, help="game project directory")
    parser.add_argument("destination", type=Path, help="fresh site directory")
    args = parser.parse_args()
    try:
        build(args.bin, args.project, args.destination)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        print("Game build failed: " + str(error), file=sys.stderr)
        return 1
    print("Built " + str(args.destination.resolve()))
    return 0


if __name__ == "__main__":
    sys.exit(main())
