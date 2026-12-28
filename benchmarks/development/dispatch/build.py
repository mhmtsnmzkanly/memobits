"""Build two release CLIs from one private source snapshot, changing only dense dispatch."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[3]
CONTROL = Path("crates/memobits-wasm/src/emit/control.rs")
GATE = "optimize_dispatch && dense_forward(i, targets, default.as_ref())"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--target", type=Path, required=True, help="shared scratch Cargo target directory")
    args = parser.parse_args()
    output = args.output.resolve()
    target = args.target.resolve()
    output.mkdir(parents=True, exist_ok=False)
    target.mkdir(parents=True, exist_ok=True)
    if target == ROOT / "target":
        parser.error("use a separate target to avoid replacing the regular release executable")
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    modified = subprocess.check_output(["git", "status", "--porcelain", "--", "Cargo.toml",
                                        "Cargo.lock", "crates"], cwd=ROOT, text=True)
    with tempfile.TemporaryDirectory(prefix="mb-dense-", dir=output) as tmp:
        src = Path(tmp)
        for file in ("Cargo.toml", "Cargo.lock"):
            shutil.copyfile(ROOT / file, src / file)
        shutil.copytree(ROOT / "crates", src / "crates", ignore=shutil.ignore_patterns(
            "target", "node_modules", "__pycache__"))
        control = src / CONTROL
        original = control.read_text()
        if original.count(GATE) != 1:
            raise SystemExit("review dense dispatch guard before continuing")
        hashes = {}
        for side in ("off", "on"):
            if shutil.disk_usage(target).free < 40 * 1024**3:
                raise SystemExit("need 40 GiB free")
            control.write_text(original.replace(GATE, "false && " + GATE) if side == "off" else original)
            subprocess.run(["cargo", "build", "--locked", "--release", "--target-dir", target,
                            "-p", "memobits-cli", "--bin", "mb"], cwd=src, check=True)
            binary = output / side
            shutil.copy2(target / "release/mb", binary)
            hashes[side] = hashlib.sha256(binary.read_bytes()).hexdigest()
        if hashes["on"] == hashes["off"]:
            raise SystemExit("identical compilers, check build freshness")
        (output / "build.json").write_text(json.dumps(dict(revision=revision, modified_inputs=bool(modified), sha256=hashes,
            control_sha256=hashlib.sha256(original.encode()).hexdigest(), guard=GATE)) + "\n")


if __name__ == "__main__":
    main()
