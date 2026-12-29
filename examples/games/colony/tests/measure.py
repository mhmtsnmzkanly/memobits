"""Measure complete CLI replay runs, including compilation and Wasmi execution."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
import time

parser = argparse.ArgumentParser()
parser.add_argument("--mb", required=True, type=Path)
parser.add_argument("--samples", type=int, default=3)
args = parser.parse_args()
root = Path(__file__).resolve().parents[4]
source = (root / "examples/games/colony/src/main.mb").read_text()
manifest = (root / "examples/games/colony/project.toml").read_text()
manifest = manifest.replace("../../libraries/mb-game", str(root / "examples/libraries/mb-game"))
with tempfile.TemporaryDirectory(prefix="colony-measure-") as tmp:
    project = Path(tmp)
    (project / "src").mkdir()
    (project / "project.toml").write_text(manifest)
    prefix, main = source.rsplit("fn main()", 1)
    for name, seed in [("small", 1073741867), ("medium", 2147483691), ("large", 43)]:
        (project / "src/main.mb").write_text(prefix + "fn main()" + main.replace("start(43)", f"start({seed})"))
        samples = []
        for _ in range(args.samples):
            start = time.perf_counter()
            result = subprocess.run(
                [str(args.mb.resolve()), "run", "--project", str(project / "project.toml")],
                capture_output=True, text=True, check=True,
            )
            samples.append(round((time.perf_counter() - start) * 1000, 2))
            if "i32(42)" not in result.stdout:
                raise RuntimeError(f"{name}: replay failed: {result.stdout} {result.stderr}")
        print(json.dumps({"scale": name, "seed": seed, "milliseconds": samples}))
