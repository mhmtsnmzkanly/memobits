"""Measure the off path and explanation cost including CLI startup and writes."""
from pathlib import Path
import sys
import tempfile

from probes import ROOT, record, require, timed

old, new, output = (Path(s).resolve() for s in sys.argv[1:])
output.mkdir(exist_ok=False)
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    artifact = work / "probe.wasm"
    for name in ["apps/event-replay", "apps/stock-ledger", "apps/nbody", "guide"]:
        manifest = ROOT / "examples" / name / "project.toml"
        samples = {"reference": [], "off": [], "explain": []}
        first, text = None, None
        for i in range(34):
            order = list(samples)
            order = order[i % 3:] + order[:i % 3]
            for side in order[::1 if i % 2 else -1]:
                command = [old if side == "reference" else new, "build", "--core", "--optimize",
                           "--project", manifest, "--output", artifact]
                if side == "explain":
                    command.append("--explain-optimizations")
                result, elapsed = timed(work, *command)
                if side == "explain":
                    if text is None:
                        text = result.stderr
                    require("input_units=" in text and result.stderr == text, "unstable trace")
                else:
                    require(not result.stderr, result.stderr)
                wasm = artifact.read_bytes()
                if first is None:
                    first = wasm
                require(first == wasm, "changed code for " + name)
                if i >= 3:
                    samples[side].append(elapsed)
        record(output, manifest.parent.name, samples, bytes=len(first))
