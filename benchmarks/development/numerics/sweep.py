"""Larger direct scalar sweep in V8, bypassing string formatting."""
import hashlib
import json
import math
from pathlib import Path
import random
import shutil
import struct
import subprocess
import tempfile

from elementary import LIMITS, corpus
from matrix import CORE, invoke
from oracle import reference, ulps

DRIVER = """
const fs = require("fs");
const moduleBytes = fs.readFileSync("math.wasm");
const lib = new WebAssembly.Instance(new WebAssembly.Module(moduleBytes)).exports;
const data = fs.readFileSync(0);
const result = Buffer.alloc(data.length / 2);
for(let i=0;i<data.length;i+=16)
    result.writeDoubleLE(lib[process.argv[1]](data.readDoubleLE(i),data.readDoubleLE(i+8)), i/2);
process.stdout.write(result);
"""


def build(root):
    (root / "src").mkdir()
    for module in ["geometry", "trigonometry", "exponential", "summation"]:
        shutil.copy(CORE / "src" / (module + ".mb"), root / "src")
    exports = [line for line in (CORE / "project.toml").read_text().splitlines()
               if line.partition(" = ")[0] in LIMITS]
    manifest = ['[package]', 'name="elementary"', 'version="1.0.0"', '[exports]', *exports]
    (root / "project.toml").write_text("\n".join(manifest) + "\n")
    invoke(root, "build", "--lib", "--core", "--optimize", "--output", "math.wasm")


def sweep():
    rng = random.Random(123)
    def wide():
        return struct.unpack("<d", rng.randbytes(8))[0]

    with tempfile.TemporaryDirectory() as directory:
        root = Path(directory)
        build(root)
        wasm = (root / "math.wasm").read_bytes()
        report = dict(bytes=len(wasm), sha256=hashlib.sha256(wasm).hexdigest(),
                      node=subprocess.check_output(["node", "--version"], text=True).strip())
        failures = []
        for op, cases in corpus():
            for _ in range(4096):
                if op in ("sin", "cos", "tan"):
                    cases.extend([(wide(),), (rng.uniform(-3e5, 3e5),)])
                elif op == "log":
                    cases.append((abs(wide()),))
                elif op == "exp":
                    cases.append((rng.uniform(-746, 710),))
                elif op == "pow":
                    x = rng.uniform(0.01, 10)
                    cases.extend([(x, rng.uniform(-745, 709) / math.log(x)), (abs(wide()), wide())])
                else:
                    x, y = wide(), wide()
                    cases.extend([(x, y), (x, x * rng.uniform(-1, 1))])
            data = b"".join(struct.pack("<dd", args[0], args[-1]) for args in cases)
            out = subprocess.check_output(["node", "-e", DRIVER, op], input=data, cwd=root, timeout=60)
            worst = 0
            for args, (actual,) in zip(cases, struct.iter_unpack("<d", out), strict=True):
                expected = reference(op, *args)
                distance = ulps(actual, expected)
                worst = max(worst, distance)
                if distance > LIMITS[op] or (distance and (actual == 0 or expected == 0)):
                    failures.append((op, args, actual, expected, distance))
            report[op] = dict(cases=len(cases), max_ulps=worst)
        if failures:
            raise AssertionError((report, len(failures), failures[:8]))
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    sweep()
