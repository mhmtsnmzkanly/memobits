"""Compare application math wrappers in V8 on identical binary64 grids."""
import argparse
from decimal import Decimal, localcontext
import json
import math
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile
import tomllib

from applications import MB, ROOT, digest
from elementary import LIMITS
from oracle import reference, ulps, version
from sweep import DRIVER


def build(work, binary, root, app, module, exports):
    project = root / "examples/apps" / app
    shutil.copytree(project / "src", work / "src",
                    ignore=shutil.ignore_patterns("main.mb"))
    manifest = ["[package]", f'name="{app}"', 'version="0.1.0"', "[exports]"]
    manifest.extend(f'{name}="{module}::{name}"' for name in exports)
    config = tomllib.loads((project / "project.toml").read_text())
    dependency = config.get("dependencies", {}).get("portable")
    if dependency is not None:
        portable = (project / dependency["path"]).resolve()
        manifest.extend(["[dependencies.portable]", 'type="source"',
                         "path=" + json.dumps(str(portable)),
                         "import=" + json.dumps(dependency["import"])])
    (work / "project.toml").write_text("\n".join(manifest) + "\n")
    subprocess.run([binary, "build", "--lib", "--core", "--optimize", "--output", "math.wasm"],
                   cwd=work, check=True, stdout=subprocess.PIPE, timeout=120)
    return digest((work / "math.wasm").read_bytes())


def expected(name, x):
    if name == "sigmoid":
        with localcontext() as ctx:
            ctx.prec = 100
            return float(1 / (1 + (-Decimal.from_float(x)).exp()))
    return reference(name.removesuffix("_f64"), x)


def errors(work, name, inputs, targets):
    data = b"".join(struct.pack("<dd", x, 0.0) for x in inputs)
    output = subprocess.check_output(["node", "-e", DRIVER, name], cwd=work,
                                     input=data, timeout=60)
    absolute = []
    distances = []
    zero_mismatches = 0
    for x, target, (actual,) in zip(inputs, targets, struct.iter_unpack("<d", output), strict=True):
        # exp(745) overflows. A finite baseline clamp is an unbounded error.
        error = 0.0 if actual == target else abs(actual - target)
        absolute.append((error if math.isfinite(error) else math.inf, x))
        distances.append((ulps(actual, target), x))
        if distances[-1][0] and (actual == 0.0 or target == 0.0):
            zero_mismatches += 1
    worst, at = max(absolute)
    distance, where = max(distances)
    return dict(max_abs=worst if math.isfinite(worst) else "infinity", max_abs_at=at,
                max_ulps=distance if math.isfinite(distance) else "infinity", max_ulps_at=where,
                max_finite_abs=max(a for a, _ in absolute if math.isfinite(a)),
                max_finite_ulps=max(d for d, _ in distances if math.isfinite(d)),
                zero_mismatches=zero_mismatches,
                nonfinite_mismatches=sum(math.isinf(d) for d, _ in distances))


def compare(directory, tools):
    report = dict(mpfr=version(), node=subprocess.check_output(
        ["node", "--version"], text=True).strip(), apps={})
    failures = []
    for app, module, names, radius in [
        ("pid-robot", "math", ("sin_f64", "cos_f64"), math.pi),
        ("xor-mlp", "mlp", ("exp_f64", "sigmoid"), 20.0),
    ]:
        inputs = [radius * (i / 1024) for i in range(-1024, 1025)]
        inputs.append(-0.0)
        if app == "xor-mlp":
            inputs.extend([-745.0, -709.5, 709.5, 745.0])
        targets = {name: [expected(name, x) for x in inputs] for name in names}
        row = dict(cases_per_function=len(inputs))
        report["apps"][app] = row
        for side, (binary, root) in tools.items():
            work = directory / side / app
            sha = build(work, binary, root, app, module, names)
            row[side] = {"sha256": sha}
            for name in names:
                metrics = errors(work, name, inputs, targets[name])
                row[side][name] = metrics
                limit = 4 if name == "sigmoid" else LIMITS[name.removesuffix("_f64")]
                if side == "after" and (metrics["nonfinite_mismatches"] or
                                        metrics["zero_mismatches"] or metrics["max_ulps"] > limit):
                    failures.append(f"{name} failed zero, class or {limit} ULP check")
    print(json.dumps(report, indent=2, allow_nan=False))
    if failures:
        raise SystemExit(", ".join(failures))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before-root", type=Path, required=True)
    parser.add_argument("--before-bin", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mb-app-accuracy-") as tmp:
        compare(Path(tmp), {"before": (args.before_bin.resolve(), args.before_root.resolve()),
                            "after": (MB, ROOT)})
