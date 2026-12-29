"""Run trusted numeric probes on independent engines, one build at a time."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile

from oracle import reference, ulps, version

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CORE = ROOT / "crates/memobits-core/portable"
MB = Path(os.environ.get("MBBIN", ROOT / "target/release/mb")).resolve()
FUEL = ["--fuel", "3000000000"]


def invoke(cwd, *args):
    result = subprocess.run([MB, *args], cwd=cwd, capture_output=True, text=True, timeout=120)
    if result.returncode or result.stderr:
        raise RuntimeError(f"{args}: {result.stdout}\n{result.stderr}")
    return result.stdout.strip()


def value(line):
    if line.startswith("Result: String(") and line.endswith(")"):
        return json.loads(line[len("Result: String("):-1])
    if line.startswith("Result: i32(") and line.endswith(")"):
        return str(int(line[len("Result: i32("):-1]))
    raise ValueError(line)


def literal(x):
    if math.isnan(x):
        return "(0.0 / 0.0)"
    if math.isinf(x):
        return "(-1.0 / 0.0)" if x < 0 else "(1.0 / 0.0)"
    return repr(float(x))


def program(expressions, functions=""):
    """Make a single string of round-trip decimal values. Avoid console grants."""
    body = "".join(f"    let v{i} := {expr};\n" for i, expr in enumerate(expressions))
    fields = "|".join("{v%d}" % i for i in range(len(expressions)))
    return functions + '\nfn main() -> string {\n' + body + '    "' + fields + '"\n}\n'


def matrix(probes, browser=True, policy="fixed", modes=("plain", "optimized"), modules=None):
    """Each probe is (unique name, source). Return outputs plus a digest ledger."""
    outputs, records, files = {}, [], []
    with tempfile.TemporaryDirectory(prefix="mb-numeric-") as directory:
        work = Path(directory)
        (work / "src").mkdir()
        for module, text in (modules or {}).items():
            if not module.isidentifier() or module == "main":
                raise ValueError(module)
            (work / "src" / (module + ".mb")).write_text(text, encoding="utf-8")
        for name, source in probes:
            if name in outputs:
                raise ValueError(name)
            portable = ""
            if "portable::" in source or "use portable" in source:
                portable = f'\n[dependencies.portable]\ntype="source"\npath={json.dumps(str(CORE))}\nimport=[]\n'
            fixed = "fixed_heap_pages=1\n" if policy == "fixed" else ""
            (work / "project.toml").write_text(
                '[package]\nname="numeric"\n[host.cli]\nentry="main::main"\n'
                f'allocator="{policy}"\n' + fixed + portable, encoding="utf-8")
            (work / "src/main.mb").write_text(source, encoding="utf-8")
            expected = value(invoke(work, "run", *FUEL))
            outputs[name] = expected
            for mode in modes:
                flags = {"plain": [], "optimized": ["--optimize"],
                         "fold": ["--fold-constants", "--dead-code"]}[mode]
                stem = f"{name}-{mode}"
                core, component = work / (stem + ".wasm"), work / (stem + ".component.wasm")
                invoke(work, "build", "--core", *flags, "--output", core)
                digest = hashlib.sha256(core.read_bytes()).hexdigest()
                invoke(work, "build", *flags, "--output", component)
                for engine, path in (("wasmi", core), ("wasmtime", core), ("wasmtime", component)):
                    actual = value(invoke(work, "run", path, "--engine", engine, *FUEL))
                    if actual != expected:
                        raise AssertionError((path.name, engine, actual, expected))
                files.append(core)
                records.append(dict(name=name, mode=mode, sha256=digest, size=core.stat().st_size))
        chromium = None
        if browser:
            data = json.loads(subprocess.check_output(
                ["node", HERE / "browser.cjs", *files], text=True, timeout=180))
            chromium = data["version"]
            for row, observed in zip(records, data["files"], strict=True):
                if observed["sha256"] != row["sha256"]:
                    raise AssertionError(row)
                for key in ("worker", "result"):
                    if observed[key] != outputs[row["name"]]:
                        raise AssertionError((row, key, observed[key]))
                row["pages"] = observed["pages"]
        return outputs, dict(chromium=chromium, memory=policy, modules=records)


def baseline(browser):
    pairs = [(0.1, 0.2), (1.0, 3.0), (-0.0, 1.0), (2.0, -3.0),
             (math.ulp(0.0), 2.0), (1e300, 1e100), (1.0, 0.0), (0.0, 0.0)]
    cases = [(op, (x, y)) for op in ("add", "sub", "mul", "div") for x, y in pairs]
    cases += [("sqrt", (x,)) for x in (2.0, 1e-300, -0.0, -1.0, math.inf, math.nan)]
    functions = "\n".join(f"fn {op}(x: f64, y: f64) -> f64 {{ x {sign} y }}"
                          for op, sign in zip(("add", "sub", "mul", "div"), "+-*/"))
    functions += "\nfn sqrt(x: f64) -> f64 { x.sqrt() }"
    code = program([f"{op}({', '.join(map(literal, args))})" for op, args in cases], functions)
    got, evidence = matrix([("basic", code)], browser)
    for (op, args), actual in zip(cases, got["basic"].split("|"), strict=True):
        expected = reference(op, *args)
        if ulps(float(actual), expected):
            raise AssertionError((op, args, actual, expected))
    return dict(mpfr=version(), samples=len(cases), max_ulps=0, **evidence)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-only", action="store_true")
    print(json.dumps(baseline(not parser.parse_args().native_only), indent=2))
