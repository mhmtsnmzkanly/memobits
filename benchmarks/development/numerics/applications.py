"""Paired Linux application checks. Both artifact sets use the candidate runtime."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "docs/compiler/tools"))
from embedded_hosts import memory_limits

MB = Path(os.environ.get("MBBIN", ROOT / "target/release/mb")).resolve()
APPS = ("pid-robot", "xor-mlp", "stream-report")
SIDES = ("before", "after")
PAIRS = 10
WARMUP = 3


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(*args, expected=None):
    result = subprocess.run(args, capture_output=True, timeout=120)
    if result.returncode or result.stderr:
        raise RuntimeError((args, result.stderr, result.stdout[:500]))
    if expected is not None and result.stdout != expected:
        raise ValueError(("output differs", args, result.stdout[:500]))
    return result.stdout


def paired(work, commands, expected=None):
    samples = {side: {"wall_ms": [], "max_rss_kib": []} for side in SIDES}
    rss = work / "rss"
    for i in range(-WARMUP, PAIRS):
        for side in (reversed(SIDES) if i % 2 else SIDES):
            start = time.perf_counter_ns()
            run("/usr/bin/time", "-o", rss, "-f", "%M", *commands[side], expected=expected)
            elapsed = (time.perf_counter_ns() - start) / 1e6
            if i >= 0:
                samples[side]["wall_ms"].append(round(elapsed, 3))
                samples[side]["max_rss_kib"].append(int(rss.read_text()))
    for data in samples.values():
        data["median_ms"] = statistics.median(data["wall_ms"])
        data["median_rss_kib"] = statistics.median(data["max_rss_kib"])
    return samples


def attribute(work, previous, app, expected):
    """Hold the current CLI and portable sources fixed while changing the client."""
    commands = {}
    result = {}
    for label, root in (("original", previous), ("current", ROOT), ("all", ROOT)):
        source = root / "examples/apps" / app
        folder = work / label / app
        shutil.copytree(source / "src", folder / "src")
        text = (source / "project.toml").read_text()
        text = text.replace('"../../../crates/memobits-core/portable"',
                            json.dumps(str(ROOT / "crates/memobits-core/portable")))
        if label == "all":
            text = "".join("import = []\n" if line.startswith("import = ") else line
                           for line in text.splitlines(keepends=True))
        manifest = folder / "project.toml"
        manifest.write_text(text)
        core = folder / (app + ".wasm")
        commands[label] = [MB, "build", "--core", "--project", manifest, "--output", core]
        run(*commands[label])
        result[label] = {"bytes": core.stat().st_size, "sha256": digest(core.read_bytes())}
        if label != "original" and result[label]["sha256"] != expected:
            raise ValueError((app, label, "selection changed the module"))
    if app != "stream-report":
        result["selection"] = paired(work, {"before": commands["all"], "after": commands["current"]})
    return result


def compare(work, tools):
    report = {"machine": platform.machine(), "system": platform.system(),
              "warmup": WARMUP, "pairs": PAIRS, "apps": {}, "compilers": {}}
    report["cpu"] = next((line.split(":", 1)[1].strip()
                          for line in Path("/proc/cpuinfo").read_text().splitlines()
                          if line.startswith("model name")), platform.processor())
    report["rustc"] = run("rustc", "--version").decode().strip()
    for side, (binary, _) in tools.items():
        (work / side).mkdir()
        report["compilers"][side] = {"sha256": digest(binary.read_bytes()),
                                    "version": json.loads(run(binary, "--version", "--json"))}
    for app in APPS:
        grants = ["--allow", "console"] if app == "pid-robot" else []
        row = {"core": {}, "component": {}, "native": {}}
        report["apps"][app] = row
        expected = None
        artifacts = {}
        builds = {}
        for side, (binary, root) in tools.items():
            project = ["--project", root / "examples/apps" / app / "project.toml"]
            expected = run(binary, "run", *project, *grants, expected=expected)
            core = work / side / (app + ".wasm")
            component = work / side / (app + ".component.wasm")
            builds[side] = [binary, "build", *project, "--core", "--output", core]
            run(*builds[side])
            run(binary, "build", *project, "--output", component)
            run(MB, "run", component, *grants, expected=expected)
            module = core.read_bytes()
            row["core"][side] = {"bytes": len(module), "sha256": digest(module),
                                 "limits_pages": memory_limits(module)}
            row["component"][side] = {"bytes": component.stat().st_size,
                                      "sha256": digest(component.read_bytes())}
            artifacts[side] = core
        row["stdout"] = expected.decode("utf-8")
        row["build"] = paired(work, builds)
        for side, path in artifacts.items():
            if digest(path.read_bytes()) != row["core"][side]["sha256"]:
                raise ValueError((app, side, "non-reproducible build"))
        for engine in ("wasmi", "wasmtime"):
            commands = {side: [MB, "run", path, "--engine", engine, *grants]
                        for side, path in artifacts.items()}
            row["native"][engine] = paired(work, commands, expected)
    browser = json.loads(run("node", HERE / "app_browser.cjs", *(work / s for s in SIDES)))
    if browser["warmup"] != WARMUP or browser["pairs"] != PAIRS:
        raise ValueError("inconsistent repetition count")
    report["chromium"] = browser["version"]
    for app, row in report["apps"].items():
        browser_row = browser["apps"][app]
        if browser_row.pop("stdout") != row["stdout"]:
            raise ValueError((app, "Chromium output"))
        for realm in ("page", "worker"):
            for side in SIDES:
                sample = browser_row[realm][side]
                if sample["sha256"] != row["core"][side]["sha256"]:
                    raise ValueError((app, realm, side, "digest"))
                sample["samples"] = [round(n, 6) for n in sample["samples"]]
                sample["median"] = statistics.median(sample["samples"])
        row["browser"] = browser_row
        row["attribution"] = attribute(work, tools["before"][1], app, row["core"]["after"]["sha256"])
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before-root", type=Path, required=True)
    parser.add_argument("--before-bin", type=Path, required=True)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mb-numeric-apps-") as directory:
        pair = {"before": (args.before_bin.resolve(), args.before_root.resolve()), "after": (MB, ROOT)}
        print(json.dumps(compare(Path(directory), pair), indent=2))
