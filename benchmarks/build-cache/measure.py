"""Compare the current CLI, an earlier CLI and disabled caching from the repository root."""

import argparse
from pathlib import Path
import shutil
from statistics import median
import subprocess
import tempfile
from time import perf_counter


def workload(root, name):
    if name == "calc256":
        (root / "src").mkdir(parents=True)
        (root / "project.toml").write_text(
            '[package]\nname="calc"\n[host.cli]\nentry="main::main"\n'
        )
        text = "".join(
            f"fn f{i}(n:i32)->i32 {{ ((n+2)*3-4)/2 }}\n" for i in range(256)
        )
        return text + "fn main()->i32 { f0(40) }", "f0(40)", "f0(41)", ["--core"]
    project = Path("benchmarks") / name
    shutil.copytree(project / "src", root / "src")
    shutil.copyfile(project / "project.toml", root / "project.toml")
    text = (root / "src/main.mb").read_text()
    if name == "task-flow":
        return text, "Ok(42)", "Ok(43)", ["--core"]
    return text, "== 1 { delay", "== 2 { delay", ["--lib", "--core", "--session"]


def measure(root, name, current, previous):
    text, old, new, flags = workload(root, name)
    if text.count(old) != 1:
        raise ValueError(f"{name} needs a unique edit point")
    for scenario in ("first", "warm", "edit"):
        times = [[], [], []]
        for i in range(8):
            edited = scenario == "edit" and i % 2
            (root / "src/main.mb").write_text(text.replace(old, new) if edited else text)
            outputs = []
            for j in range(3):
                mode = (i + j) % 3
                cache = root / f"cache-{mode}"
                if scenario == "first" and cache.exists():
                    shutil.rmtree(cache)
                binary = previous if mode == 1 else current
                args = [binary, "build", "--output", "out.wasm", *flags]
                if mode:
                    args.extend(["--cache-dir", cache])
                start = perf_counter()
                run = subprocess.run(args, cwd=root, capture_output=True, text=True)
                elapsed = (perf_counter() - start) * 1000
                if run.returncode:
                    raise RuntimeError(run.stderr)
                if i:
                    times[mode].append(elapsed)
                outputs.append((root / "out.wasm").read_bytes())
                if mode == 2:
                    report = run.stderr.strip().replace("\n", ", ")
            if len(set(outputs)) != 1:
                raise RuntimeError(f"Different artifacts for {name} {scenario}")
        print(name, scenario, *(round(median(t), 2) for t in times), report, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("previous", type=Path)
    parser.add_argument("--current", type=Path, default=Path("target/debug/mb"))
    options = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="mb-build-cache-") as temp:
        print("project scenario uncached_ms previous_ms current_ms reuse")
        for project in ("calc256", "async-session", "task-flow"):
            measure(Path(temp) / project, project, options.current.resolve(), options.previous.resolve())
