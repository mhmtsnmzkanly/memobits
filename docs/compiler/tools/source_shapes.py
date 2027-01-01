"""Reproduce source layout costs using Linux GNU time and a separate strace run."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

from source_load import measure


def layouts():
    yield "single", {"main": "fn main() -> i32 { 42 }"}
    yield "diamond", {
        "leaf": "pub fn value() -> i32 { 21 }",
        "left": "use leaf; pub fn value() -> i32 { leaf::value() }",
        "right": "use leaf; pub fn value() -> i32 { leaf::value() }",
        "main": "use left; use right; fn main() -> i32 { left::value() + right::value() }"}
    functions = {f"unit{i}": f"pub fn part{i}() -> i32 {{ {int(i < 42)} }}" for i in range(99)}
    for separate in (True, False):
        prefix = [f"use {unit};" for unit in functions] if separate else list(functions.values())
        terms = [(unit + "::" if separate else "") + f"part{i}()" for i, unit in enumerate(functions)]
        body = "\n".join(f"    sum += {term};" for term in terms)
        main = "\n".join(prefix) + "\nfn main() -> i32 { var sum := 0;\n" + body + "\n    sum\n}"
        yield ("hundred" if separate else "combined"), {
            **(functions if separate else {}), "main": main}


def trace(mb, project, root):
    log = root / "trace.txt"
    artifact = root / "trace.wasm"
    subprocess.run(["strace", "-f", "-qq", "-yy", "-s", "0", "-e", "trace=openat,read",
                    "-o", log, mb, "build", "--core", "--project", project / "project.toml",
                    "--output", artifact], check=True, stdout=subprocess.DEVNULL, timeout=60)
    counts = {"opens": 0, "read_bytes": 0}
    source = re.escape(str(project / "src")) + r"/\w+\.mb>"
    for line in log.read_text().splitlines():
        if re.search(r"openat\(.* = \d+<" + source, line):
            counts["opens"] += 1
        hit = re.search(r"read\(\d+<" + source + r".* = (\d+)$", line)
        if hit:
            counts["read_bytes"] += int(hit[1])
    if not all(counts.values()):
        raise RuntimeError("No source IO captured. Check strace -yy support.")
    for engine in ("wasmi", "wasmtime"):
        result = subprocess.check_output([mb, "run", artifact, "--engine", engine], text=True)
        if result.strip() != "Result: i32(42)":
            raise ValueError(result)
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    tools = {k: v.resolve(strict=True) for k, v in vars(parser.parse_args()).items()}
    result = {"compiler_sha256": {k: hashlib.sha256(v.read_bytes()).hexdigest()
                                  for k, v in tools.items()}}
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name, sources in layouts():
            project = root / "examples/apps" / name
            (project / "src").mkdir(parents=True)
            (project / "project.toml").write_text(
                '[package]\nname="layout"\n[host.cli]\nentry="main::main"\n')
            for unit, text in sources.items():
                (project / "src" / (unit + ".mb")).write_text(text)
            row = measure(name, tools, root, root)
            row["source_bytes"] = sum(len(text.encode()) for text in sources.values())
            row["uncached_io"] = {side: trace(tool, project, root) for side, tool in tools.items()}
            result[name] = row
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
