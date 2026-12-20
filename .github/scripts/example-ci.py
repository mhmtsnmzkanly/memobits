"""Validate selected example projects using the already-built default CLI."""
import json
import os
from pathlib import Path
import subprocess
import tempfile

MB = Path("target/debug/mb.exe" if os.name == "nt" else "target/debug/mb").resolve()


def run(*args):
    result = subprocess.run(
        [str(MB), *map(str, args)],
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=False,
        timeout=180,
    )
    if result.returncode or result.stderr:
        raise RuntimeError(
            f"{args}: exit {result.returncode}\n"
            f"{result.stdout.decode(errors='replace')}\n"
            f"{result.stderr.decode(errors='replace')}"
        )
    return result.stdout.decode("utf-8").replace("\r\n", "\n")


def text_block(readme, headings):
    lines = readme.splitlines()
    start = next((i for i, line in enumerate(lines) if line.rstrip() in headings), None)
    if start is None:
        raise ValueError(f"missing heading: {headings}")
    start = next((i for i in range(start + 1, len(lines)) if lines[i].rstrip() == chr(96) * 3 + "text"), None)
    if start is None:
        raise ValueError("missing text block")
    end = next((i for i in range(start + 1, len(lines)) if lines[i].rstrip() == chr(96) * 3), None)
    if end is None:
        raise ValueError("unclosed text block")
    return "\n".join(lines[start + 1:end]) + "\n"


def validate(root, artifact):
    project = root / "project.toml"
    readme = (root / "README.md").read_text(encoding="utf-8")
    expected = text_block(readme, {"## Expected output"})
    summary = text_block(readme, {"## Tests", "## Running the guide's tests"}).strip()
    count = int(summary.removeprefix("test result: ok. ").split(" ")[0])
    if count < 1:
        raise ValueError(f"{root}: invalid documented test count {count}")
    run("fmt", "--check", "--project", project)
    run("check", "--project", project)
    tests = run("test", "--project", project, "--allow", "console")
    if summary not in tests.splitlines():
        raise ValueError(f"{root}: expected test summary {summary!r}, got {tests!r}")
    run("build", "--core", "--project", project, "--output", artifact)
    for label, args in (
        ("source", ("run", "--project", project)),
        ("Wasmi", ("run", artifact)),
        ("Wasmtime", ("run", "--engine", "wasmtime", artifact)),
    ):
        actual = run(*args, "--allow", "console")
        if actual != expected:
            raise ValueError(f"{root} {label}: expected {expected!r}, got {actual!r}")
    print(f"{root}: {summary}; source, Wasmi and Wasmtime match")


def main():
    projects = json.loads(os.environ["CI_EXAMPLE_PROJECTS"])
    with tempfile.TemporaryDirectory(prefix="memobits-example-ci-") as temp:
        for i, name in enumerate(projects):
            validate(Path(name), Path(temp) / f"{i}.wasm")
    if os.environ["CI_ANALYSIS_EXAMPLES"] == "true":
        files = sorted(Path("examples/analysis").glob("*.mb"))
        if files:
            run("fmt", "--check", *files)
            for source in files:
                run("analyze", source)
                run("ownership", source)


if __name__ == "__main__":
    main()
