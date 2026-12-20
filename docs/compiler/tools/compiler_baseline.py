"""Time existing projects with one compiler and a fresh artifact directory."""

import hashlib
import json
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def summary(samples):
    return dict(raw=samples, median=statistics.median(samples),
                minimum=min(samples), maximum=max(samples))


def measure(command, directory, artifact=None, rejection=None):
    memory = directory / "rss"
    times, rss = [], []
    expected = None
    for trial in range(13):
        start = time.perf_counter_ns()
        result = subprocess.run(
            ["/usr/bin/time", "-q", "-f", "%M", "-o", memory, *command],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60,
        )
        elapsed = time.perf_counter_ns() - start
        if rejection:
            if result.returncode != 1 or rejection not in result.stderr or artifact.exists():
                raise RuntimeError((command, result.returncode, result.stderr.decode()))
        elif result.returncode:
            raise RuntimeError((command, result.stderr.decode()))
        output = (result.stdout, result.stderr, artifact.read_bytes() if artifact and not rejection else b"")
        if expected is None:
            expected = output
        if output != expected:
            raise RuntimeError(f"non-deterministic result for {command}")
        if trial >= 3:
            times.append(elapsed)
            rss.append(int(memory.read_text()))
    row = dict(command=command, wall_ns=summary(times), peak_rss_kib=summary(rss))
    if rejection:
        row.update(rejection=rejection.decode())
    elif artifact:
        row.update(size=len(expected[2]), sha256=hashlib.sha256(expected[2]).hexdigest())
    print(json.dumps(row), flush=True)


def pass_cost(binary, directory):
    for project in ["topics/basics", "apps/csv"]:
        manifest = f"examples/{project}/project.toml"
        artifact = directory / "passes.wasm"
        for flags in ([], ["--fold-constants"], ["--dead-code"],
                      ["--fold-constants", "--dead-code"]):
            measure([binary, "build", "--project", manifest, *flags,
                     "--output", str(artifact)], directory, artifact)


def comparison_cost(binary, directory):
    manifest = directory / "project.toml"
    manifest.write_text("[package]\nname='probe'\n[host.cli]\nentry='app::main'\nstack_size=4096\n")
    source = directory / "src"
    source.mkdir()
    (source / "app.mb").write_text("""
fn below(a:i32,b:i32) -> bool { a < b }
fn main() -> i32 {
    var n := 0;
    loop i in 0..1000 { if below(i,42) { n += 1; } }
    n
}
""")
    artifact = directory / "loop.wasm"
    for flags in ([], ["--inline-comparisons"]):
        measure([binary, "build", "--project", str(manifest), "--strip", *flags,
                 "--output", str(artifact)], directory, artifact)

    (source / "app.mb").write_text("""
fn local(x:i32) -> i32 { x }
fn main() -> i32 {
    var n := 0;
    loop i in 0..1000 { n += local(1); }
    n
}
""")
    for flags in ([], ["--return-copies"]):
        measure([binary, "build", "--project", str(manifest), "--strip", *flags,
                 "--output", str(artifact)], directory, artifact)

    (source / "app.mb").write_text("""
fn main() -> i32 {
    var a := [0, 2];
    loop i in 0..1000 { a[0] += a[1]; }
    a[0]
}
""")
    manifest.write_text(manifest.read_text() + "allocator='fixed'\nfixed_heap_pages=1\n")
    for flags in ([], ["--fixed-indices"]):
        measure([binary, "build", "--project", str(manifest), "--strip", *flags,
                 "--output", str(artifact)], directory, artifact)


def main(binary):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        pass_cost(binary, directory)
        comparison_cost(binary, directory)
        for project in ["topics/basics", "topics/arrays", "topics/generics-operators",
                        "topics/fixed-list", "topics/core-only", "apps/csv", "apps/regex-dfa"]:
            args = ["--project", f"examples/{project}/project.toml"]
            measure([binary, "check", *args], directory)
            for option in ([], ["--component"]):
                artifact = directory / (project.replace("/", "-") + ("-component" if option else "") + ".wasm")
                rejection = None
                if option and project == "apps/regex-dfa":
                    rejection = b"error[PE006]: unsupported component host import"
                measure([binary, "build", *args, *option, "--output", str(artifact)],
                        directory, artifact, rejection)


if __name__ == "__main__":
    main(*sys.argv[1:])
