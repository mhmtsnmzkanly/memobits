"""Compare two local Linux mb binaries on repeated owning type graphs."""
from pathlib import Path
from statistics import median
import argparse
import subprocess
import tempfile
import time


def source(depth, kind):
    lines = ["type N0 { s: string }"]
    for i in range(1, depth + 1):
        child = f"N{i - 1}"
        if kind == "lists":
            lines.append(f"type N{i} {{ a: List<{child}>, b: List<{child}> }}")
        else:
            lines.append(f"type N{i} [ Left({child}), Right({child}), Empty ]")
    if kind == "lists":
        lines.append(f"fn main() -> i32 {{ let t := N{depth} {{ a: [], b: [] }}; t.a.len() as i32 + 42 }}")
    else:
        lines.append(f"fn main() -> i32 {{ let n := N{depth}::Empty; 42 }}")
    return "\n".join(lines)


def sample(mb, kind, project):
    command = (["build", "--core", "--output", "guest.wasm"]
               if kind == "lists" else ["ownership", "src/main.mb"])
    start = time.perf_counter_ns()
    subprocess.run(["/usr/bin/time", "-f", "%M", "-o", "rss", mb, *command],
                   check=True, cwd=project, stdout=subprocess.DEVNULL)
    elapsed = (time.perf_counter_ns() - start) / 1e6
    size = 0
    if kind == "lists":
        size = (project / "guest.wasm").stat().st_size
        result = subprocess.check_output([mb, "run", "guest.wasm"], cwd=project,
                                         text=True, timeout=60)
        if result != "Result: i32(42)\n":
            raise ValueError(result)
    return elapsed, int((project / "rss").read_text()), size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    args = parser.parse_args()
    binaries = [args.before.resolve(strict=True), args.after.resolve(strict=True)]
    print("shape depth compiler median_ms peak_rss_kib core_bytes")
    with tempfile.TemporaryDirectory() as temp:
        project = Path(temp)
        (project / "src").mkdir()
        (project / "project.toml").write_text(
            "[package]\nname='mixed'\nversion='0.1.0'\n[host.cli]\n"
            "entry='main::main'\nallocator='fixed'\nfixed_heap_pages=1\n")
        for kind, depths in [("lists", [4, 8, 12, 14]), ("enums", [8, 12, 16])]:
            for depth in depths:
                (project / "src/main.mb").write_text(source(depth, kind))
                samples = [[], []]
                for index in [0, 1, 1, 0] * 3:
                    samples[index].append(sample(binaries[index], kind, project))
                for label, runs in zip(["before", "after"], samples):
                    elapsed, memory, size = zip(*runs)
                    if len(set(size)) != 1:
                        raise ValueError(f"unstable size for {kind} at depth {depth}")
                    print(kind, depth, label, f"{median(elapsed):.2f}", max(memory), size[0])


if __name__ == "__main__":
    main()
