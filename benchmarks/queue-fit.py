#!/usr/bin/env python3
"""Measure the minimum fixed heap for the Queue fit test and an optional-slot surrogate."""
import pathlib
import subprocess
import sys
import tempfile

compiler = str(pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "target/debug/mb").resolve())
with tempfile.TemporaryDirectory(prefix="memobits-queue-fit-") as directory:
    project = pathlib.Path(directory)
    (project / "src").mkdir()
    for representation, constructor in [
        ("queue", "let queue: Queue<u32> = Queue::with_capacity(SIZE);"),
        ("optional-slot-list", "let queue: List<u32?> = List::with_capacity(SIZE);"),
    ]:
        source = """
        const SIZE: u32 = 20000;
        fn make(tag: u32, n: u32) -> List<u32> {
            let values: List<u32> = List::with_capacity(n);
            values
        }
        fn main() -> u32 {
            CONSTRUCTOR
            let keys := IntSet::with_capacity(20_000u32);
            let a := make(0, 20000);
            let b := make(0, 0x4e20);
            assert(queue.capacity() >= SIZE);
            assert(keys.capacity() >= SIZE);
            assert(a.capacity() >= SIZE);
            assert(b.capacity() >= SIZE);
            42
        }
        """.replace("CONSTRUCTOR", constructor)
        (project / "src/main.mb").write_text(source)
        for pages in range(1, 13):
            (project / "project.toml").write_text(
                "[package]\nname='fit'\n[host.cli]\nentry='main::main'\n"
                f"allocator='fixed'\nstack_size=4096\nfixed_heap_pages={pages}\n"
            )
            result = subprocess.run([compiler, "run"], cwd=project, capture_output=True, text=True)
            if result.returncode == 0:
                if result.stdout != "Result: u32(42)\n":
                    raise RuntimeError(result.stdout)
                print(f"{representation}: minimum {pages} heap pages")
                break
            if "RE007" not in result.stderr:
                raise RuntimeError(result.stderr)
        else:
            raise RuntimeError(f"{representation}: no fit in 12 heap pages")
