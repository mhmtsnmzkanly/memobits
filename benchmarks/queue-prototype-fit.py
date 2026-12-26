#!/usr/bin/env python3
"""Measure fixed-heap fit of the actual Queue implementations, with FIFO checks."""
import pathlib
import subprocess
import sys
import tempfile

compiler = str(pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "target/debug/mb").resolve())
here = pathlib.Path(__file__).resolve().parent
variants = [("core", "Queue", "")]
for name, typename, filename in [
    ("ring", "RingQueue", "queue-ring.mb"),
    ("stacks", "StackQueue", "queue-stacks.mb"),
    ("segments", "SegQueue", "queue-segments.mb"),
]:
    variants.append((name, typename, (here / filename).read_text()))

with tempfile.TemporaryDirectory(prefix="queue-fit-") as directory:
    root = pathlib.Path(directory)
    (root / "src").mkdir()
    for name, typename, prefix in variants:
        # Match queue-fit.py's live allocations at the capacity check.
        setup = (f"var queue: {typename}<u32> = {typename}::new();\n    if !queue.try_reserve(20000) {{ return 3; }}"
                 if name == "segments" else f"var queue: {typename}<u32> = {typename}::with_capacity(20000);")
        source = prefix + f"""
fn make(tag: u32, n: u32) -> List<u32> {{
    let values: List<u32> = List::with_capacity(n);
    values
}}
fn main() -> u32 {{
    {setup}
    let keys := IntSet::with_capacity(20000u32);
    let a := make(0, 20000);
    let b := make(0, 0x4e20);
    assert(queue.capacity() >= 20000);
    assert(keys.capacity() >= 20000);
    assert(a.capacity() >= 20000);
    assert(b.capacity() >= 20000);
    // Keep all four owners live while filling and draining the queue.
    loop i in 0u32..20000u32 {{ queue.enqueue(i); }}
    loop i in 0u32..20000u32 {{
        let v := try queue.dequeue() else {{ return 1; }};
        if v != i {{ return 2; }}
    }}
    assert(queue.dequeue().is_none());
    assert(!queue.try_reserve(4294967295u32));
    assert(keys.capacity() >= 20000);
    assert(a.capacity() >= 20000);
    assert(b.capacity() >= 20000);
    42
}}
"""
        (root / "src/main.mb").write_text(source)
        for pages in range(1, 129):
            (root / "project.toml").write_text(
                "[package]\nname='fit'\n[host.cli]\nentry='main::main'\n"
                f"allocator='fixed'\nstack_size=4096\nfixed_heap_pages={pages}\n"
            )
            result = subprocess.run([compiler, "run", "--no-fuel-limit"], cwd=root,
                                    capture_output=True, text=True)
            if result.returncode == 0:
                if name == "segments" and result.stdout == "Result: u32(3)\n":
                    continue
                if result.stdout != "Result: u32(42)\n":
                    raise RuntimeError(result.stdout)
                if name in ("core", "segments") and pages > 5:
                    raise RuntimeError(f"{name} exceeded the 5-page fit budget")
                print(f"{name}: minimum {pages} heap pages", flush=True)
                break
            if "error[RE007]: guest heap allocation failed" not in result.stderr:
                raise RuntimeError(result.stderr)
        else:
            raise RuntimeError(f"{name}: no fit in 128 heap pages")

        # Automatic sizing estimates direct constant requests. Prototypes may
        # use indirect requests which the estimator cannot currently see.
        (root / "project.toml").write_text(
            "[package]\nname='auto'\n[host.cli]\nentry='main::main'\n"
            "allocator='fixed'\nstack_size=4096\n"
        )
        result = subprocess.run([compiler, "run", "--no-fuel-limit"], cwd=root,
                                capture_output=True, text=True)
        if name == "segments" and result.returncode == 0 and result.stdout == "Result: u32(3)\n":
            print(f"{name}: automatic sizing exhausted the heap", flush=True)
        elif result.returncode == 0 and result.stdout == "Result: u32(42)\n":
            print(f"{name}: automatic sizing passed", flush=True)
        elif name != "core" and "error[RE007]: guest heap allocation failed" in result.stderr:
            print(f"{name}: automatic sizing exhausted the heap", flush=True)
        else:
            raise RuntimeError(f"{name}: {result.stdout} {result.stderr}")

        # A bounded allocator must return the rejected value and retain FIFO.
        failure_source = prefix + f"""
fn main() -> u32 {{
    var queue: {typename}<u32> = {typename}::new();
    var count := 0u32;
    var refused := false;
    loop if count < 100000u32 && !refused {{
        match queue.try_enqueue(count) {{
            Some(value) => {{ assert(value == count); refused = true; }},
            None => {{ count += 1; }},
        }}
    }}
    assert(refused);
    assert(!queue.try_reserve(4294967295u32));
    assert(queue.len() == count);
    loop i in 0u32..count {{
        let v := try queue.dequeue() else {{ return 1; }};
        if v != i {{ return 2; }}
    }}
    assert(queue.dequeue().is_none());
    42
}}
"""
        (root / "src/main.mb").write_text(failure_source)
        (root / "project.toml").write_text(
            "[package]\nname='failure'\n[host.cli]\nentry='main::main'\n"
            "allocator='fixed'\nstack_size=4096\nfixed_heap_pages=1\n"
        )
        result = subprocess.run([compiler, "run", "--no-fuel-limit"], cwd=root,
                                capture_output=True, text=True)
        if result.returncode or result.stdout != "Result: u32(42)\n":
            raise RuntimeError(f"{name}: {result.stdout} {result.stderr}")
        print(f"{name}: fixed-heap refusal and FIFO passed", flush=True)
