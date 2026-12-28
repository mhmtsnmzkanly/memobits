//! Repeated calls on the same instance, with optional cross-revision measurements.

use super::{make_fixture, shape, Fixture};
use std::{env, fs, path::Path, process::Command, time::Instant};

const WORKLOAD: &str = include_str!("../fixtures/alloc_layer/map_reuse.mb");
const WARMUPS: usize = 3;
const TRIALS: usize = 10;

// Use one engine harness for alternating release binaries. Normal tests
// always exercise Cargo's own mb, including when only a path is set.
fn review_cli() -> std::path::PathBuf {
    if env::var_os("MEMOBITS_REVIEW").is_some() {
        if let Some(path) = env::var_os("MEMOBITS_REVIEW_CLI") {
            return path.into();
        }
    }
    env!("CARGO_BIN_EXE_mb").into()
}

fn build(project: &Fixture, cli: &Path, component: bool) -> Vec<u8> {
    build_with_flags(project, cli, component, &[])
}

fn build_with_flags(project: &Fixture, cli: &Path, component: bool, flags: &[&str]) -> Vec<u8> {
    let mut command = Command::new(cli);
    command.args(["build", "--strip"]).args(flags);
    command.current_dir(&project.0);
    if !component {
        command.arg("--core");
    }
    let output = command.args(["--output", "map.wasm"]).output().unwrap();
    assert!(output.status.success(), "{output:?}");
    fs::read(project.0.join("map.wasm")).unwrap()
}

fn samples(label: &str, mut call: impl FnMut()) {
    for _ in 0..WARMUPS {
        call();
    }
    let mut times = [0u128; TRIALS];
    for time in &mut times {
        let start = Instant::now();
        call();
        *time = start.elapsed().as_nanos();
    }
    println!("{label} ns {times:?}");
    times.sort_unstable();
    let mid = TRIALS / 2;
    println!(
        "{label} ns min={} median={} max={}",
        times[0],
        (times[mid - 1] + times[mid]) as f64 / 2.0,
        times[TRIALS - 1]
    );
}

// Scalar entries keep memory private. Expose it only in the execution
// copy, after measuring and comparing the untouched artifacts.
fn expose_memory(bytes: &[u8]) -> Vec<u8> {
    use wasm_encoder::{ExportKind, ExportSection, Module, RawSection};
    let mut module = Module::new();
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        let payload = payload.unwrap();
        if let wasmparser::Payload::ExportSection(exports) = payload {
            let mut section = ExportSection::new();
            for export in exports {
                let export = export.unwrap();
                let kind = match export.kind {
                    wasmparser::ExternalKind::Func => ExportKind::Func,
                    wasmparser::ExternalKind::Global => ExportKind::Global,
                    other => panic!("unexpected fixture export {other:?}"),
                };
                section.export(export.name, kind, export.index);
            }
            section.export("measured_memory", ExportKind::Memory, 0);
            module.section(&section);
        } else if let Some((id, range)) = payload.as_section() {
            module.section(&RawSection {
                id,
                data: &bytes[range.start as usize..range.end as usize],
            });
        }
    }
    module.finish()
}

// Measure engine-specific fuel on a separate instance. Metering changes
// generated code and must stay out of the wall-time samples.
fn fuel(bytes: &[u8], limit: usize, expected: i32) {
    measure_fuel(bytes, limit, expected, false);
}

fn measure_fuel(bytes: &[u8], limit: usize, expected: i32, timed: bool) {
    const BUDGET: u64 = 10_000_000_000;
    let mut config = wasmtime::Config::new();
    config.consume_fuel(true);
    let engine = wasmtime::Engine::new(&config).unwrap();
    let module = wasmtime::Module::new(&engine, bytes).unwrap();
    let limits = wasmtime::StoreLimitsBuilder::new()
        .memory_size(limit)
        .build();
    let mut store = wasmtime::Store::new(&engine, limits);
    store.limiter(|s| s);
    store.set_fuel(BUDGET).unwrap();
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
    let main = instance
        .get_typed_func::<(), i32>(&mut store, "main")
        .unwrap();
    let start = store.get_fuel().unwrap();
    assert_eq!(main.call(&mut store, ()).unwrap(), expected);
    println!(
        "wasmtime first call fuel {}",
        start - store.get_fuel().unwrap()
    );
    if timed {
        samples("wasmtime warm", || {
            assert_eq!(main.call(&mut store, ()).unwrap(), expected);
        });
    }

    let mut config = wasmi::Config::default();
    config.consume_fuel(true);
    let engine = wasmi::Engine::new(&config);
    let module = wasmi::Module::new(&engine, bytes).unwrap();
    let limits = wasmi::StoreLimitsBuilder::new().memory_size(limit).build();
    let mut store = wasmi::Store::new(&engine, limits);
    store.limiter(|s| s);
    store.set_fuel(BUDGET).unwrap();
    let instance = wasmi::Linker::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .unwrap();
    let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
    let start = store.get_fuel().unwrap();
    assert_eq!(main.call(&mut store, ()).unwrap(), expected);
    println!(
        "wasmi first call fuel {}",
        start - store.get_fuel().unwrap()
    );
    if timed {
        samples("wasmi warm", || {
            assert_eq!(main.call(&mut store, ()).unwrap(), expected);
        });
    }
}

fn execute(bytes: &[u8], pages: u64, expected: i32) {
    let limit = pages as usize * 65536;
    let start = Instant::now();
    let engine = wasmtime::Engine::default();
    let module = wasmtime::Module::new(&engine, bytes).unwrap();
    assert_eq!(module.imports().len(), 0);
    let limits = wasmtime::StoreLimitsBuilder::new()
        .memory_size(limit)
        .build();
    let mut store = wasmtime::Store::new(&engine, limits);
    store.limiter(|s| s);
    let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
    let main = instance
        .get_typed_func::<(), i32>(&mut store, "main")
        .unwrap();
    let memory = instance.get_memory(&mut store, "measured_memory").unwrap();
    println!("wasmtime setup ns {}", start.elapsed().as_nanos());
    let mut retained = None;
    samples("wasmtime", || {
        assert_eq!(main.call(&mut store, ()).unwrap(), expected);
        let size = memory.size(&store);
        assert_eq!(*retained.get_or_insert(size), size);
    });

    let start = Instant::now();
    let engine = wasmi::Engine::default();
    let module = wasmi::Module::new(&engine, bytes).unwrap();
    let limits = wasmi::StoreLimitsBuilder::new().memory_size(limit).build();
    let mut store = wasmi::Store::new(&engine, limits);
    store.limiter(|s| s);
    let instance = wasmi::Linker::new(&engine)
        .instantiate_and_start(&mut store, &module)
        .unwrap();
    let main = instance.get_typed_func::<(), i32>(&store, "main").unwrap();
    let memory = instance.get_memory(&store, "measured_memory").unwrap();
    println!("wasmi setup ns {}", start.elapsed().as_nanos());
    samples("wasmi", || {
        assert_eq!(main.call(&mut store, ()).unwrap(), expected);
        assert_eq!(Some(memory.size(&store)), retained);
    });
    println!(
        "limit {pages} retained {} result {expected}",
        retained.unwrap()
    );
    if env::var_os("MEMOBITS_REVIEW").is_some() {
        fuel(bytes, limit, expected);
    }
}

#[test]
fn repeated_map_replacements_survive_refusal_and_growth() {
    let baseline = env::var_os("MEMOBITS_BASELINE_CLI");
    let binary = review_cli();
    let candidate = binary.as_path();
    for (policy, grow) in [
        (
            "allocator='fixed'\nfixed_heap_pages=1\nstack_size=10240",
            false,
        ),
        ("allocator='growable'\nstack_size=10240", true),
    ] {
        let project = make_fixture(policy, WORKLOAD);
        let mut reference = None;
        for cli in baseline
            .as_deref()
            .map(Path::new)
            .into_iter()
            .chain([candidate])
        {
            println!("grow {grow} compiler {}", cli.display());
            let bytes = build(&project, cli, false);
            let component = build(&project, cli, true);
            let layout = shape(&bytes);
            let (initial, max) = layout.memory.unwrap();
            assert_eq!(layout.grows, grow);
            assert_eq!(shape(&component).grows, grow);
            assert_eq!(max == Some(initial), !grow);
            println!(
                "core {} component {} functions {} initial {initial} max {max:?}",
                bytes.len(),
                component.len(),
                layout.functions
            );
            println!("instructions {}", layout.instructions);
            if env::var_os("MEMOBITS_REVIEW").is_some() {
                samples("check", || {
                    let status = Command::new(cli)
                        .current_dir(&project.0)
                        .arg("check")
                        .output()
                        .unwrap();
                    assert!(status.status.success(), "{status:?}");
                });
            }
            if baseline.is_some() || env::var_os("MEMOBITS_REVIEW").is_some() {
                samples("build", || assert_eq!(build(&project, cli, false), bytes));
            }
            if baseline.is_some() {
                if let Some((before, before_component)) = reference.take() {
                    assert!(bytes == before, "core artifact changed");
                    assert!(component == before_component, "component artifact changed");
                } else {
                    reference = Some((bytes.clone(), component));
                }
            }
            let bytes = expose_memory(&bytes);
            execute(&bytes, initial, 1);
            if grow {
                execute(&bytes, initial + 4, 2);
            }
        }
    }
}

// Keep the workload and its correctness oracle in the same guest. Setup
// runs once per invocation so each engine starts with identical contents.
fn collection_workload(case: &str, size: u32, rounds: u32) -> String {
    let (setup, step) = match case {
        "fifo" => (
            "var q: Queue<u32> = Queue::with_capacity(n);
             loop i in 0u32..n { q.enqueue(i); }",
            "let value := try q.dequeue() else { return -1; };
             if value != j { return -2; }
             if !q.try_enqueue(n + j).is_none() { return -3; }",
        ),
        "shift" => (
            "var slots: List<u32> = List::with_capacity(n);
             loop i in 0u32..n { slots.push(i); }",
            "if slots.remove(0) != j { return -2; }
             slots.push(n + j);",
        ),
        "ring" => (
            "var slots: List<u32> = List::with_capacity(n);
             loop i in 0u32..n { slots.push(i); }
             var head: u32 = 0;",
            "if slots[head] != j { return -2; }
             slots[head] = n + j;
             head = (head + 1) % n;",
        ),
        operation => (
            "var map: IntMap<i32> = IntMap::with_capacity(n);
             loop i in 0u32..n { map.put(i, i as i32); }",
            match operation {
                "hit" => "let key := j % n; if map.get_or(key, -1) != (key as i32) { return -4; }",
                "miss" => "if map.get_or(n + j, -1) != -1 { return -5; }",
                "rotate" => {
                    "let key := j % n; if !map.remove(key) { return -6; }
                    if !map.try_put(key, key as i32).is_none() { return -7; }
                    if map.len() != n { return -8; }"
                }
                _ => unreachable!(),
            },
        ),
    };
    format!(
        "fn main() -> i32 {{
        let n: u32 = {size};
        {setup}
        loop j in 0u32..{rounds}u32 {{ {step} }}
        42
    }}"
    )
}

#[test]
fn collection_scaling() {
    let review = env::var_os("MEMOBITS_REVIEW").is_some();
    let sizes: &[u32] = if review { &[1, 8, 32, 128, 512] } else { &[8] };
    let rounds = if review { 2048 } else { 32 };
    for &size in sizes {
        for case in ["fifo", "shift", "ring", "hit", "miss", "rotate"] {
            let source = collection_workload(case, size, rounds);
            let project = make_fixture(
                "allocator='fixed'\nfixed_heap_pages=1\nstack_size=10240",
                &source,
            );
            let bytes = build(&project, review_cli().as_path(), false);
            let layout = shape(&bytes);
            assert!(!layout.grows);
            let (initial, maximum) = layout.memory.unwrap();
            assert_eq!(maximum, Some(initial));
            println!(
                "case {case} size {size} rounds {rounds} bytes {}",
                bytes.len()
            );
            execute(&expose_memory(&bytes), initial, 42);
        }
    }
    if review {
        for (name, ty, implementation) in [
            ("core-queue", "Queue", ""),
            (
                "ring-queue",
                "RingQueue",
                include_str!("../../../../benchmarks/queue-ring.mb"),
            ),
            (
                "stack-queue",
                "StackQueue",
                include_str!("../../../../benchmarks/queue-stacks.mb"),
            ),
            (
                "segmented-queue",
                "SegQueue",
                include_str!("../../../../benchmarks/queue-segments.mb"),
            ),
        ] {
            for size in [3, 128, 1024, 8192] {
                let workload = collection_workload("fifo", size, rounds)
                    .replace("Queue<", &format!("{ty}<"))
                    .replace("Queue::", &format!("{ty}::"));
                let source = format!("{implementation}\n{workload}");
                let project = make_fixture(
                    "allocator='fixed'\nfixed_heap_pages=8\nstack_size=10240",
                    &source,
                );
                let bytes = build(&project, review_cli().as_path(), false);
                let layout = shape(&bytes);
                assert!(!layout.grows);
                let (initial, maximum) = layout.memory.unwrap();
                assert_eq!(maximum, Some(initial));
                println!(
                    "case {name} size {size} rounds {rounds} bytes {}",
                    bytes.len()
                );
                execute(&expose_memory(&bytes), initial, 42);
            }
        }
    }
}

fn core_probe(label: &str, source: &str) {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages=1\nstack_size=10240",
        source,
    );
    let bytes = build(&project, Path::new(env!("CARGO_BIN_EXE_mb")), false);
    let layout = shape(&bytes);
    assert!(!layout.grows);
    println!("probe {label} bytes {}", bytes.len());
    let Some((pages, maximum)) = layout.memory else {
        // Scalar-only code needs no linear memory on either engine.
        return fuel(&bytes, 0, 42);
    };
    assert_eq!(maximum, Some(pages));
    execute(&expose_memory(&bytes), pages, 42);
}

// These top-level application functions end with an unindented brace.
fn app_function(source: &str, name: &str) -> String {
    let signature = format!("fn {name}(");
    let (_, tail) = source.split_once(&signature).expect("application function");
    let (body, _) = tail.split_once("\n}").expect("function end");
    format!("{signature}{body}\n}}")
}

#[test]
fn markdown_line_construction() {
    // Use the application's join routine, changing only the two appends.
    let html = include_str!("../../../../examples/apps/markdown/src/html.mb");
    let buffered = app_function(html, "join_lines");
    let concat = buffered.replace("out.push_str(", "out = out.concat(");
    assert_eq!(concat.matches("out = out.concat(").count(), 2);
    for (name, routine) in [("concat", concat), ("push", buffered)] {
        for n in [0u32, 128, 512] {
            let source = format!(
                r#"
                {routine}
                fn main() -> i32 {{
                    var lines: List<string> = [];
                    loop i in 0u32..{n}u32 {{
                        let line := "é".concat("😀");
                        lines.push(line);
                    }}
                    let result := join_lines(lines.borrow());
                    let moved := result;
                    if moved.len() != {length}u32 {{ return -1; }}
                    loop j in 0u32..lines.len() {{
                        let start := j * 7u32;
                        if j > 0 && (moved.byte_at(start - 1) ?? 0) != 10 {{ return -2; }}
                        if (moved.scalar_at(start) ?? 0) != 233 {{ return -3; }}
                        if (moved.scalar_at(start + 2) ?? 0) != 128512 {{ return -4; }}
                    }}
                    42
                }}"#,
                length = (7 * n).saturating_sub(1)
            );
            core_probe(&format!("{name}-{n}"), &source);
        }
    }
}

#[test]
fn markdown_append_exhaustion() {
    let suffix = "b".repeat(70000);
    let source =
        format!(r#"fn main() -> u32 {{ var out := "a"; out.push_str("{suffix}"); out.len() }}"#);
    let project = make_fixture("allocator='fixed'\nfixed_heap_pages=1", &source);
    let bytes = project.artifact("append.wasm");
    assert!(!shape(&bytes).grows);
    let failure = project.run(&["run", "append.wasm"]);
    assert!(!failure.status.success());
    assert!(super::stderr(&failure).contains("guest heap allocation failed"));
}

#[test]
fn diff_lookahead() {
    core_probe(
        "lookahead",
        r#"
        fn next_change(ops: borrow List<string>, start: u32, end: u32) -> u32? {
            loop i in start..end {
                if ops[i].len() > 0 { return Some(i); }
            }
            None
        }
        fn main() -> i32 {
            var ops: List<string> = [];
            loop round in 0..256 {
                let keep := "".concat("");
                let edit := "+".concat("");
                ops.push(keep);
                ops.push(edit);
                if !next_change(ops.borrow(), 0, 1).is_none() { return -1; }
                if (next_change(ops.borrow(), 0, 2) ?? 0) != 1 { return -2; }
                if (next_change(ops.borrow(), 1, 2) ?? 0) != 1 { return -3; }
                ops.clear();
            }
            42
        }
    "#,
    );
}

#[test]
fn application_math_boundaries() {
    let matrix = include_str!("../../../../examples/apps/matrix-lu/src/matrix.mb");
    let arena = include_str!("../../../../examples/apps/neuro-arena/src/arena.mb");
    let abs = app_function(matrix, "abs_f64");
    let clamp = app_function(arena, "clamp_unit");
    core_probe(
        "math",
        &format!(
            r#"
        {abs}
        {clamp}
        fn main() -> i32 {{
            let nan: f64 = 0.0 / 0.0;
            let inf: f64 = 1.0 / 0.0;
            if clamp_unit(inf) != 1.0 || clamp_unit(-inf) != -1.0 {{ return -1; }}
            if clamp_unit(1.0) != 1.0 || clamp_unit(-1.0) != -1.0 {{ return -2; }}
            if clamp_unit(0.125) != 0.125 || abs_f64(-0.125) != 0.125 {{ return -3; }}
            if abs_f64(-inf) != inf {{ return -4; }}
            if 1.0 / abs_f64(-0.0) != -inf || 1.0 / clamp_unit(-0.0) != -inf {{ return -5; }}
            if abs_f64(nan) == abs_f64(nan) || clamp_unit(nan) == clamp_unit(nan) {{ return -6; }}
            42
        }}
    "#
        ),
    );
}

#[test]
fn fixed_frame_cursor() {
    core_probe("frame", include_str!("../fixtures/alloc_layer/frame.mb"));
}

#[test]
fn diff_lookahead_rejects_invalidation() {
    let project = make_fixture(
        "",
        r#"
        fn main() -> i32 {
            var ops: List<string> = [];
            let edit := "+".concat("");
            ops.push(edit);
            let scan := ops.borrow();
            ops.clear();
            scan.len() as i32
        }
    "#,
    );
    super::fails_with(&project.run(&["check"]), "BE005");
}

#[test]
fn scalar_pass_cost() {
    let project = make_fixture(
        "",
        "fn main() -> i32 {
        var total := 0;
        loop i in 0..1000 {
            if 6 * 7 == 42 { total += 2 * 3; } else { total += 1; }
        }
        total
    }",
    );
    let binary = review_cli();
    let cli = binary.as_path();
    for flags in [
        &[][..],
        &["--fold-constants"],
        &["--dead-code"],
        &["--fold-constants", "--dead-code"],
    ] {
        let bytes = build_with_flags(&project, cli, false, flags);
        let layout = shape(&bytes);
        assert!(!layout.grows && layout.memory.is_none());
        println!(
            "{flags:?} bytes={} instructions={} functions={}",
            bytes.len(),
            layout.instructions,
            layout.functions
        );
        measure_fuel(&bytes, 0, 6000, env::var_os("MEMOBITS_REVIEW").is_some());
    }
}

#[test]
fn comparison_pass_cost() {
    let project = make_fixture(
        "stack_size=4096",
        "fn below(a:i32,b:i32) -> bool { a < b }
        fn main() -> i32 {
            var n := 0;
            loop i in 0..1000 { if below(i,42) { n += 1; } }
            n
        }",
    );
    let binary = review_cli();
    let cli = binary.as_path();
    for flags in [&[][..], &["--inline-comparisons"]] {
        let bytes = build_with_flags(&project, cli, false, flags);
        let component = build_with_flags(&project, cli, true, flags);
        let layout = shape(&bytes);
        assert!(!layout.grows && layout.memory.is_none());
        println!(
            "{flags:?} bytes={} component={} instructions={} functions={}",
            bytes.len(),
            component.len(),
            layout.instructions,
            layout.functions
        );
        measure_fuel(&bytes, 0, 42, env::var_os("MEMOBITS_REVIEW").is_some());
    }
}

#[test]
fn fixed_index_pass_cost() {
    let project = make_fixture(
        "stack_size=4096\nallocator='fixed'\nfixed_heap_pages=1",
        "fn main() -> i32 {
        var a := [0, 2];
        loop i in 0..1000 { a[0] += a[1]; }
        a[0]
    }",
    );
    let binary = review_cli();
    let cli = binary.as_path();
    let mut baseline = None;
    for flags in [&[][..], &["--fixed-indices"]] {
        let bytes = build_with_flags(&project, cli, false, flags);
        let component = build_with_flags(&project, cli, true, flags);
        let layout = shape(&bytes);
        let (pages, maximum) = layout.memory.unwrap();
        assert_eq!(maximum, Some(pages));
        assert!(!layout.grows);
        if let Some((count, memory)) = baseline {
            assert!(layout.instructions < count);
            assert_eq!(memory, layout.memory);
        } else {
            baseline = Some((layout.instructions, layout.memory));
        }
        println!(
            "{flags:?} bytes={} component={} instructions={} functions={} pages={pages}",
            bytes.len(),
            component.len(),
            layout.instructions,
            layout.functions
        );
        measure_fuel(
            &bytes,
            pages as usize * 65536,
            2000,
            env::var_os("MEMOBITS_REVIEW").is_some(),
        );
    }
}

#[test]
fn return_copy_pass_cost() {
    let project = make_fixture(
        "stack_size=4096",
        "fn local(x:i32) -> i32 { x }
        fn main() -> i32 {
            var n := 0;
            loop i in 0..1000 { n += local(1); }
            n
        }",
    );
    let binary = review_cli();
    let cli = binary.as_path();
    let mut baseline = None;
    for flags in [&[][..], &["--return-copies"]] {
        let bytes = build_with_flags(&project, cli, false, flags);
        let component = build_with_flags(&project, cli, true, flags);
        let layout = shape(&bytes);
        assert!(!layout.grows && layout.memory.is_none());
        if let Some(count) = baseline {
            assert!(layout.instructions < count);
        } else {
            baseline = Some(layout.instructions);
        }
        println!(
            "{flags:?} bytes={} component={} instructions={} functions={}",
            bytes.len(),
            component.len(),
            layout.instructions,
            layout.functions
        );
        measure_fuel(&bytes, 0, 1000, env::var_os("MEMOBITS_REVIEW").is_some());
    }
}

// A production key and a deliberately constant hash use the same equality
// test. Check every hit and miss instead of trusting the aggregate count.
fn index_fixture(policy: &str, size: u32, chained: bool, collide: bool) -> Fixture {
    let (imports, init, lookup) = if chained {
        (
            "use hashmap;",
            "var keys := hashmap::new_hash_map<hash::Key64, i32>(4u32, hash::key64_eq);",
            "contains_key",
        )
    } else {
        (
            "",
            "var keys: EqMap<hash::Key64,i32> = EqMap::new();",
            "contains",
        )
    };
    let source = format!(
        r#"use hash;
{imports}
fn main() -> i32 {{
    let n := {size};
    {init}
    loop i in 0..n {{
        keys.put(hash::Key64 {{ id: i as u64 }}, i);
    }}
    let absent := hash::Key64 {{ id: n as u64 }};
    var hits := 0;
    loop j in 0..128 {{
        let probe := hash::Key64 {{ id: ((j * 17) % n) as u64 }};
        if !keys.{lookup}(probe.borrow()) {{return -1;}}
        if keys.{lookup}(absent.borrow()) {{return -2;}}
        hits++;
    }}
    hits
}}"#
    );
    let project = make_fixture(policy, &source);
    let mut hash = include_str!("../../../../examples/apps/lru-cache/src/hash.mb").to_string();
    if collide {
        assert_eq!(hash.matches("mix64(self.id)").count(), 1);
        hash = hash.replace("mix64(self.id)", "0u64");
    }
    hash.push_str(
        r#"
pub extend Key64 of KeyEquality {
    type Other = Self;
    fn key_eq(borrow self, other: borrow Key64) -> bool { self.id == other.id }
}
"#,
    );
    project.write("src/hash.mb", hash);
    if chained {
        project.write(
            "src/hashmap.mb",
            include_str!("../../../../examples/apps/lru-cache/src/hashmap.mb"),
        );
        project.write(
            "src/buckets.mb",
            include_str!("../../../../examples/apps/lru-cache/src/buckets.mb"),
        );
    }
    project
}

#[test]
fn map_index_cost() {
    let review = env::var_os("MEMOBITS_REVIEW").is_some();
    let sizes: &[u32] = if review {
        &[5, 8, 64, 128, 256]
    } else {
        &[8, 128]
    };
    let binary = review_cli();
    let cli = binary.as_path();
    for (policy, grow) in [
        (
            "allocator='fixed'\nfixed_heap_pages=1\nstack_size=10240",
            false,
        ),
        ("allocator='growable'\nstack_size=10240", true),
    ] {
        for &size in sizes {
            for (chained, collide) in [(false, false), (true, false), (true, true)] {
                let project = index_fixture(policy, size, chained, collide);
                let bytes = build(&project, cli, false);
                let layout = shape(&bytes);
                let (initial, max) = layout.memory.unwrap();
                assert_eq!(layout.grows, grow);
                assert_eq!(max == Some(initial), !grow);
                let limit = initial + u64::from(grow);
                println!("index size={size} chained={chained} collide={collide} grow={grow} bytes={} initial={initial} cap={limit}",bytes.len());
                measure_fuel(&bytes, limit as usize * 65536, 128, review);
            }
        }
    }
}

const SERIES: &str = include_str!("../fixtures/alloc_layer/series.mb");

#[test]
fn shared_series_cost() {
    for grow in [false, true] {
        let policy = if grow {
            "allocator='growable'\nstack_size=10240"
        } else {
            "allocator='fixed'\nfixed_heap_pages=1\nstack_size=10240"
        };
        for window in [false, true] {
            for shared in [false, true] {
                let source = if shared {
                    let init = if window {
                        "var items := Window {data:[4,7,99,10,7]};"
                    } else {
                        "var items: List<i32> = [4,7,99,10,7];"
                    };
                    format!("{SERIES}\nfn main() -> i32 {{ {init} exercise(items.share()) }}")
                } else {
                    let direct = include_str!("../fixtures/alloc_layer/series_loop.mb");
                    if window {
                        direct.replace("items: List<i32>", "items: array<i32, 5>")
                    } else {
                        direct.into()
                    }
                };
                let f = make_fixture(policy, &source);
                let bytes = build(&f, Path::new(env!("CARGO_BIN_EXE_mb")), false);
                let layout = shape(&bytes);
                let (initial, max) = layout.memory.unwrap();
                assert_eq!(layout.grows, grow);
                assert_eq!(max == Some(initial), !grow);
                let cap = initial + u64::from(grow);
                println!("series grow={grow} window={window} shared={shared} bytes={} initial={initial} cap={cap}",bytes.len());
                measure_fuel(
                    &bytes,
                    cap as usize * 65536,
                    42,
                    env::var_os("MEMOBITS_REVIEW").is_some(),
                );
            }
        }
    }
}

#[test]
fn shared_series_refuses_before_callbacks() {
    let source = format!(
        "{SERIES}\n{}",
        r#"
type Zeros { length:u32 } extend {
    fn Series::count(borrow self) -> u32 { self.length }
    fn Series::room(borrow self) -> u32 { self.length }
    fn Series::read_at(borrow self,i:u32) -> i32 { assert(false); 0 }
    fn Series::set_at(share self,i:u32,value:i32) { assert(false); }
}
fn main() -> i32 {
    var empty: List<i32> = [];
    assert(find(empty.borrow(),first_hit).is_none());
    sort(empty.share());
    assert(fold(empty.borrow(),42,fn(a:i32,b:i32) => a+b)==42);
    let zeros := Zeros {length:65536};
    var out: List<i32> = [42];
    let before := out.capacity();
    assert(!out.try_reserve(65536));
    assert(out.capacity()==before);
    assert(out.len()==1);
    assert(!filter_map(zeros.borrow(),out.share(),fn(x:i32) => true,fn(x:i32) => x));
    assert(out.capacity()==before);
    assert(out.len()==1);
    out[0]
}"#
    );
    let f = make_fixture(
        "allocator='fixed'\nfixed_heap_pages=1\nstack_size=10240",
        &source,
    );
    let bytes = build(&f, Path::new(env!("CARGO_BIN_EXE_mb")), false);
    let (pages, maximum) = shape(&bytes).memory.unwrap();
    assert_eq!(Some(pages), maximum);
    fuel(&bytes, pages as usize * 65536, 42);
}

// Exercise production storage in both policies. Keep allocations live across
// growth to force relocation, then verify all owners on both sides of it.
#[test]
fn storage_matrix() {
    let review = env::var_os("MEMOBITS_REVIEW").is_some();
    let rounds = if review { 2048 } else { 32 };
    let mut cases = vec![
        (
            "owners",
            format!(
                r#"fn main() -> i32 {{
            var q: Queue<string> = Queue::with_capacity(32);
            loop i in 0u32..32u32 {{ q.enqueue("word".concat("!")); }}
            loop i in 0u32..{rounds}u32 {{
                let word := try q.dequeue() else {{ return -1; }};
                if word.len() != 5 || !word.starts_with("word!") {{ return -2; }}
                if !q.try_enqueue(word).is_none() {{ return -3; }}
            }}
            if q.len() != 32 {{ return -4; }}
            42
        }}"#
            ),
        ),
        (
            "fragment",
            r#"fn main() -> i32 {
            var first: List<u32> = List::with_capacity(18000);
            first.push(41);
            var neighbor: List<u32> = List::with_capacity(18000);
            neighbor.push(1);
            if !first.try_reserve(24000) { return -1; }
            if first.try_reserve(4294967295) { return -2; }
            (first[0] + neighbor[0]) as i32
        }"#
            .to_string(),
        ),
    ];
    if review {
        for n in [8, 512, 20000] {
            cases.push(("fifo", collection_workload("fifo", n, rounds)));
        }
        for case in ["hit", "miss", "rotate"] {
            cases.push((case, collection_workload(case, 8, rounds)));
        }
    }
    for (grow, policy) in [
        (
            false,
            "allocator='fixed'\nfixed_heap_pages=8\nstack_size=10240",
        ),
        (true, "allocator='growable'\nstack_size=10240"),
    ] {
        for (index, (name, source)) in cases.iter().enumerate() {
            let project = make_fixture(policy, source);
            let bytes = build(&project, review_cli().as_path(), false);
            let layout = shape(&bytes);
            let (initial, maximum) = layout.memory.unwrap();
            assert_eq!(layout.grows, grow);
            assert_eq!(maximum == Some(initial), !grow);
            println!(
                "storage {index} {name} grow={grow} bytes={} ops={} initial={initial}",
                bytes.len(),
                layout.instructions
            );
            execute(
                &expose_memory(&bytes),
                initial + if grow { 8 } else { 0 },
                42,
            );
        }
    }
}

#[test]
fn literal_branch_pass_cost() {
    let project = make_fixture("", "fn main() -> i32 { if true { 42 } else { 13 } }");
    for flags in [&[][..], &["--dead-code"]] {
        let bytes = build_with_flags(&project, review_cli().as_path(), false, flags);
        let layout = shape(&bytes);
        println!(
            "{flags:?} bytes={} instructions={} functions={}",
            bytes.len(),
            layout.instructions,
            layout.functions
        );
        measure_fuel(&bytes, 0, 42, env::var_os("MEMOBITS_REVIEW").is_some());
    }
}

/// Compare trusted, fixed-memory scalar kernels with the same execution
/// copies on both native engines and in benchmarks/optimizer/browser.cjs.
#[test]
#[ignore = "requires an explicit pair of trusted local benchmark artifacts"]
fn fixed_scalar_pair() {
    let dir = std::path::PathBuf::from(env::var_os("MEMOBITS_SCALAR_PAIR").unwrap());
    let mut pages = None;
    for side in ["before", "after"] {
        let bytes = fs::read(dir.join(format!("{side}.wasm"))).unwrap();
        let layout = shape(&bytes);
        let (initial, maximum) = layout.memory.unwrap();
        assert!(!layout.grows);
        assert_eq!(maximum, Some(initial));
        assert_eq!(*pages.get_or_insert(initial), initial);
        println!(
            "{side} bytes {} instructions {} pages {initial}",
            bytes.len(),
            layout.instructions
        );
        let copy = expose_memory(&bytes);
        execute(&copy, initial, 42);
        fs::write(dir.join(format!("measured-scalar.{side}.wasm")), copy).unwrap();
    }
}
