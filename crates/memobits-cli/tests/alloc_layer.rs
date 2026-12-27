//! Core Lists, legacy imports and fixed or growable guest memory.

mod common;
#[path = "alloc_layer/measurement.rs"]
mod measurement;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;
use std::{fs, process::Output};

/// A project whose manifest has the given `[host.cli]` body (may be empty).
fn make_fixture(build: &str, main: &str) -> Fixture {
    let build = if build.is_empty() {
        String::new()
    } else {
        format!("{build}\n")
    };
    project_fixture(
        "memobits-alloc-layer",
        &format!("[package]\nname='layers'\n[host.cli]\nentry='main::main'\n{build}"),
        &[("main", main)],
    )
}

impl Fixture {
    /// Rewrite the manifest with another `[host.cli]` body, keeping the sources
    /// (so artifacts compare byte for byte, trap metadata paths included).
    fn set_build(&self, build: &str) {
        let build = if build.is_empty() {
            String::new()
        } else {
            format!("{build}\n")
        };
        fs::write(
            self.0.join("project.toml"),
            format!("[package]\nname='layers'\n[host.cli]\nentry='main::main'\n{build}"),
        )
        .unwrap();
    }

    fn artifact(&self, name: &str) -> Vec<u8> {
        let built = self.run(&["build", "--core", "--output", name]);
        assert!(built.status.success(), "{built:?}");
        fs::read(self.0.join(name)).unwrap()
    }
}

fn stdout(output: &Output) -> String {
    String::from_utf8(output.stdout.clone()).unwrap()
}

fn stderr(output: &Output) -> String {
    String::from_utf8(output.stderr.clone()).unwrap()
}

fn succeeds(output: &Output) {
    assert!(output.status.success(), "{output:?}");
    assert!(stderr(output).is_empty(), "{output:?}");
}

fn fails_with(output: &Output, code: &str) -> String {
    let text = stderr(output);
    assert!(!output.status.success(), "{output:?}");
    assert!(text.contains(&format!("error[{code}]")), "{text}");
    text
}

const LIST_BODY: &str = include_str!("fixtures/alloc_layer/list_body.mb");

#[test]
fn list_imports_work_in_every_form() {
    for (label, source) in [
        ("bare", LIST_BODY.to_owned()),
        ("direct", format!("use alloc::List;\n{LIST_BODY}")),
        ("grouped", format!("use alloc::{{List}};\n{LIST_BODY}")),
        (
            "module path",
            LIST_BODY.replace("List<u8>", "alloc::List<u8>").replacen(
                "fn main",
                "use alloc;\nfn main",
                1,
            ),
        ),
    ] {
        for build in ["", "allocator='growable'", "allocator='fixed'"] {
            let project = make_fixture(build, &source);
            let run = project.run(&["run"]);
            succeeds(&run);
            assert_eq!(stdout(&run), "Result: Ok(u32(2))\n", "{label} / {build}");
            succeeds(&project.run(&["check"]));
        }
    }
}

#[test]
fn queue_append_reuses_slots_and_relocates_owned_elements() {
    let source = r#"
fn main() -> i32 {
    var queue: Queue<string> = Queue::with_capacity(3);
    let slots := queue.capacity();
    loop _ in 0u32..slots {
        queue.enqueue("first".concat("!"));
    }
    assert(queue.capacity() == slots);
    assert(queue.len() == slots);
    queue.enqueue("last".concat("!"));
    assert(queue.capacity() > slots);
    let grown := queue.capacity();
    assert(!queue.try_reserve(4294967295));
    loop _ in 0u32..slots {
        match queue.dequeue() {
            Some(text) => assert(text.starts_with("first!")),
            None => assert(false),
        }
    }
    let rejected := queue.try_enqueue("again".concat("!"));
    assert(rejected.is_none());
    assert(queue.capacity() == grown);
    match queue.dequeue() {
        Some(text) => assert(text.starts_with("last!")),
        None => assert(false),
    }
    match queue.dequeue() {
        Some(text) => assert(text.starts_with("again!")),
        None => assert(false),
    }
    assert(queue.len() == 0);
    42
}"#;
    for build in [
        "allocator='fixed'\nfixed_heap_pages=1",
        "allocator='growable'",
    ] {
        let project = make_fixture(build, source);
        let run = project.run(&["run"]);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn fixed_pool_works_in_source_standalone_tests_and_components() {
    let source = include_str!("../../../examples/topics/fixed-list/src/main.mb");
    let project = make_fixture("allocator='fixed'", source);
    let bytes = project.artifact("list.wasm");
    let fixed = shape(&bytes);
    let (pages, max) = fixed.memory.unwrap();
    assert_eq!(max, Some(pages));
    assert!(!fixed.grows);
    for args in [&["run"][..], &["run", "list.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(100)\n");
    }
    succeeds(&project.run(&["build", "--tests", "--output", "checks.wasm"]));
    let checks = shape(&fs::read(project.0.join("checks.wasm")).unwrap());
    assert!(!checks.grows);
    let (initial, maximum) = checks.memory.unwrap();
    assert_eq!(maximum, Some(initial));
    let summary = include_str!("../../../examples/topics/fixed-list/README.md")
        .lines()
        .find(|line| line.starts_with("test result: ok. "))
        .expect("fixed-list must document its test summary");
    for args in [&["test"][..], &["test", "checks.wasm"]] {
        let tests = project.run(args);
        succeeds(&tests);
        assert_eq!(stdout(&tests).lines().last(), Some(summary), "{args:?}");
    }
    succeeds(&project.run(&["build", "--output", "component.wasm"]));
    let component = shape(&fs::read(project.0.join("component.wasm")).unwrap());
    assert!(!component.grows);
    assert_eq!(component.memory, fixed.memory);
    #[cfg(feature = "wasmtime")]
    for file in ["list.wasm", "component.wasm"] {
        let run = project.run(&["run", "--engine", "wasmtime", file]);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(100)\n");
    }
    project.set_build("allocator='fixed'\nfixed_heap_pages = 2");
    let larger = shape(&project.artifact("two.wasm"));
    assert_eq!(larger.memory, Some((pages + 1, Some(pages + 1))));
    assert!(!larger.grows);
    project.set_build("allocator='growable'");
    let growable = shape(&project.artifact("grow.wasm"));
    assert!(growable.grows);
    assert_eq!(growable.memory.unwrap().0 + 1, pages);
}

#[test]
fn fixed_heap_sizes_known_list_capacity_requests_without_growth() {
    let source = r#"
        const CAPACITY: u32 = 99_999 + 1;
        fn main() -> u32 {
            var first: List<u8> = List::with_capacity(CAPACITY);
            var second: List<u8> = List::with_capacity(CAPACITY);
            if first.capacity() >= CAPACITY && second.capacity() >= CAPACITY { 1 } else { 0 }
        }
    "#;
    let project = make_fixture("allocator='fixed'\nstack_size = 4096", source);
    let bytes = project.artifact("auto.wasm");
    let fixed = shape(&bytes);
    assert!(!fixed.grows);
    assert_eq!(fixed.memory, Some((5, Some(5))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(1)\n");

    project.set_build("allocator='fixed'\nstack_size = 4096\nfixed_heap_pages = 1");
    let explicit = project.run(&["run"]);
    assert!(!explicit.status.success(), "{explicit:?}");
    assert!(
        stderr(&explicit).contains("guest heap allocation failed"),
        "{explicit:?}"
    );
}

#[test]
fn fixed_heap_counts_constant_capacities_forwarded_by_direct_calls() {
    let source = r#"
        const SIZE: u32 = 20000;
        fn make(tag: u32, n: u32) -> List<u32> {
            let values: List<u32> = List::with_capacity(n);
            values
        }
        fn main() -> u32 {
            let queue: Queue<u32> = Queue::with_capacity(SIZE);
            let keys := IntSet::with_capacity(20_000u32);
            let a := make(0, 20000);
            let b := make(0, 0x4e20);
            assert(queue.capacity() >= SIZE);
            assert(keys.capacity() >= SIZE);
            assert(a.capacity() >= SIZE);
            assert(b.capacity() >= SIZE);
            42
        }
    "#;
    let project = make_fixture("allocator='fixed'\nstack_size=4096", source);
    let bytes = project.artifact("auto.wasm");
    let layout = shape(&bytes);
    assert!(!layout.grows);
    // Four 80,000-byte blocks plus headers fit in five heap pages.
    assert_eq!(layout.memory, Some((6, Some(6))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");
    project.set_build("allocator='fixed'\nstack_size=4096\nfixed_heap_pages=1");
    let refused = project.run(&["run"]);
    fails_with(&refused, "RE007");
}

#[test]
fn fixed_heap_counts_immutable_capacity_aliases_per_call() {
    let source = r#"
        fn make(n: u32) -> List<u32> {
            let size := n;
            let alias := size;
            List::with_capacity(alias)
        }
        fn forward(n: u32) -> List<u32> {
            let size := n;
            let alias := size;
            make(alias)
        }
        fn main() -> u32 {
            let size := 20000u32;
            let alias := size;
            let a: List<u32> = List::with_capacity(alias);
            let b: List<u32> = List::with_capacity(alias);
            let c := forward(20000);
            let d := forward(0x4e20);
            assert(a.capacity() >= 20000);
            assert(b.capacity() >= 20000);
            assert(c.capacity() >= 20000);
            assert(d.capacity() >= 20000);
            42
        }
    "#;
    let project = make_fixture("allocator='fixed'\nstack_size=4096", source);
    let bytes = project.artifact("auto.wasm");
    let layout = shape(&bytes);
    assert!(!layout.grows);
    assert_eq!(layout.memory, Some((6, Some(6))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");
}

#[test]
fn fixed_heap_does_not_infer_mutable_or_branch_dependent_aliases() {
    let source = r#"
        fn make(flag: bool) -> List<u32> {
            var size := 20000u32;
            if flag { size = 30000; }
            let alias := size;
            List::with_capacity(alias)
        }
        fn main() -> u32 {
            let values := make(true);
            values.capacity()
        }
    "#;
    let project = make_fixture("allocator='fixed'\nstack_size=4096", source);
    let bytes = project.artifact("auto.wasm");
    assert_eq!(shape(&bytes).memory, Some((2, Some(2))));
}

#[test]
fn fixed_heap_sizing_ignores_unreachable_capacity_constructors() {
    let source = r#"
        fn unused() -> u32 {
            let values: List<u8> = List::with_capacity(100_000);
            values.capacity()
        }
        fn main() -> u32 {
            let values: List<u8> = List::with_capacity(1);
            values.capacity()
        }
    "#;
    let project = make_fixture("allocator='fixed'\nstack_size = 4096", source);
    let bytes = project.artifact("auto.wasm");
    assert_eq!(shape(&bytes).memory, Some((2, Some(2))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(4)\n");
}

#[test]
fn fixed_heap_sizing_includes_allocator_rounding_and_headers() {
    let project = make_fixture(
        "allocator='fixed'\nstack_size = 4096",
        "fn main() -> u32 { let values: List<u32> = List::with_capacity(16382); values.capacity() }",
    );
    let bytes = project.artifact("auto.wasm");
    // The u32 stride makes the request 65,528 bytes. The allocator rounds it
    // to 65,536 and adds an 8-byte header, requiring two pool pages.
    assert_eq!(shape(&bytes).memory, Some((3, Some(3))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(16384)\n");
}

#[test]
fn fixed_heap_sizing_does_not_treat_fallible_calls_as_capacity_requests() {
    let project = make_fixture(
        "allocator='fixed'\nstack_size = 4096",
        "fn main() -> i32 { var values: List<u8> = []; let reserved := values.try_reserve(100000); let rejected := values.try_push(42); if !reserved && rejected.is_none() && values.len() == 1 { 0 } else { 1 } }",
    );
    let bytes = project.artifact("auto.wasm");
    assert_eq!(shape(&bytes).memory, Some((2, Some(2))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(0)\n");
}

#[test]
fn fixed_pool_exhaustion_traps_and_more_pages_allow_the_same_request() {
    let source = r#"fn main() -> u32 {
        var bytes: List<u8> = [];
        bytes.reserve(65536);
        bytes.push(1);
        bytes.len()
    }"#;
    let project = make_fixture("allocator='fixed'", source);
    // Beyond 64 KiB, large blocks use exact sizes. The 8-byte header
    // and payload exactly fill two pages. One extra byte must fail.
    let two = "allocator='fixed'\nfixed_heap_pages = 2";
    let fits = make_fixture(two, &source.replace("65536", "131064"));
    succeeds(&fits.run(&["run"]));
    let over = make_fixture(two, &source.replace("65536", "131065"));
    assert!(stderr(&over.run(&["run"])).contains("guest heap allocation failed"));
    // The block header also needs space.
    project.artifact("full.wasm");
    for args in [&["run"][..], &["run", "full.wasm"]] {
        let output = project.run(args);
        assert!(!output.status.success());
        assert!(
            stderr(&output).contains("guest heap allocation failed"),
            "{output:?}"
        );
    }
    for setting in [
        "allocator='fixed'\nfixed_heap_pages = 2",
        "allocator='growable'",
    ] {
        project.set_build(setting);
        let run = project.run(&["run"]);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: u32(1)\n");
    }
}

#[test]
fn fixed_pool_reuses_released_nested_lists() {
    let project = make_fixture(
        "allocator='fixed'",
        r#"
        fn batch() -> u32 {
            var outer: List<List<u8>> = [];
            var inner: List<u8> = [];
            inner.reserve(8192);
            inner.push(42);
            outer.push(inner);
            outer[0].len()
        }
        fn main() -> u32 {
            var count := 0u32;
            loop {
                if count == 200 { break; }
                count += batch();
            }
            count
        }
    "#,
    );
    let run = project.run(&["run"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: u32(200)\n");
}

#[test]
fn core_box_works_in_fixed_memory_and_legacy_imports_still_work() {
    for source in [
        "fn main() -> i32 { let value: Box<i32> = Box(42); unbox(value) }",
        "use alloc::Box; fn main() -> i32 { let value: Box<i32> = Box(42); unbox(value) }",
    ] {
        let project = make_fixture("allocator='fixed'", source);
        let run = project.run(&["run"]);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
        let bytes = project.artifact("box.wasm");
        let fixed = shape(&bytes);
        assert!(!fixed.grows);
        let (initial, maximum) = fixed.memory.expect("Box uses guest memory");
        assert_eq!(maximum, Some(initial));
    }
}

#[test]
fn core_box_recursive_cleanup_reuses_fixed_pool() {
    let source = r#"
        type Node [End(i32), Link(i32, Box<Node>)]
        fn build(depth: i32) -> Node {
            if depth == 0 { Node::End(0) } else { Node::Link(depth, Box(build(depth - 1))) }
        }
        fn total(node: Node) -> i32 {
            match node {
                End(value) => value,
                Link(value, next) => value + total(unbox(next)),
            }
        }
        fn main() -> i32 {
            var count := 0;
            var sum := 0;
            loop {
                if count == 1000 { break; }
                sum += total(build(10));
                count += 1;
            }
            sum
        }
    "#;
    let project = make_fixture("allocator='fixed'", source);
    let bytes = project.artifact("recursive-box.wasm");
    let fixed = shape(&bytes);
    assert!(!fixed.grows);
    let (initial, maximum) = fixed.memory.expect("recursive Box uses guest memory");
    assert_eq!(maximum, Some(initial));
    let run = project.run(&["run", "recursive-box.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(55000)\n");
}

#[test]
fn fixed_heap_sizes_a_large_box_payload_and_explicit_one_page_fails() {
    let source = "fn main() -> i32 { let first := Box([0u8; 40000]); let second := Box([0u8; 40000]); first[0] as i32 + second[0] as i32 + 42 }";
    let project = make_fixture("allocator='fixed'\nstack_size = 262144", source);
    let bytes = project.artifact("large-box.wasm");
    let fixed = shape(&bytes);
    assert!(!fixed.grows);
    let (initial, maximum) = fixed.memory.expect("Box uses guest memory");
    assert_eq!(maximum, Some(initial));
    let run = project.run(&["run", "large-box.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");

    project.set_build("allocator='fixed'\nstack_size = 262144\nfixed_heap_pages = 1");
    let failure = project.run(&["run"]);
    assert!(!failure.status.success(), "{failure:?}");
    assert!(
        stderr(&failure).contains("guest heap allocation failed"),
        "{failure:?}"
    );
}

#[test]
fn fixed_memory_string_heap_operations_run_without_memory_growth() {
    let source = r#"
        fn main() -> u32 {
            let joined := "ab".concat("cd");
            var pushed := "a";
            pushed.push_str("é");
            let sliced := match "AéB".slice(1, 3) { Some(text) => text, None => return 0 };
            let bytes: array<u8, 2> = [195, 169];
            let decoded := match bytes.to_utf8_string(2) { Ok(text) => text, Err(_) => return 0 };
            let count: u32 = joined.len();
            let formatted := "bytes={count}";
            joined.len() + pushed.len() + sliced.len() + decoded.len() + formatted.len()
        }
    "#;
    let project = make_fixture("allocator='fixed'\nfixed_heap_pages = 1", source);
    let bytes = project.artifact("fixed-strings.wasm");
    let fixed = shape(&bytes);
    assert!(
        !fixed.grows,
        "fixed String operations must not emit memory.grow"
    );
    let (initial, maximum) = fixed
        .memory
        .expect("String heap operations use guest memory");
    assert_eq!(maximum, Some(initial));
    let run = project.run(&["run", "fixed-strings.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(18)\n");
}

#[test]
fn fixed_memory_string_temporaries_release_and_reuse_pool_blocks() {
    let source = r#"
        fn main() -> u32 {
            var total: u32 = 0;
            loop _ in 0..500 {
                let joined := "abc".concat("dé");
                let sliced := match joined.slice(0, 6) { Some(text) => text, None => return 0 };
                total += sliced.len();
                let bytes: array<u8, 3> = [65, 195, 169];
                let decoded := match bytes.to_utf8_string(3) { Ok(text) => text, Err(_) => return 0 };
                total += decoded.len();
                var pushed := "a";
                pushed.push_str("😀");
                total += pushed.len();
            }
            total
        }
    "#;
    let project = make_fixture("allocator='fixed'\nfixed_heap_pages = 1", source);
    let bytes = project.artifact("reuse-strings.wasm");
    assert!(
        !shape(&bytes).grows,
        "fixed String operations must not emit memory.grow"
    );
    let run = project.run(&["run", "reuse-strings.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(7000)\n");
}

#[test]
fn fixed_memory_string_allocation_traps_when_pool_is_exhausted() {
    let suffix = "b".repeat(70_000);
    let source = format!("fn main() -> u32 {{ \"a\".concat(\"{suffix}\").len() }}");
    let project = make_fixture("allocator='fixed'\nfixed_heap_pages = 1", &source);
    let bytes = project.artifact("exhaust-string.wasm");
    assert!(
        !shape(&bytes).grows,
        "fixed String operations must not emit memory.grow"
    );
    let failure = project.run(&["run", "exhaust-string.wasm"]);
    assert!(!failure.status.success(), "{failure:?}");
    assert!(
        stderr(&failure).contains("guest heap allocation failed"),
        "{failure:?}"
    );
}

#[test]
fn fixed_heap_estimator_sizes_owned_closure_environments_once() {
    let source = "fn main() -> i32 { let payload: array<u8, 70000> = [65; 70000]; let read: fn() -> u8 = fn() -> u8 => payload[69999]; (read() as i32) - 65 + 42 }";
    let project = make_fixture("allocator='fixed'\nstack_size = 524288", source);
    let automatic = shape(&project.artifact("auto-closure.wasm"));
    assert!(
        !automatic.grows,
        "fixed closure builds must not emit memory.grow"
    );
    let (auto_initial, auto_maximum) = automatic
        .memory
        .expect("closure environment needs guest memory");
    assert_eq!(auto_maximum, Some(auto_initial));
    let auto_run = project.run(&["run", "auto-closure.wasm"]);
    succeeds(&auto_run);
    assert_eq!(stdout(&auto_run), "Result: i32(42)\n");

    project.set_build("allocator='fixed'\nstack_size = 524288\nfixed_heap_pages = 1");
    let one_page = shape(&project.artifact("one-page-closure.wasm"));
    assert!(
        !one_page.grows,
        "fixed closure builds must not emit memory.grow"
    );
    let (one_initial, one_maximum) = one_page
        .memory
        .expect("closure environment needs guest memory");
    assert_eq!(one_maximum, Some(one_initial));
    assert_eq!(
        auto_initial,
        one_initial + 1,
        "one closure environment needs two heap pages and must be counted once"
    );
    let refused = project.run(&["run", "one-page-closure.wasm"]);
    assert!(!refused.status.success(), "{refused:?}");
    assert!(
        stderr(&refused).contains("guest heap allocation failed"),
        "{refused:?}"
    );
}

const CORE_ONLY: &str = include_str!("fixtures/alloc_layer/core_only.mb");

struct Shape {
    instructions: usize,
    functions: u32,
    grows: bool,
    memory: Option<(u64, Option<u64>)>,
}

fn shape(bytes: &[u8]) -> Shape {
    let mut shape = Shape {
        instructions: 0,
        functions: 0,
        grows: false,
        memory: None,
    };
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        match payload.unwrap() {
            wasmparser::Payload::FunctionSection(section) => shape.functions = section.count(),
            wasmparser::Payload::MemorySection(section) => {
                let memory = section.into_iter().next().unwrap().unwrap();
                shape.memory = Some((memory.initial, memory.maximum));
            }
            wasmparser::Payload::CodeSectionEntry(body) => {
                for operator in body.get_operators_reader().unwrap() {
                    shape.instructions += 1;
                    shape.grows |=
                        matches!(operator.unwrap(), wasmparser::Operator::MemoryGrow { .. });
                }
            }
            _ => {}
        }
    }
    shape
}

#[test]
fn alloc_false_runs_a_core_only_program_without_an_allocator() {
    let project = make_fixture("allocator='fixed'", CORE_ONLY);
    succeeds(&project.run(&["check"]));
    let source = project.run(&["run"]);
    succeeds(&source);
    assert_eq!(stdout(&source), "Result: Ok(u32(23))\n");
    let artifact = project.artifact("core.wasm");
    let standalone = project.run(&["run", "core.wasm"]);
    succeeds(&standalone);
    assert_eq!(stdout(&standalone), stdout(&source));

    let core = shape(&artifact);
    assert!(!core.grows, "allocator='fixed' output must not grow memory");
    let (initial, maximum) = core.memory.expect("the program has a memory");
    assert_eq!(maximum, Some(initial), "memory must be fixed");

    // Apart from the allocator in the header, code is identical with an explicit `allocator='growable'` or
    // no setting (the allocator is only emitted when a heap operation is
    // reachable).
    project.set_build("allocator='growable'");
    let without_header = |bytes: &[u8]| {
        memobits_runtime::without_custom_section(bytes, memobits_package_abi::artifact::SECTION)
    };
    let growable = project.artifact("core.wasm");
    assert!(without_header(&growable) == without_header(&artifact));
    project.set_build("");
    assert!(project.artifact("core.wasm") == growable);
}

#[test]
fn allocator_functions_exist_only_when_the_program_allocates() {
    // Positive control: a concat program has the allocator, growth and a
    // growable memory, so the absence above is meaningful.
    let heap = make_fixture(
        "",
        "fn main() -> u32 ! Error { let joined := \"ab\".concat(\"cd\"); Ok(joined.len()) }",
    );
    let allocating = shape(&heap.artifact("heap.wasm"));
    let core = shape(&make_fixture("allocator='fixed'", CORE_ONLY).artifact("core.wasm"));
    assert!(allocating.grows);
    let (initial, maximum) = allocating.memory.unwrap();
    assert!(maximum.is_none_or(|maximum| maximum > initial));
    // Reserve, release and copy helpers are three extra functions.
    assert!(allocating.functions >= 3, "{}", allocating.functions);
    assert!(!core.grows);
}

#[test]
fn alloc_true_artifacts_do_not_depend_on_the_setting() {
    let source = format!("use alloc::List;\n{LIST_BODY}");
    let project = make_fixture("", &source);
    let default = project.artifact("a.wasm");
    project.set_build("allocator='growable'");
    assert!(project.artifact("a.wasm") == default);
}

#[test]
fn mb_test_works_in_both_modes() {
    let off = make_fixture("allocator='fixed'", CORE_ONLY);
    let report = off.run(&["test"]);
    succeeds(&report);
    assert!(
        stdout(&report).contains("test result: ok. 1 passed; 0 failed; 0 filtered out"),
        "{}",
        stdout(&report)
    );
    let on = make_fixture(
        "allocator='growable'",
        include_str!("fixtures/alloc_layer/allocation_enabled_tests.mb"),
    );
    let report = on.run(&["test"]);
    succeeds(&report);
    assert!(
        stdout(&report).contains("test result: ok. 2 passed; 0 failed; 0 filtered out"),
        "{}",
        stdout(&report)
    );
    // Heap-producing String methods use the bounded fixed pool when growth is off.
    let off_again = make_fixture(
        "allocator='fixed'\nfixed_heap_pages = 1",
        "fn main() -> i32 { 0 }
test fn concat_len() {
    let joined := \"ab\".concat(\"cd\");
    assert(joined.len() == 4);
}
test fn interpolation_len() {
    let value: i32 = 7;
    let rendered := \"n={value}\";
    assert(rendered.len() == 3);
}",
    );
    let report = off_again.run(&["test"]);
    succeeds(&report);
    assert!(
        stdout(&report).contains("test result: ok. 2 passed; 0 failed; 0 filtered out"),
        "{}",
        stdout(&report)
    );
    succeeds(&off_again.run(&["build", "--tests", "--output", "fixed-strings-tests.wasm"]));
    let test_bytes = fs::read(off_again.0.join("fixed-strings-tests.wasm")).unwrap();
    assert!(!shape(&test_bytes).grows);
    let artifact_report = off_again.run(&["test", "fixed-strings-tests.wasm"]);
    succeeds(&artifact_report);
    assert!(
        stdout(&artifact_report).contains("test result: ok. 2 passed; 0 failed; 0 filtered out"),
        "{}",
        stdout(&artifact_report)
    );
}

#[test]
fn a_bare_user_type_named_list_needs_no_import() {
    let project = make_fixture(
        "allocator='fixed'",
        "type List { count: u32 }
fn main() -> u32 ! Error { let items: List = List { count: 3 }; Ok(items.count) }",
    );
    let run = project.run(&["run"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: Ok(u32(3))\n");
}

#[test]
fn a_project_module_named_alloc_is_reserved() {
    let project = make_fixture("", "fn main() -> i32 { 1 }");
    fs::write(project.0.join("src/alloc.mb"), "pub fn x() -> i32 { 1 }").unwrap();
    fails_with(&project.run(&["check"]), "ME011");
}

#[test]
fn mixed_core_and_source_queues_explain_the_nominal_mismatch_both_ways() {
    let project = collections_consumer("memobits-mixed-queue-identities", "'api::Queue'");
    project.write(
        "src/main.mb",
        r#"use other::{make, take};
fn run() -> i32 {
    let from_source: Queue<i32> = make();
    let from_core: Queue<i32> = Queue::new();
    take(from_core);
    from_source.len() as i32
}"#,
    );
    project.write(
        "src/other.mb",
        r#"use containers;
use containers::Queue;
pub fn make() -> Queue<i32> { Queue::new() }
pub fn take(queue: Queue<i32>) {}"#,
    );
    let output = project.run(&["check"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        stderr.contains("expected Queue<i32>, found Queue<i32>"),
        "{stderr}"
    );
    assert!(stderr.contains("Core collections"), "{stderr}");
    assert!(stderr.contains("containers::api"), "{stderr}");
    assert!(
        stderr.matches("same displayed name").count() >= 2,
        "{stderr}"
    );
}

#[test]
fn library_collections_recover_rejected_values_in_one_page() {
    // Exercise the library implementations with a host-independent cap.
    // Fill the backing lists directly to avoid quadratic duplicate checks.
    let main = concat!(
        include_str!("fixtures/legacy-core/collections/src/api.mb"),
        r#"
fn main() -> i32 {
    map_rejection_keeps_the_value();
    map_rejection_returns_owned_text();
    queue_rejection_keeps_an_owner();
    set_rejection_differs_from_duplicate();
    42
}
fn map_rejection_keeps_the_value() {
    var m: IntMap<i32> = IntMap::new();
    assert(m.try_reserve(4096));
    let cap := m.entries.capacity();
    loop i in 0..cap {
        m.entries.push(MapEntry<i32> { key: i, value: 1 });
    }
    let result := m.try_put(cap, 42);
    match result { Some(v) => assert(v == 42), None => assert(false) }
    assert(m.len() == cap);
    let changed := m.try_put(0, 17);
    assert(changed.is_none());
    assert(m.get_or(0, 0) == 17);
}
fn map_rejection_returns_owned_text() {
    var map: IntMap<string> = IntMap::with_capacity(2048);
    assert(map.entries.capacity() >= 2048);
    let cap := map.entries.capacity();
    loop i in 0..cap {
        map.entries.push(MapEntry<string> { key: i, value: "old" });
    }
    let result := map.try_put(cap, "keep".concat(" me"));
    match result {
        Some(text) => assert(text.starts_with("keep me")),
        None => assert(false),
    }
    assert(map.len() == cap);
    loop i in 0..4096 {
        let changed := map.try_put(0, "new".concat("!"));
        assert(changed.is_none());
    }
    assert(map.entries[0].value.len() == 4);
}
fn queue_rejection_keeps_an_owner() {
    // 2730 twelve-byte descriptors fit in the previous 32 KiB block.
    var q: Queue<string> = Queue::with_capacity(2730);
    assert(q.items.capacity() >= 2730);
    let cap := q.items.capacity();
    loop i in 0..cap { q.enqueue("x"); }
    let result := q.try_enqueue("a".concat("bc"));
    match result { Some(v) => assert(v.len() == 3), None => assert(false) }
    assert(q.len() == cap);
}
fn set_rejection_differs_from_duplicate() {
    var s := IntSet::with_capacity(8192);
    assert(s.items.capacity() >= 8192);
    let cap := s.items.capacity();
    loop i in 0..cap { s.items.push(i); }
    let result := s.try_insert(cap);
    assert(result.is_none());
    match s.try_insert(0) { Some(added) => assert(!added), None => assert(false) }
    assert(s.len() == cap);
}
"#
    );
    let project = project_fixture(
        "memobits-library-collections",
        "[package]\nname='limited'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nfixed_heap_pages=1\n",
        &[("main", main)],
    );
    let bytes = project.artifact("collections.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "collections.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

fn native_collections(build: &str) -> Fixture {
    project_fixture(
        "memobits-native-collections",
        &format!("[package]\nname='app'\n[host.cli]\nentry='main::run'\n{build}"),
        &[],
    )
}

fn collections_consumer(name: &str, imports: &str) -> Fixture {
    collections_with_build(name, imports, "allocator='fixed'\nfixed_heap_pages=1")
}

fn collections_with_build(name: &str, imports: &str, build: &str) -> Fixture {
    let project = Fixture::new(name);
    project.write(
        "lib/project.toml",
        include_str!("fixtures/legacy-core/collections/project.toml"),
    );
    project.write(
        "lib/src/api.mb",
        include_str!("fixtures/legacy-core/collections/src/api.mb"),
    );
    project.write(
        "project.toml",
        format!(
            "[package]\nname='app'\n[host.cli]\nentry='main::run'\n{build}\n\
         [dependencies.containers]\ntype='source'\npath='lib'\nimport=[{imports}]\n"
        ),
    );
    project
}

#[test]
fn source_dependency_exposes_queue_methods_and_keeps_storage_private() {
    let project = collections_consumer("memobits-source-queue", "'api::Queue'");
    let source = r#"use containers;
        use containers::Queue;
        fn run() -> i32 {
            var queue: Queue<i32> = Queue::with_capacity(1);
            queue.enqueue(42);
            match queue.dequeue() { Some(value) => value, None => 0 }
        }"#;
    project.write("src/main.mb", source);
    let bytes = project.artifact("queue.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "queue.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
    project.write(
        "src/main.mb",
        source.replace("queue.enqueue", "queue.items.push"),
    );
    fails_with(&project.run(&["check"]), "TE025");
}

#[test]
fn source_dependency_exports_string_key_collections() {
    let project = collections_consumer(
        "memobits-source-string-collections",
        "'api::Map','api::Set'",
    );
    project.write(
        "src/main.mb",
        r#"use containers;
use containers::{Map, Set};
fn run() -> i32 {
    var map: Map<string, i32> = Map::new();
    let replaced := map.try_put("é".concat(""), 42);
    var set: Set<string> = Set::new();
    let added := set.insert("🌍".concat(""));
    if replaced.is_none() && added && map.get_or("é".borrow(), 0) == 42 && set.contains("🌍".borrow()) { 42 } else { 0 }
}"#,
    );
    let bytes = project.artifact("string-collections-dependency.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "string-collections-dependency.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn key_map_returns_both_owned_values_when_fixed_pool_growth_is_refused() {
    check_map_refusal(
        "memobits-source-key-map-refusal",
        "'api::KeyIdentity','api::KeyMap'",
        KEY_MAP_PRESSURE,
    );
}

#[test]
fn equality_keys_return_both_owners_on_refusal() {
    let source = KEY_MAP_PRESSURE.replace("KeyIdentity", "KeyEquality").replace("KeyMap", "EqMap")
        .replace("fn key_id(borrow self) -> u32 { self.id }", "type Other = Self; fn key_eq(borrow self, other: borrow User) -> bool { self.id == other.id }");
    check_map_refusal(
        "memobits-equality-refusal",
        "'api::KeyEquality','api::EqMap'",
        &source,
    );
}

const KEY_MAP_PRESSURE: &str = r#"use containers;
use containers::{KeyIdentity, KeyMap};

type User { id: u32, name: string }
extend User of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}

fn pressure(
    n: u32,
    map: share KeyMap<User, string>,
    key: User,
    value: string,
) -> (User, string)? {
    if n == 0 {
        map.try_put(key, value)
    } else {
        var block: List<u8> = [];
        block.try_reserve(n);
        let before := block.capacity();
        let result := pressure(n / 2, map.share(), key, value);
        assert(before == block.capacity());
        result
    }
}

fn run() -> i32 {
    var users: KeyMap<User, string> = KeyMap::with_capacity(8);
    loop i in 0..8 {
        let user := User { id: i as u32, name: "kept".concat("") };
        users.put(user, "old".concat(""));
    }
    loop i in 0..4096 {
        let replacement := User { id: 0, name: "replacement".concat("") };
        let result := users.try_put(replacement, "updated".concat(""));
        assert(result.is_none());
    }

    let extra := User { id: 99, name: "retry".concat("") };
    let rejected := pressure(32768, users.share(), extra, "value".concat(""));
    assert(users.len() == 8);
    let retry := users.try_insert_entry(rejected);
    assert(retry.is_none());
    let empty: (User, string)? = None;
    assert(users.try_insert_entry(empty).is_none());
    let duplicate := User { id: 99, name: "incoming".concat("") };
    let other := "other".concat("");
    let pending: (User, string)? = Some((duplicate, other));
    match users.try_insert_entry(pending) {
        Some(pair) => {
            assert(pair.0.name.starts_with("incoming"));
            assert(pair.1.starts_with("other"));
        },
        None => assert(false),
    }
    assert(users.len() == 9);

    let query := User { id: 99, name: "query".concat("") };
    assert(users.contains(query.borrow()));
    match users.take(query.borrow()) {
        Some(entry) => {
            assert(entry.0.id == 99 && entry.0.name.starts_with("retry"));
            assert(entry.1.starts_with("value"));
        },
        None => assert(false),
    }

    let original := User { id: 0, name: "lookup".concat("") };
    match users.take(original.borrow()) {
        Some(entry) => {
            assert(entry.0.name.starts_with("kept"));
            assert(entry.1.starts_with("updated"));
        },
        None => assert(false),
    }
    assert(original.name.starts_with("lookup"));
    42
}"#;

fn check_map_refusal(name: &str, imports: &str, source: &str) {
    let project = collections_consumer(name, imports);
    project.write("src/main.mb", source);
    assert_map_refusal(&project);
    let (_, body) = source.split_once("\n\n").unwrap();
    let embedded = make_fixture(
        "allocator='fixed'\nfixed_heap_pages=1",
        &body.replace("fn run()", "fn main()"),
    );
    assert_map_refusal(&embedded);
}

fn assert_map_refusal(project: &Fixture) {
    let bytes = project.artifact("key-map-refusal.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "key-map-refusal.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn key_map_reads_lend_values_without_removal_under_a_fixed_pool() {
    let project = collections_consumer(
        "memobits-source-key-map-read",
        "'api::KeyIdentity','api::KeyMap'",
    );
    let header = r#"use containers;
use containers::{KeyIdentity, KeyMap};

type User { id: u32, name: string }
extend User of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}
fn text_len(value: borrow string) -> u32 { value.len() }
"#;
    project.write(
        "src/main.mb",
        format!(
            r#"{header}
fn run() -> i32 {{
    var names: KeyMap<User, string> = KeyMap::with_capacity(2);
    let first := User {{ id: 4294967295, name: "kept".concat("") }};
    assert(names.try_put(first, "value".concat("")).is_none());
    var counts: KeyMap<User, i32> = KeyMap::with_capacity(2);
    let zero := User {{ id: 0, name: "zero".concat("") }};
    assert(counts.try_put(zero, -1).is_none());
    let capacity := names.capacity();
    let query := User {{ id: 4294967295, name: "query".concat("") }};
    let count_query := User {{ id: 0, name: "query".concat("") }};
    var total: u32 = 0;
    loop i in 0..4096 {{
        match names.read(query.borrow(), text_len) {{
            Some(length) => {{ total = total + length; }},
            None => assert(false),
        }}
        match counts.read(count_query.borrow(), fn(value) => value.copy()) {{
            Some(value) => assert(value == -1),
            None => assert(false),
        }}
    }}
    assert(total == 4096 * 5);
    assert(names.len() == 1 && names.capacity() == capacity);
    let missing := User {{ id: 1, name: "missing".concat("") }};
    assert(names.read(missing.borrow(), text_len).is_none());
    match names.take(query.borrow()) {{
        Some(entry) => {{
            assert(entry.0.name.starts_with("kept"));
            assert(entry.1.starts_with("value"));
        }},
        None => assert(false),
    }}
    assert(names.read(query.borrow(), text_len).is_none());
    42
}}"#
        ),
    );
    let bytes = project.artifact("key-map-read.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "key-map-read.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }

    // The loan cannot escape, overlap a mutation, or copy an owned value.
    for (body, code) in [
        ("let r := names.read(query.borrow(), fn(value) => value);", "TE017"),
        ("let r := names.read(query.borrow(), fn(value) => value.copy());", "TE017"),
        (
            "let r := names.read(query.borrow(), fn(value) => { names.remove(query.borrow()); 0 });",
            "TE017",
        ),
        (
            "var seen: u32 = 0; let r := names.read(query.borrow(), fn(value) => { seen = value.len(); 0 });",
            "TE017",
        ),
    ] {
        project.write(
            "src/main.mb",
            format!(
                "{header}\nfn run() -> i32 {{\n\
                 var names: KeyMap<User, string> = KeyMap::new();\n\
                 let query := User {{ id: 1, name: \"q\".concat(\"\") }};\n\
                 {body}\n0\n}}"
            ),
        );
        fails_with(&project.run(&["check"]), code);
    }
}

#[test]
fn core_collections_are_available_without_a_manifest_dependency() {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages = 1",
        r#"type Sample [Empty, Full(IntSet)]
fn count(items: borrow IntSet) -> u32 { items.len() }
fn main() -> i32 {
    var queue: Queue<i32> = Queue::with_capacity(1);
    queue.enqueue(41);
    var set: IntSet = IntSet::new();
    set.insert(1);
    let sample := Sample::Full(set);
    var map: IntMap<i32> = IntMap::new();
    map.put(1, 42);
    let sample_count := match sample { Empty => 0, Full(items) => count(items.borrow()) };
    if sample_count == 1 && map.get_or(1, 0) == 42 {
        match queue.dequeue() { Some(value) => value + 1, None => 0 }
    } else { 0 }
}"#,
    );
    let bytes = project.artifact("core-collections.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "core-collections.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn optional_projection_releases_temporary_parent_on_both_edges() {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages = 1",
        r#"type Size { width: i32 }
type Panel { size: Size?, label: string } extend {
    fn take(self) -> i32 {
        let label := self.label;
        (self.size?.width ?? 0) + label.len() as i32
    }
}
fn panel(present: bool) -> Panel {
    let size: Size? = if present { Some(Size { width: 42 }) } else { None };
    Panel { size: size, label: "temporary".concat(" panel") }
}
fn width(p: borrow Panel) -> i32 { p.size?.width ?? 0 }
fn main() -> i32 {
    let kept := panel(true);
    loop i in 0..4096 {
        assert((panel(true).size?.width ?? 0) == 42);
        assert(panel(false).size?.width.is_none());
    }
    assert(panel(true).take() == 57);
    assert(kept.label.len() == 15);
    width(kept.borrow())
}"#,
    );
    let bytes = project.artifact("optional-projection.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "optional-projection.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn outcome_predicates_release_owned_temporary_receivers_once() {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages = 1",
        r#"fn item(value: string) -> string? { Some(value) }
fn main() -> i32 {
    var map: Map<string, i32> = Map::with_capacity(1);
    loop index in 0..128 {
        let key := "a".concat("");
        assert(map.try_put(key, index as i32).is_none());
    }
    loop index in 0..8192 {
        let key := "some".concat(" text");
        assert(item(key).is_some());
    }
    if map.get_or("a".borrow(), -1) == 127 { 42 } else { 0 }
}"#,
    );
    let bytes = project.artifact("outcome-predicate-temporaries.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "outcome-predicate-temporaries.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn signed_key_collections_preserve_refusals_in_a_fixed_pool() {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages = 1",
        r#"fn fill(n: u32, map: share Map<i32, i32>, set: share Set<i32>) -> bool {
    if n == 0 {
        let rejected := map.try_put(-999, 42);
        let refused := set.try_insert(-999);
        let replacement := map.try_put(-1, 42);
        let duplicate := set.try_insert(-1);
        let correct := match rejected { Some(value) => value == 42, None => false };
        let unchanged := match duplicate { Some(value) => !value, None => false };
        correct && unchanged && replacement.is_none() && refused.is_none()
    } else {
        var block: List<u8> = [];
        block.try_reserve(n);
        let before := block.capacity();
        let success := fill(n / 2, map.share(), set.share());
        assert(before == block.capacity());
        success
    }
}

fn main() -> i32 {
    var map := Map::with_capacity_i32(8);
    var set := Set::with_capacity_i32(8);
    loop i in 0..8 {
        let key := -1 - (i as i32);
        map.put(key, 0);
        assert(set.insert(key));
    }
    assert(fill(32768, map.share(), set.share()));
    assert(map.len() == 8 && set.len() == 8);
    assert(!set.contains(-999) && !map.contains(-999));
    assert(set.insert(-999));
    map.put(-999, 1);
    map.get_or(-1, 0)
}"#,
    );
    let bytes = project.artifact("signed-key-refusal.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "signed-key-refusal.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn string_key_collections_return_owned_keys_after_fixed_pool_refusal() {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages = 1",
        r#"fn refuse_growth(
    size: u32,
    map: share Map<string, i32>,
    set: share Set<string>,
    map_key: string,
    set_value: string,
) -> (string?, (bool, string?)) {
    if size == 0 {
        (map.try_put(map_key, 99), set.try_insert(set_value))
    } else {
        var block: List<u8> = [];
        block.try_reserve(size);
        let capacity := block.capacity();
        let result := refuse_growth(size / 2, map.share(), set.share(), map_key, set_value);
        assert(block.capacity() == capacity);
        result
    }
}

fn main() -> i32 {
    var map: Map<string, i32> = Map::with_capacity(8);
    var set: Set<string> = Set::with_capacity(8);
    loop index in 0..8 {
        let map_key := "map{index}";
        map.put(map_key, index as i32);
        let set_value := "set{index}";
        assert(set.insert(set_value));
    }
    loop index in 0..64 {
        let same_key := "map0".concat("");
        let replacement := map.try_put(same_key, index as i32);
        assert(replacement.is_none());
        let duplicate := "set0".concat("");
        let (inserted, rejected) := set.try_insert(duplicate);
        assert(!inserted);
        assert(rejected.is_none());
    }
    let (map_result, set_result) := refuse_growth(
        32768, map.share(), set.share(), "map rejected".concat(""), "set rejected".concat("")
    );
    let map_key := match map_result {
        Some(key) => key,
        None => { assert(false); "" },
    };
    let (inserted, set_value) := set_result;
    assert(!inserted);
    let set_value := match set_value {
        Some(value) => value,
        None => { assert(false); "" },
    };
    assert(map.len() == 8);
    assert(set.len() == 8);
    assert(map.get_or("map0".borrow(), -1) == 63);
    assert(set.contains("set0".borrow()));
    let map_retry := map.try_put(map_key, 99);
    assert(map_retry.is_none());
    let (retried, returned) := set.try_insert(set_value);
    assert(retried);
    assert(returned.is_none());
    assert(map.get_or("map rejected".borrow(), -1) == 99);
    assert(set.contains("set rejected".borrow()));
    42
}"#,
    );
    let bytes = project.artifact("string-collections.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "string-collections.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn a_user_queue_type_shadows_the_implicit_collection() {
    let project = make_fixture(
        "",
        "type Queue { value: i32 }\nfn main() -> i32 { let queue: Queue = Queue { value: 42 }; queue.value }",
    );
    let run = project.run(&["run"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");
}

#[test]
fn a_user_core_collections_module_remains_importable() {
    let project = make_fixture(
        "",
        "use core::collections::answer;\nfn main() -> i32 { answer() }",
    );
    project.write("src/core/collections.mb", "pub fn answer() -> i32 { 42 }");
    let run = project.run(&["run"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");
}

#[test]
fn an_unused_collection_spelling_does_not_change_name_resolution() {
    let project = make_fixture("", "fn main() -> i32 { let Queue := 42; Queue }");
    let run = project.run(&["run"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");
}

#[test]
fn public_collections_recover_after_fixed_pool_refusal() {
    let project = collections_consumer(
        "memobits-source-collections",
        "'api::Queue','api::IntSet','api::IntMap'",
    );
    let body = r#"
        fn under_pressure(q: share Queue<string>, s: share IntSet, m: share IntMap<string>) {
            // Six live blocks occupy 63 KiB. The three collections already
            // hold 256 bytes each, leaving less than one growth request.
            let a: List<u8> = List::with_capacity(32768);
            let b: List<u8> = List::with_capacity(16384);
            let c: List<u8> = List::with_capacity(8192);
            let d: List<u8> = List::with_capacity(4096);
            let e: List<u8> = List::with_capacity(2048);
            let f: List<u8> = List::with_capacity(1024);
            let qlen := q.len();
            let slen := s.len();
            let mlen := m.len();
            let queued := q.try_enqueue("queue".concat(" retry"));
            let mapped := m.try_put(mlen, "map".concat(" retry"));
            assert(s.try_insert(slen).is_none());
            assert(q.len() == qlen);
            assert(m.len() == mlen);
            assert(s.len() == slen);
            assert(s.contains(0));
            assert(!s.contains(slen));
            match q.dequeue() { Some(v) => assert(v.starts_with("first")), None => assert(false) }
            match queued {
                Some(v) => {
                    assert(v.starts_with("queue retry"));
                    let retry := q.try_enqueue(v);
                    assert(retry.is_none());
                },
                None => assert(false),
            }
            assert(m.remove(0));
            match mapped {
                Some(v) => {
                    assert(v.starts_with("map retry"));
                    let retry := m.try_put(mlen, v);
                    assert(retry.is_none());
                },
                None => assert(false),
            }
            assert(s.remove(0));
            match s.try_insert(slen) { Some(added) => assert(added), None => assert(false) }
            assert(s.contains(slen));
            assert(a.capacity() + b.capacity() + c.capacity() + d.capacity() + e.capacity() + f.capacity() == 64512);
        }

        fn run() -> i32 {
            var q: Queue<string> = Queue::with_capacity(16);
            var s := IntSet::with_capacity(64);
            var m: IntMap<string> = IntMap::with_capacity(16);
            let qc := q.capacity();
            let sc := s.capacity();
            let mc := m.capacity();
            q.enqueue("first");
            loop i in 1..qc { q.enqueue("next"); }
            loop i in 0..sc { assert(s.insert(i)); }
            loop i in 0..mc { m.put(i, "old"); }
            under_pressure(q.share(), s.share(), m.share());
            assert(q.try_reserve(1));
            assert(s.try_reserve(1));
            assert(m.try_reserve(1));
            assert(q.capacity() > qc);
            assert(s.capacity() > sc);
            assert(m.capacity() > mc);
            loop i in 1..qc {
                match q.dequeue() { Some(v) => assert(v.starts_with("next")), None => assert(false) }
            }
            match q.dequeue() { Some(v) => assert(v.starts_with("queue retry")), None => assert(false) }
            assert(m.remove(mc));
            assert(s.contains(sc));
            42
        }"#;
    let native = native_collections("allocator='fixed'\nfixed_heap_pages=1");
    native.write("src/main.mb", body);
    project.write(
        "src/main.mb",
        format!("use containers; use containers::{{Queue, IntSet, IntMap}};\n{body}"),
    );
    for project in [native, project] {
        let bytes = project.artifact("collections.wasm");
        assert!(!shape(&bytes).grows);
        for args in [
            &["run"][..],
            &["run", "collections.wasm"],
            #[cfg(feature = "wasmtime")]
            &["run", "--engine", "wasmtime", "collections.wasm"],
        ] {
            let run = project.run(args);
            succeeds(&run);
            assert_eq!(stdout(&run), "Result: i32(42)\n");
        }
    }
}

#[test]
fn public_collections_handle_host_growth_limits() {
    let project = collections_with_build(
        "memobits-source-collections-growth",
        "'api::Queue','api::IntSet','api::IntMap'",
        "allocator='growable'\nstack_size=10240",
    );
    let body = r#"
        fn run() -> i32 {
            // Keep 40 KiB live beside the 10 KiB stack. After filling all
            // three collections, even the smallest growth needs another page.
            let a: List<u8> = List::with_capacity(32768);
            let b: List<u8> = List::with_capacity(8192);
            var q: Queue<string> = Queue::with_capacity(256);
            var s := IntSet::with_capacity(1024);
            var m: IntMap<string> = IntMap::with_capacity(256);
            let qc := q.capacity();
            let sc := s.capacity();
            let mc := m.capacity();
            loop i in 0..qc { q.enqueue("old"); }
            loop i in 0..sc { assert(s.insert(i)); }
            loop i in 0..mc { m.put(i, "old"); }

            let queued := q.try_enqueue("queue".concat(" value"));
            let inserted := s.try_insert(sc);
            let mapped := m.try_put(mc, "map".concat(" value"));
            assert(a.capacity() + b.capacity() == 40960);
            assert(s.contains(0));
            match queued {
                Some(text) => {
                    assert(text.starts_with("queue value"));
                    assert(q.len() == qc);
                    assert(q.capacity() == qc);
                    assert(s.len() == sc);
                    assert(s.capacity() == sc);
                    assert(inserted.is_none());
                    assert(!s.contains(sc));
                    assert(m.len() == mc);
                    assert(m.capacity() == mc);
                    match mapped {
                        Some(value) => assert(value.starts_with("map value")),
                        None => assert(false),
                    }
                    assert(m.remove(0));
                    match q.dequeue() { Some(v) => assert(v.starts_with("old")), None => assert(false) }
                    1
                },
                None => {
                    assert(q.len() == qc + 1);
                    assert(s.len() == sc + 1);
                    match inserted { Some(added) => assert(added), None => assert(false) }
                    assert(s.contains(sc));
                    assert(mapped.is_none());
                    assert(m.len() == mc + 1);
                    assert(m.remove(mc));
                    loop i in 0..qc {
                        match q.dequeue() { Some(v) => assert(v.starts_with("old")), None => assert(false) }
                    }
                    match q.dequeue() { Some(v) => assert(v.starts_with("queue value")), None => assert(false) }
                    2
                },
            }
        }"#;
    let native = native_collections("allocator='growable'\nstack_size=10240");
    native.write("src/main.mb", body);
    project.write(
        "src/main.mb",
        format!("use containers; use containers::{{Queue, IntSet, IntMap}};\n{body}"),
    );
    for project in [native, project] {
        let bytes = project.artifact("growable.wasm");
        let layout = shape(&bytes);
        assert!(layout.grows);
        assert_eq!(layout.memory.unwrap().0, 1);
        let engine = wasmtime::Engine::default();
        let module = wasmtime::Module::new(&engine, &bytes).unwrap();
        let interpreter = wasmi::Engine::default();
        let interpreted = wasmi::Module::new(&interpreter, &bytes).unwrap();
        for (pages, expected) in [(1, 1), (2, 2)] {
            let limit = pages * 65_536;
            let limits = wasmtime::StoreLimitsBuilder::new()
                .memory_size(limit)
                .build();
            let mut store = wasmtime::Store::new(&engine, limits);
            store.limiter(|limits| limits);
            let instance = wasmtime::Instance::new(&mut store, &module, &[]).unwrap();
            let run = instance
                .get_typed_func::<(), i32>(&mut store, "main")
                .unwrap();

            let limits = wasmi::StoreLimitsBuilder::new().memory_size(limit).build();
            let mut interpreted_store = wasmi::Store::new(&interpreter, limits);
            interpreted_store.limiter(|limits| limits);
            let interpreted_instance = wasmi::Linker::new(&interpreter)
                .instantiate_and_start(&mut interpreted_store, &interpreted)
                .unwrap();
            let interpret = interpreted_instance
                .get_typed_func::<(), i32>(&interpreted_store, "main")
                .unwrap();

            for i in 0..4 {
                let native = run.call(&mut store, ()).unwrap_or_else(|error| {
                    panic!("Wasmtime, {pages} page(s), call {i}: {error:?}")
                });
                let guest = interpret
                    .call(&mut interpreted_store, ())
                    .unwrap_or_else(|error| panic!("Wasmi, {pages} page(s), call {i}: {error:?}"));
                assert_eq!(
                    (native, guest),
                    (expected, expected),
                    "(Wasmtime, Wasmi), {pages} page(s), call {i}"
                );
            }
        }
    }
}

#[test]
fn key_map_updates_are_exclusive_and_release_the_map_after_the_call() {
    let project = collections_consumer(
        "memobits-source-key-map-update",
        "'api::KeyIdentity','api::KeyMap'",
    );
    check_key_updates(
        project,
        "use containers; use containers::{KeyIdentity, KeyMap};",
    );
    let native = native_collections("allocator='fixed'\nfixed_heap_pages=1");
    check_key_updates(native, "");
}

fn check_key_updates(project: Fixture, imports: &str) {
    let header = format!(
        "{imports}\n{}",
        r#"type User { id: u32, name: string }
extend User of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}
fn increment(value: share i32) -> i32 {
    value += 1;
    return value.copy();
}
fn append(value: share string) -> u32 {
    value.push_str("!");
    value.len()
}
"#
    );
    project.write(
        "src/main.mb",
        format!(
            r#"{header}
fn run() -> i32 {{
    var counts: KeyMap<User, i32> = KeyMap::with_capacity(2);
    let query := User {{ id: 1, name: "query" }};
    let miss := User {{ id: 2, name: "miss" }};
    counts.put(User {{ id: 1, name: "first" }}, 0);
    let cap := counts.capacity();
    loop i in 0..4096 {{
        assert((counts.update(query.borrow(), increment) ?? 0) == i + 1);
    }}
    assert(counts.update(miss.borrow(), fn(v) => {{ assert(false); 0 }}).is_none());
    assert(counts.len() == 1);
    assert(counts.capacity() == cap);
    assert((counts.read(query.borrow(), fn(v) => v.copy()) ?? 0) == 4096);
    assert(counts.remove(query.borrow()));
    var names: KeyMap<User, string> = KeyMap::new();
    names.put(User {{ id: 1, name: "original" }}, "ok".concat(""));
    assert((names.update(query.borrow(), append) ?? 0) == 3);
    let suffix := "?";
    let length := names.update(query.borrow(), fn(v) => {{ v.push_str(suffix); v.len() }});
    assert((length ?? 0) == 4);
    match names.take(query.borrow()) {{
        Some(entry) => {{
            assert(entry.0.name.starts_with("original"));
            assert(entry.1.starts_with("ok!?"));
        }},
        None => assert(false),
    }}
    42
}}"#
        ),
    );
    let bytes = project.artifact("key-map-update.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "key-map-update.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
    for body in [
        "v.view(0, 1)",
        "Some(v.view(0, 1))",
        "[v.view(0, 1)]",
        "({ view: v.view(0, 1) })",
    ] {
        project.write(
            "src/main.mb",
            format!(
                r#"{header}
fn run() -> i32 {{
    var names: KeyMap<User, string> = KeyMap::new();
    let query := User {{ id: 1, name: "lookup" }};
    let result := names.update(query.borrow(), fn(v) => {body});
    42
}}"#
            ),
        );
        fails_with(&project.run(&["check"]), "TE017");
    }
    project.write(
        "src/main.mb",
        format!(
            r#"{header}
fn rejected(counts: borrow KeyMap<User, i32>, query: borrow User) -> i32 {{
    counts.update(query, increment) ?? 0
}}
fn run() -> i32 {{ 42 }}"#
        ),
    );
    fails_with(&project.run(&["check"]), "TE017");
    for (writer, code) in [
        ("fn(v) => v", "TE017"),
        ("fn(v) => ({ x: v })", "TE017"),
        ("fn(v) => { v += 1; }", "TE017"),
        ("fn(v) => counts.len()", "BE005"),
        ("fn(v) => { counts.remove(query.borrow()); 0 }", "TE017"),
        (
            "fn(v) => { counts.put(User { id: 3, name: \"new\" }, 7); 0 }",
            "TE017",
        ),
        (
            "fn(v) => { counts.put(User { id: 1, name: \"replacement\" }, 7); 0 }",
            "TE017",
        ),
    ] {
        project.write(
            "src/main.mb",
            format!(
                r#"{header}
fn run() -> i32 {{
    var counts: KeyMap<User, i32> = KeyMap::new();
    let query := User {{ id: 1, name: "lookup" }};
    let result := counts.update(query.borrow(), {writer});
    42
}}"#
            ),
        );
        fails_with(&project.run(&["check"]), code);
    }
}

#[test]
fn equality_keys_distinguish_high_bits_and_retain_the_original_owner() {
    let project = collections_consumer(
        "memobits-equality-keys",
        "'api::KeyEquality','api::EqSet','api::EqMap'",
    );
    project.write(
        "src/main.mb",
        r#"use containers;
use containers::{KeyEquality, EqSet, EqMap};

type Key { value: u64, label: string }
extend Key of KeyEquality {
    type Other = Self;
    fn key_eq(borrow self, other: borrow Key) -> bool { self.value == other.value }
}
fn make(n: u64) -> Key { Key { value: n, label: "stored" } }
fn run() -> i32 {
    let query := Key { value: 42, label: "different" };
    let high := make(4294967338);
    var keys: EqSet<Key> = EqSet::new();
    assert(keys.insert(make(42)));
    loop i in 0..4096 {
        let duplicate := Key { value: 42, label: "duplicate".concat("") };
        let (inserted, rejected) := keys.try_insert(duplicate);
        assert(!inserted);
        assert(rejected.is_none());
    }
    assert(keys.len() == 1);
    assert(keys.contains(query.borrow()));
    assert(!keys.contains(high.borrow()));
    assert(keys.remove(query.borrow()));
    var m: EqMap<Key, i32> = EqMap::new();
    m.put(make(42), 20);
    assert(m.try_put(Key { value: 42, label: "second" }, 41).is_none());
    assert(m.len() == 1);
    assert((m.update(query.borrow(), fn(v) => { v += 1; v.copy() }) ?? 0) == 42);
    assert((m.read(query.borrow(), fn(v) => v.copy()) ?? 0) == 42);
    assert(!m.contains(high.borrow()));
    match m.take(query.borrow()) {
        Some(pair) => { assert(pair.0.label.starts_with("stored")); pair.1 }
        None => 0,
    }
}"#,
    );
    let bytes = project.artifact("equality.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "equality.wasm"]] {
        let result = project.run(args);
        succeeds(&result);
        assert_eq!(stdout(&result), "Result: i32(42)\n");
    }
}

#[test]
fn equality_keys_require_the_same_key_type_and_an_explicit_contract() {
    let project = collections_consumer(
        "memobits-equality-bounds",
        "'api::KeyEquality','api::EqSet'",
    );
    for (implementation, code) in [
        ("extend Key of PartialEq { type Rhs = Self; fn eq(borrow self, rhs: Key) -> bool { self.n == rhs.n } }", "TE007"),
        ("extend Key of KeyEquality { type Other = i32; fn key_eq(borrow self, other: borrow i32) -> bool { self.n == other } }", "TE002"),
    ] {
        project.write("src/main.mb", r#"use core::ops::PartialEq;
use containers;
use containers::{KeyEquality, EqSet};
type Key { n: i32 }
IMPL
fn run() -> i32 {
    var keys: EqSet<Key> = EqSet::new();
    keys.insert(Key { n: 1 });
    42
}"#.replace("IMPL", implementation));
        fails_with(&project.run(&["check"]), code);
    }
}

#[test]
fn collection_visits_lend_records_once_and_release_them_on_stop() {
    let project = collections_consumer(
        "memobits-visits",
        "'api::KeyIdentity','api::KeySet','api::KeyMap','api::KeyEquality','api::EqMap','api::EqSet'",
    );
    project.write(
        "src/main.mb",
        r#"use containers;
use containers::{KeyEquality, EqMap, EqSet, KeyIdentity, KeyMap, KeySet};

type Key { id: u32, name: string }
extend Key of KeyEquality {
    type Other = Self;
    fn key_eq(borrow self, other: borrow Key) -> bool { self.id == other.id }
}
extend Key of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}
fn key(n: u32) -> Key {
    let k := Key { id: n, name: "key".concat("") };
    k
}
type Value { text: string }
fn stop(map: borrow EqMap<Key, Value>) -> u32 {
    var count: u32 = 0;
    if !map.visit(fn(k, v) => {
        let temp := v.text.concat("!");
        assert(temp.len() == 4);
        count += k.id;
        false
    }) { return count; }
    0
}
fn run() -> i32 {
    var map: EqMap<Key, Value> = EqMap::new();
    assert(map.visit(fn(k, v) => false));
    let a := Value { text: "one".concat("") };
    let b := Value { text: "two".concat("") };
    map.put(key(1), a);
    map.put(key(2), b);
    let query := key(1);
    loop i in 0..4096 {
        assert(stop(map.borrow()) == 1);
    }
    assert((map.read(query.borrow(), fn(v) => v.text.len()) ?? 0) == 3);
    assert((map.update(query.borrow(), fn(v) => { v.text = "longer"; 42 }) ?? 0) == 42);
    assert((map.read(query.borrow(), fn(v) => v.text.len()) ?? 0) == 6);
    assert(map.remove(query.borrow()));
    var counts: KeyMap<Key, i32> = KeyMap::new();
    var ids: KeySet<Key> = KeySet::new();
    var keys: EqSet<Key> = EqSet::new();
    loop i in 1u32..4u32 {
        counts.put(key(i), i as i32);
        ids.insert(key(i));
        keys.insert(key(i));
        keys.insert(key(i));
    }
    var total: u32 = 0;
    assert(counts.visit(fn(k, v) => { total = total * 10 + k.id * (v.copy() as u32); true }));
    assert(total == 149);
    total = 0;
    assert(ids.visit(fn(k) => { total = total * 10 + k.id; true }));
    assert(total == 123);
    total = 0;
    assert(keys.visit(fn(k) => { total = total * 10 + k.id; true }));
    assert(total == 123);
    42
}"#,
    );
    let bytes = project.artifact("visit.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "visit.wasm"]] {
        let result = project.run(args);
        succeeds(&result);
        assert_eq!(stdout(&result), "Result: i32(42)\n");
    }
}

#[test]
fn collection_visits_reject_invalidation_and_writes_through_the_loan() {
    for (action, code) in [
        ("queue.enqueue(3);", "BE005"),
        ("queue.dequeue();", "BE005"),
        ("queue.shrink();", "BE005"),
        ("x += 1;", "TE004"),
    ] {
        let source = format!(
            r#"fn main() -> i32 {{
    var queue: Queue<i32> = Queue::new();
    queue.enqueue(42);
    queue.visit(fn(x) => {{ {action} true }});
    42
}}"#
        );
        let project = make_fixture("", &source);
        fails_with(&project.run(&["check"]), code);
    }
}

#[test]
fn collection_visits_and_loops_release_owners_on_break_and_return() {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages=1",
        r#"
fn words() -> List<string> {
    var items: List<string> = [];
    let a := "aa".concat("");
    let b := "bb".concat("");
    items.push(a);
    items.push(b);
    items
}
fn early() -> u32 {
    loop text in words() { return text.len(); }
    0
}
fn main() -> i32 {
    loop round in 0..4096 {
        assert(early() == 2);
        loop text in words() { assert(text.len() == 2); break; }
        let a := "a".concat("");
        let b := "b".concat("");
        var pair: array<string, 2> = [a, b];
        loop item in pair { assert(item.len() == 1); break; }
        let replacement := "new".concat("");
        pair[0] = replacement;
    }
    42
}"#,
    );
    let bytes = project.artifact("exits.wasm");
    assert!(!shape(&bytes).grows);
    let run = project.run(&["run", "exits.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");
}

#[test]
fn record_updates_release_replaced_fields_and_staged_overrides() {
    let project = make_fixture(
        "allocator='fixed'\nfixed_heap_pages = 1",
        r#"type Packet { data: List<u8>, tag: u32 }
fn payload() -> List<u8> {
    var bytes: List<u8> = [];
    bytes.reserve(4096);
    bytes.push(42);
    bytes
}
fn load(ok: bool) -> Packet ! Error {
    if !ok { return Err(Error { code: 7 }); }
    Ok(Packet { data: payload(), tag: 42 })
}
fn read(ok: bool) -> u32 ! Error {
    let packet := Packet { data: payload(), ..load(ok)? };
    assert(packet.data[0] == 42);
    Ok(packet.tag)
}
fn main() -> i32 {
    loop i in 0..100 {
        let failed := read(false);
        assert(failed.is_err());
        let n := try read(true) else { return 0; };
        assert(n == 42);
    }
    42
}"#,
    );
    let bytes = project.artifact("record-update.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "record-update.wasm"]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
}

#[test]
fn int_map_scoped_access_releases_owned_values_and_rejects_escaping_loans() {
    let project = native_collections("allocator='fixed'\nfixed_heap_pages=1");
    project.write(
        "src/main.mb",
        r#"fn replace(value: share string) -> u32 {
    value = "updated".concat("!");
    value.len()
}
fn run() -> i32 {
    var names: IntMap<string> = IntMap::with_capacity(2);
    assert(names.try_put(7, "original".concat("")).is_none());
    let cap := names.capacity();
    loop i in 0..4096 {
        assert((names.update(7, replace) ?? 0) == 8);
        assert((names.read(7, fn(value) => value.len()) ?? 0) == 8);
        assert(names.update(9, fn(value) => { assert(false); 0 }).is_none());
    }
    assert(names.len() == 1);
    assert(names.capacity() == cap);
    42
}"#,
    );
    let bytes = project.artifact("int-map-access.wasm");
    assert!(!shape(&bytes).grows);
    for args in [&["run"][..], &["run", "int-map-access.wasm"][..]] {
        let run = project.run(args);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(42)\n");
    }
    for body in [
        "names.read(7, fn(value) => value)",
        "names.update(7, fn(value) => value.view(0, 1))",
        "names.read(7, fn(value) => { names.remove(7); 0 })",
        "names.update(7, fn(value) => { names.remove(7); 0 })",
    ] {
        project.write(
            "src/main.mb",
            format!(
                "fn run() -> i32 {{\nvar names: IntMap<string> = IntMap::new();\n\
                 let result := {body};\n42\n}}"
            ),
        );
        fails_with(&project.run(&["check"]), "TE017");
    }
}
