//! Core Lists, legacy imports and fixed or growable guest memory.

mod common;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;
use std::{fs, process::Output};

/// A project whose manifest has the given `[build]` body (may be empty).
fn make_fixture(build: &str, main: &str) -> Fixture {
    let build = if build.is_empty() {
        String::new()
    } else {
        format!("[build]\n{build}\n")
    };
    project_fixture(
        "memobits-alloc-layer",
        &format!("[package]\nname='layers'\nentry='main::main'\n{build}"),
        &[("main", main)],
    )
}

impl Fixture {
    /// Rewrite the manifest with another `[build]` body, keeping the sources
    /// (so artifacts compare byte for byte, trap metadata paths included).
    fn set_build(&self, build: &str) {
        let build = if build.is_empty() {
            String::new()
        } else {
            format!("[build]\n{build}\n")
        };
        fs::write(
            self.0.join("project.toml"),
            format!("[package]\nname='layers'\nentry='main::main'\n{build}"),
        )
        .unwrap();
    }

    fn artifact(&self, name: &str) -> Vec<u8> {
        let built = self.run(&["build", "--output", name]);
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
        for build in ["", "alloc = true", "alloc = false"] {
            let project = make_fixture(build, &source);
            let run = project.run(&["run"]);
            succeeds(&run);
            assert_eq!(stdout(&run), "Result: Ok(u32(2))\n", "{label} / {build}");
            succeeds(&project.run(&["check"]));
        }
    }
}

#[test]
fn fixed_pool_works_in_source_standalone_tests_and_components() {
    let source = include_str!("../../../examples/topics/fixed-list/src/main.mb");
    let project = make_fixture("alloc = false", source);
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
    let tests = project.run(&["test"]);
    succeeds(&tests);
    assert!(stdout(&tests).contains("6 passed; 0 failed"));
    succeeds(&project.run(&["build", "--component", "--output", "component.wasm"]));
    let component = shape(&fs::read(project.0.join("component.wasm")).unwrap());
    assert!(!component.grows);
    assert_eq!(component.memory, fixed.memory);
    #[cfg(feature = "wasmtime")]
    for file in ["list.wasm", "component.wasm"] {
        let run = project.run(&["exec", file]);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(100)\n");
    }
    project.set_build("alloc = false\nfixed_heap_pages = 2");
    let larger = shape(&project.artifact("two.wasm"));
    assert_eq!(larger.memory, Some((pages + 1, Some(pages + 1))));
    assert!(!larger.grows);
    project.set_build("alloc = true");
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
    let project = make_fixture("alloc = false\nstack_size = 4096", source);
    let bytes = project.artifact("auto.wasm");
    let fixed = shape(&bytes);
    assert!(!fixed.grows);
    assert_eq!(fixed.memory, Some((5, Some(5))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(1)\n");

    project.set_build("alloc = false\nstack_size = 4096\nfixed_heap_pages = 1");
    let explicit = project.run(&["run"]);
    assert!(!explicit.status.success(), "{explicit:?}");
    assert!(
        stderr(&explicit).contains("guest heap allocation failed"),
        "{explicit:?}"
    );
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
    let project = make_fixture("alloc = false\nstack_size = 4096", source);
    let bytes = project.artifact("auto.wasm");
    assert_eq!(shape(&bytes).memory, Some((2, Some(2))));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(4)\n");
}

#[test]
fn fixed_heap_sizing_includes_allocator_rounding_and_headers() {
    let project = make_fixture(
        "alloc = false\nstack_size = 4096",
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
        "alloc = false\nstack_size = 4096",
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
    let project = make_fixture("alloc = false", source);
    // Beyond 64 KiB, large blocks use exact sizes. The 8-byte header
    // and payload exactly fill two pages. One extra byte must fail.
    let two = "alloc = false\nfixed_heap_pages = 2";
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
    for setting in ["alloc = false\nfixed_heap_pages = 2", "alloc = true"] {
        project.set_build(setting);
        let run = project.run(&["run"]);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: u32(1)\n");
    }
}

#[test]
fn fixed_pool_reuses_released_nested_lists() {
    let project = make_fixture(
        "alloc = false",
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
        let project = make_fixture("alloc = false", source);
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
    let project = make_fixture("alloc = false", source);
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
    let project = make_fixture("alloc = false\nstack_size = 262144", source);
    let bytes = project.artifact("large-box.wasm");
    let fixed = shape(&bytes);
    assert!(!fixed.grows);
    let (initial, maximum) = fixed.memory.expect("Box uses guest memory");
    assert_eq!(maximum, Some(initial));
    let run = project.run(&["run", "large-box.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(42)\n");

    project.set_build("alloc = false\nstack_size = 262144\nfixed_heap_pages = 1");
    let failure = project.run(&["run"]);
    assert!(!failure.status.success(), "{failure:?}");
    assert!(
        stderr(&failure).contains("guest heap allocation failed"),
        "{failure:?}"
    );
}

#[test]
fn alloc_false_rejects_every_heap_producing_string_operation() {
    let cases = [
        (
            "concat",
            "fn main() -> u32 ! Error { let joined := \"ab\".concat(\"cd\"); Ok(joined.len()) }",
        ),
        (
            "push_str",
            "fn main() -> u32 ! Error { var text := \"ab\"; text.push_str(\"cd\"); Ok(text.len()) }",
        ),
        (
            "to_utf8_string",
            "fn main() -> u32 ! Error {
                let bytes: array<u8, 2> = [104, 105];
                match bytes.to_utf8_string(2) { Ok(text) => Ok(text.len()), Err(_) => Ok(0) }
            }",
        ),
    ];
    for (operation, source) in cases {
        // The same source compiles with the default alloc layer.
        let with_alloc = make_fixture("", source);
        succeeds(&with_alloc.run(&["check"]));
        let project = make_fixture("alloc = false", source);
        for command in ["check", "build", "run"] {
            let text = fails_with(&project.run(&[command]), "TE033");
            assert!(text.contains(operation), "{operation}: {text}");
            assert!(
                text.contains("`[build] alloc = false`"),
                "{operation}: {text}"
            );
        }
        // Test functions are checked in the same way.
        let tested = make_fixture(
            "alloc = false",
            &format!(
                "fn main() -> i32 {{ 1 }}\n{}",
                source.replace("fn main", "fn helper")
            ),
        );
        fails_with(&tested.run(&["check"]), "TE033");
    }
}

const CORE_ONLY: &str = include_str!("fixtures/alloc_layer/core_only.mb");

struct Shape {
    functions: u32,
    grows: bool,
    memory: Option<(u64, Option<u64>)>,
}

fn shape(bytes: &[u8]) -> Shape {
    let mut shape = Shape {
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
    let project = make_fixture("alloc = false", CORE_ONLY);
    succeeds(&project.run(&["check"]));
    let source = project.run(&["run"]);
    succeeds(&source);
    assert_eq!(stdout(&source), "Result: Ok(u32(23))\n");
    let artifact = project.artifact("core.wasm");
    let standalone = project.run(&["run", "core.wasm"]);
    succeeds(&standalone);
    assert_eq!(stdout(&standalone), stdout(&source));

    let core = shape(&artifact);
    assert!(!core.grows, "alloc = false output must not grow memory");
    let (initial, maximum) = core.memory.expect("the program has a memory");
    assert_eq!(maximum, Some(initial), "memory must be fixed");

    // The same program is byte-identical with an explicit `alloc = true` or
    // no setting (the allocator is only emitted when a heap operation is
    // reachable).
    project.set_build("alloc = true");
    assert!(project.artifact("core.wasm") == artifact);
    project.set_build("");
    assert!(project.artifact("core.wasm") == artifact);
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
    let core = shape(&make_fixture("alloc = false", CORE_ONLY).artifact("core.wasm"));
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
    project.set_build("alloc = true");
    assert!(project.artifact("a.wasm") == default);
}

#[test]
fn mb_test_works_in_both_modes() {
    let off = make_fixture("alloc = false", CORE_ONLY);
    let report = off.run(&["test"]);
    succeeds(&report);
    assert!(
        stdout(&report).contains("test result: ok. 1 passed; 0 failed; 0 filtered out"),
        "{}",
        stdout(&report)
    );
    let on = make_fixture(
        "alloc = true",
        include_str!("fixtures/alloc_layer/allocation_enabled_tests.mb"),
    );
    let report = on.run(&["test"]);
    succeeds(&report);
    assert!(
        stdout(&report).contains("test result: ok. 2 passed; 0 failed; 0 filtered out"),
        "{}",
        stdout(&report)
    );
    // The same tests fail to compile when the alloc layer is off.
    let off_again = make_fixture(
        "alloc = false",
        "fn main() -> i32 { 0 }
test fn concat_len() {
    let joined := \"ab\".concat(\"cd\");
    assert(joined.len() == 4);
}",
    );
    fails_with(&off_again.run(&["test"]), "TE033");
}

#[test]
fn a_bare_user_type_named_list_needs_no_import() {
    let project = make_fixture(
        "alloc = false",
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
