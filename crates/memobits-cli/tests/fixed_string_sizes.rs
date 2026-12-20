//! Automatic fixed-pool estimates for statically sized String allocations.

mod common;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;
use std::{fs, process::Output};

fn fixture(main: &str) -> Fixture {
    project_fixture(
        "memobits-fixed-string-sizes",
        "[package]\nname='string-sizes'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nstack_size = 262144\n",
        &[("main", main)],
    )
}

impl Fixture {
    fn artifact(&self, name: &str) -> Vec<u8> {
        let built = self.run(&["build", "--core", "--output", name]);
        assert!(built.status.success(), "{built:?}");
        fs::read(self.0.join(name)).unwrap()
    }
}

fn stdout(output: &Output) -> String {
    String::from_utf8(output.stdout.clone()).unwrap()
}

fn succeeds(output: &Output) {
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn known_string_allocations_are_sized_and_fixed() {
    let a = "a".repeat(40_000);
    let b = "é".repeat(20_000); // 40,000 UTF-8 bytes.
    let source = format!(
        "fn main() -> u32 {{ let first := \"{a}\".concat(\"\"); let second := \"{b}\".concat(\"\"); first.len() + second.len() }}"
    );
    let project = fixture(&source);
    let wasm = project.artifact("auto.wasm");
    let shape = shape(&wasm);
    assert!(!shape.grows, "automatic fixed String pools must not grow");
    let (initial, maximum) = shape.memory.unwrap();
    assert_eq!(maximum, Some(initial));
    let run = project.run(&["run", "auto.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(80000)\n");
}

#[test]
fn literal_length_sizes_a_full_utf8_slice() {
    let text = "ş".repeat(35_000);
    let project = fixture(&format!(
        r#"fn main() -> u32 {{ let text := "{text}"; match text.slice(0, text.len()) {{ Some(part) => part.len(), None => 0 }} }}"#
    ));
    let source = project.run(&["run"]);
    succeeds(&source);
    assert_eq!(stdout(&source), "Result: u32(70000)\n");
    let wasm = project.artifact("slice.wasm");
    let shape = shape(&wasm);
    assert!(!shape.grows);
    let (initial, maximum) = shape.memory.unwrap();
    assert_eq!(maximum, Some(initial));
    let run = project.run(&["run", "slice.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(70000)\n");
}

#[test]
fn full_slice_of_a_constructed_string_budgets_both_live_allocations() {
    let prefix = "ş".repeat(35_000);
    for setup in [
        format!(r#"let text := "{prefix}".concat("a");"#),
        format!(r#"var text := "{prefix}"; text.push_str("a");"#),
    ] {
        let project = fixture(&format!(
            "fn main() -> u32 {{ {setup} match text.slice(0, text.len()) {{ Some(part) => part.len(), None => 0 }} }}"
        ));
        let source = project.run(&["run"]);
        succeeds(&source);
        assert_eq!(stdout(&source), "Result: u32(70001)\n");
        let wasm = project.artifact("copy.wasm");
        assert!(!shape(&wasm).grows);
        let run = project.run(&["run", "copy.wasm"]);
        succeeds(&run);
        assert_eq!(stdout(&run), "Result: i32(70001)\n");
    }
}

#[test]
fn known_push_slice_and_utf8_allocations_fit_automatic_pool() {
    let text = "x".repeat(70_000);
    let push = format!(
        "fn main() -> u32 {{ var text := \"base\"; text.push_str(\"{text}\"); text.len() }}"
    );
    let slice = format!(
        "fn main() -> u32 {{ let text := \"{text}\"; match text.slice(0, 70000) {{ Some(part) => part.len(), None => 0 }} }}"
    );
    let utf8 = "fn main() -> u32 { let bytes: array<u8, 70000> = [65; 70000]; match bytes.to_utf8_string(70000) { Ok(text) => text.len(), Err(_) => 0 } }";

    for (label, source) in [
        ("push_str", push.as_str()),
        ("slice", slice.as_str()),
        ("to_utf8_string", utf8),
    ] {
        let project = fixture(source);
        let wasm = project.artifact("automatic.wasm");
        let shape = shape(&wasm);
        assert!(!shape.grows, "{label}: {shape:?}");
        let (initial, maximum) = shape.memory.unwrap();
        assert_eq!(maximum, Some(initial), "{label}");
        let run = project.run(&["run", "automatic.wasm"]);
        succeeds(&run);
        let expected = if label == "push_str" { 70004 } else { 70000 };
        assert_eq!(
            stdout(&run),
            format!("Result: i32({expected})\n"),
            "{label}"
        );
    }
}

#[test]
fn invalid_constant_slice_ranges_do_not_allocate() {
    let text = "x".repeat(70_000);
    let source = format!(
        "fn main() -> i32 {{ let text := \"{text}\"; match text.slice(70001, 70000) {{ Some(_) => 1, None => 0 }} }}"
    );
    let project = fixture(&source);
    let bytes = project.artifact("invalid-slice.wasm");
    let shape = shape(&bytes);
    assert!(!shape.grows);
    let run = project.run(&["run", "invalid-slice.wasm"]);
    succeeds(&run);
    assert_eq!(stdout(&run), "Result: i32(0)\n");
}

#[derive(Debug)]
struct Shape {
    grows: bool,
    memory: Option<(u64, Option<u64>)>,
}

fn shape(bytes: &[u8]) -> Shape {
    let mut result = Shape {
        grows: false,
        memory: None,
    };
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => {
                let memory = section.into_iter().next().unwrap().unwrap();
                result.memory = Some((memory.initial, memory.maximum));
            }
            wasmparser::Payload::CodeSectionEntry(body) => {
                for operator in body.get_operators_reader().unwrap() {
                    result.grows |=
                        matches!(operator.unwrap(), wasmparser::Operator::MemoryGrow { .. });
                }
            }
            _ => {}
        }
    }
    result
}
