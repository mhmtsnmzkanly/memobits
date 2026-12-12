//! H5: owned (escaping) closures.
//!
//! An anonymous function written where an owned `fn(...)` value is expected
//! may capture variables by move. The captures live in a heap environment
//! owned by the function value; moving, storing, returning, replacing and
//! dropping the value releases the environment exactly once. Every positive
//! program runs from source and as a standalone Wasm artifact.

mod common;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;
use std::{fs, process::Output};

fn make_fixture(source: &str) -> Fixture {
    fixture_using(source, "")
}

fn fixture_using(source: &str, extra_manifest: &str) -> Fixture {
    project_fixture(
        "memobits-h5",
        &format!("[package]\nname='h5'\nentry='main::main'\n{extra_manifest}"),
        &[("main", source)],
    )
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// `check --tests` must fail with `code` and a message containing `needle`.
fn rejects(source: &str, code: &str, needle: &str) {
    let f = make_fixture(source);
    let output = f.run(&["check", "--tests"]);
    let stderr = text(&output.stderr);
    assert!(!output.status.success(), "accepted:\n{source}");
    assert!(
        stderr.contains(code) && stderr.contains(needle),
        "expected {code} `{needle}` for:\n{source}\n{stderr}"
    );
}

/// `check`, `test` (expected count when nonzero), source `run` and standalone
/// Wasm `run`, each with empty stderr and the same `Result: i32(expected)`.
fn verify(f: &Fixture, tests: usize, expected: i64, label: &str) {
    let checked = f.run(&["check"]);
    assert!(
        checked.status.success(),
        "{label}: {}",
        text(&checked.stderr)
    );
    if tests > 0 {
        let report = f.run(&["test"]);
        let stdout = text(&report.stdout);
        assert!(
            report.status.success()
                && stdout.contains(&format!("test result: ok. {tests} passed; 0 failed")),
            "{label}: {stdout}{}",
            text(&report.stderr)
        );
    }
    let want = format!("Result: i32({expected})\n");
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "{label} source run: {}",
        text(&source_run.stderr)
    );
    assert_eq!(text(&source_run.stdout), want, "{label} (source)");
    let build = f.run(&["build", "--output", "h5.wasm"]);
    assert!(build.status.success(), "{label}: {}", text(&build.stderr));
    let wasm = f.run(&["run", "h5.wasm"]);
    assert!(
        wasm.status.success() && wasm.stderr.is_empty(),
        "{label} wasm run: {}",
        text(&wasm.stderr)
    );
    assert_eq!(text(&wasm.stdout), want, "{label} (wasm)");
}

fn single(source: &str, tests: usize, expected: i64, label: &str) {
    verify(&make_fixture(source), tests, expected, label);
}

const ITERATIONS: u32 = 4_096;
const BASE_TEXT: usize = 1_024;

fn read_uleb(bytes: &[u8], cursor: &mut usize) -> u32 {
    let mut value = 0;
    let mut shift = 0;
    loop {
        let byte = bytes[*cursor];
        *cursor += 1;
        value |= u32::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return value;
        }
        shift += 7;
        assert!(shift < 35, "invalid Wasm LEB128");
    }
}

fn write_uleb(mut value: u32, output: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        output.push(byte);
        if value == 0 {
            break;
        }
    }
}

/// Lower the memory maximum to the initial size plus one page, so repeated
/// iterations must reuse released String blocks.
fn cap_memory(bytes: &[u8]) -> (Vec<u8>, u32, u32) {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0");
    let mut module = bytes[..8].to_vec();
    let mut section_start = 8;
    let mut result = None;
    while section_start < bytes.len() {
        let id = bytes[section_start];
        let mut header_cursor = section_start + 1;
        let payload_len = read_uleb(bytes, &mut header_cursor) as usize;
        let payload_start = header_cursor;
        let section_end = payload_start + payload_len;
        if id != 5 {
            module.extend_from_slice(&bytes[section_start..section_end]);
        } else {
            let mut cursor = payload_start;
            assert_eq!(read_uleb(bytes, &mut cursor), 1, "expected one memory");
            let limits = read_uleb(bytes, &mut cursor);
            assert_ne!(limits & 1, 0, "expected a declared maximum");
            let initial = read_uleb(bytes, &mut cursor);
            let maximum_start = cursor;
            let old_maximum = read_uleb(bytes, &mut cursor);
            let new_maximum = initial + 1;
            assert!(new_maximum <= old_maximum);
            let mut payload = bytes[payload_start..maximum_start].to_vec();
            write_uleb(new_maximum, &mut payload);
            payload.extend_from_slice(&bytes[cursor..section_end]);
            module.push(id);
            write_uleb(payload.len() as u32, &mut module);
            module.extend_from_slice(&payload);
            result = Some((initial, new_maximum));
        }
        section_start = section_end;
    }
    let (initial, maximum) = result.expect("Wasm memory section");
    (module, initial, maximum)
}

fn has_memory_grow(bytes: &[u8]) -> bool {
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::CodeSectionEntry(body) = payload.unwrap() {
            let mut reader = body.get_operators_reader().unwrap();
            while !reader.eof() {
                if matches!(
                    reader.read().unwrap(),
                    wasmparser::Operator::MemoryGrow { .. }
                ) {
                    return true;
                }
            }
        }
    }
    false
}

// ---------------------------------------------------------------------------
// Typical uses

#[test]
fn adders_counters_and_captured_strings_work() {
    // adder: 15; counter: c() = 1, 2, 3 -> 3; greeter: "hello!".len() = 6;
    // button: label "okk" and callback "abcd".len() = 4; bound closure with a
    // string and a number: 3 + 4 = 7.
    // 3 + 15 + 10 + 3 + 7 + 4 = 42.
    let source = include_str!("fixtures/h5_owned_closures/typical_uses.mb");
    single(source, 0, 42, "typical uses");
}

#[test]
fn owned_closures_work_in_every_owned_position() {
    // Annotated let, return value, struct field, List element, array element,
    // Option, owned parameter, tuple field, enum payload, composition,
    // generic helper, replacement.
    let source = include_str!("fixtures/h5_owned_closures/owned_positions.mb");
    // 11 + 12 + 13 + 29 + 16 + 17 + 17 + 18 + 19 + 3 + 7 + 3 + 2 = 167.
    single(source, 0, 42, "owned positions");
}

#[test]
fn generic_helpers_return_closures_over_any_type() {
    // constant(String) returns a closure that owns the string; Option is a
    // closure result too.
    let source = include_str!("fixtures/h5_owned_closures/generic_helpers.mb");
    // 40 + 2 = 42.
    single(source, 0, 42, "generic helpers");
}

#[test]
fn captures_copy_primitives_and_move_owners() {
    // The closure sees the primitive as it was when it captured it; the
    // enclosing variable keeps its own value and stays usable. A moved String
    // is owned by the closure.
    let source = include_str!("fixtures/h5_owned_closures/copy_and_move.mb");
    // 1 + 40 + 5 + 4 - 8 = 42.
    single(source, 0, 42, "copy and move");
}

#[test]
fn plain_function_values_are_lent_beside_owned_closures() {
    // Every function value is a move-only owner. A name or a non-capturing
    // literal is a fresh value at each mention, a `let` of one is lent to
    // `borrow fn` parameters (never copied), and an owned closure is lent the
    // same way.
    let source = include_str!("fixtures/h5_owned_closures/plain_lending.mb");
    single(source, 0, 42, "plain lending");
}

// ---------------------------------------------------------------------------
// Moves and copies (negatives)

#[test]
fn captured_owners_are_moved_and_use_after_move_is_rejected() {
    rejects(
        "fn main() -> i32 { let s := \"ab\".concat(\"c\"); let f: fn() -> i32 = fn() -> i32 => s.len() as i32; let n := s.len(); f() + n as i32 }\n",
        "BE001",
        "unavailable after a move",
    );
    // A List captured by move.
    rejects(
        "use alloc::List;\nfn main() -> i32 { var l: List<i32> = []; l.push(1); let f: fn() -> i32 = fn() -> i32 => l.len() as i32; l.len() as i32 + f() }\n",
        "BE001",
        "unavailable after a move",
    );
    // A struct captured by move.
    rejects(
        "type P { name: string, n: i32 }\nfn main() -> i32 { let p := P { name: \"a\".concat(\"b\"), n: 1 }; let f: fn() -> i32 = fn() -> i32 => p.n; p.n + f() }\n",
        "BE001",
        "unavailable after a move",
    );
    // A closure moved into another closure.
    rejects(
        "fn adder(n: i32) -> fn(i32) -> i32 { fn(x) => x + n }\nfn main() -> i32 { let f := adder(1); let g: fn(i32) -> i32 = fn(x) => f(x); f(1) + g(1) }\n",
        "BE001",
        "unavailable after a move",
    );
}

#[test]
fn copying_a_closure_with_an_environment_is_rejected() {
    let adder = "fn adder(n: i32) -> fn(i32) -> i32 { fn(x) => x + n }\nfn apply(f: fn(i32) -> i32, x: i32) -> i32 { f(x) }\n";
    for body in [
        // A binding copy.
        "let f := adder(1); let g := f; f(1) + g(1)",
        // Passed twice to owned parameters.
        "let f := adder(1); apply(f, 1) + apply(f, 2)",
        // Stored twice.
        "let f := adder(1); let a := [f, f]; 0",
        // A copy out of a field or a List.
        "let h := H { run: adder(1) }; let f := h.run; f(1)",
    ] {
        let source =
            format!("{adder}type H {{ run: fn(i32) -> i32 }}\nfn main() -> i32 {{ {body} }}\n");
        let f = make_fixture(&source);
        let output = f.run(&["check", "--tests"]);
        assert!(!output.status.success(), "accepted:\n{source}");
        let stderr = text(&output.stderr);
        assert!(
            stderr.contains("BE001") || stderr.contains("TE022"),
            "{source}\n{stderr}"
        );
    }
}

#[test]
fn owned_closures_cannot_capture_borrowed_things() {
    // A borrowed parameter or a second-class closure cannot move into a heap
    // environment.
    rejects(
        "fn keep(f: borrow fn(i32) -> i32) -> fn(i32) -> i32 { fn(x) => f(x) }\nfn main() -> i32 { 0 }\n",
        "TE017",
        "captures by move",
    );
    rejects(
        "fn keep(s: borrow string) -> fn() -> u32 { fn() -> u32 => s.len() }\nfn main() -> i32 { 0 }\n",
        "TE017",
        "captures by move",
    );
    // A second-class closure cannot become an owned value.
    rejects(
        "fn take(f: fn(i32) -> i32) -> i32 { f(1) }\nfn main() -> i32 { let n := 3; let f := fn(x: i32) -> i32 => x + n; take(f) }\n",
        "TE017",
        "second-class",
    );
    rejects(
        "fn main() -> i32 { let n := 3; let f := fn(x: i32) -> i32 => x + n; let g: fn(i32) -> i32 = fn(x) => f(x); g(1) }\n",
        "TE017",
        "captures by move",
    );
    // Without an expected owned function type the closure stays second-class.
    rejects(
        "fn main() -> i32 { let n := 3; var f := fn(x: i32) -> i32 => x + n; f(1) }\n",
        "TE017",
        "second-class",
    );
}

#[test]
fn fixed_memory_accepts_owned_closures_with_captures() {
    let owned =
        "fn adder(n: i32) -> fn(i32) -> i32 { fn(x) => x + n }\nfn main() -> i32 { adder(1)(2) }\n";
    let f = fixture_using(owned, "[build]\nalloc = false\n");
    verify(&f, 0, 3, "fixed-memory capturing closure");
    let wasm = fs::read(f.0.join("h5.wasm")).unwrap();
    assert!(
        !has_memory_grow(&wasm),
        "fixed closure builds must not emit memory.grow"
    );
    let memory = wasmparser::Parser::new(0)
        .parse_all(&wasm)
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("Wasm memory section")
        .unwrap();
    assert_eq!(memory.maximum, Some(memory.initial));
    // A closure without captures and plain functions need no heap.
    let plain = "fn inc(x: i32) -> i32 { x + 1 }\nfn pick() -> fn(i32) -> i32 { fn(x) => x * 2 }\nfn main() -> i32 { pick()(inc(20)) }\n";
    verify(
        &fixture_using(plain, "[build]\nalloc = false\n"),
        0,
        42,
        "plain",
    );
}

#[test]
fn fixed_memory_closure_environments_reuse_pool_blocks() {
    let t = BASE_TEXT as u64;
    let early = 12 * t + 7;
    let late = early + t;
    let rounds = u64::from(ITERATIONS);
    let expected = (rounds / 2) * early + (rounds / 2) * late;
    let source = capped_closure_program("", "");
    let f = fixture_using(&source, "[build]\nalloc = false\nstack_size = 4096\n");
    let source_run = f.run(&["run", "--no-fuel-limit"]);
    assert!(source_run.status.success(), "{}", text(&source_run.stderr));
    assert_eq!(
        text(&source_run.stdout),
        format!("Result: u32({expected})\n")
    );
    let build = f.run(&["build", "--output", "fixed.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let wasm_path = f.0.join("fixed.wasm");
    let wasm = fs::read(&wasm_path).unwrap();
    assert!(
        !has_memory_grow(&wasm),
        "fixed closure builds must not emit memory.grow"
    );
    let memory = wasmparser::Parser::new(0)
        .parse_all(&wasm)
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("Wasm memory section")
        .unwrap();
    assert_eq!(memory.maximum, Some(memory.initial));
    let run = f.run(&["run", "fixed.wasm", "--no-fuel-limit"]);
    assert!(run.status.success(), "{}", text(&run.stderr));
    assert_eq!(text(&run.stdout), format!("Result: i32({expected})\n"));
}

// ---------------------------------------------------------------------------
// Environment mutation

#[test]
fn a_closure_mutates_its_own_environment_through_a_mutable_place() {
    // `var` locals and fields of `var` structs, `var` parameters and `share fn`
    // parameters may call a mutating closure; the enclosing variable is not
    // touched (the capture was a copy).
    let source = include_str!("fixtures/h5_owned_closures/mutable_places.mb");
    // after = 2; t = 11 + 12 = 23; s = (21 + 22) + (23 + 24) = 90;
    // u = 31 + 32 = 63; start = 100: 2 + 23 + 90 + 63 + 100 - 236 = 42.
    single(source, 0, 42, "mutation through mutable places");
}

#[test]
fn closures_that_only_read_are_called_from_any_place() {
    // A plain `fn` value never changes its environment, so it can be called
    // through an immutable binding, an owned parameter, a `borrow fn`
    // parameter and lent to a `share fn` parameter.
    let source = include_str!("fixtures/h5_owned_closures/readers.mb");
    // 0 + 40 + 1 + 40 + 1 - 41 = 41.
    single(source, 0, 41, "readers");
}

// ---------------------------------------------------------------------------
// Lending

#[test]
fn owned_closures_lend_to_borrow_and_share_function_parameters() {
    let source = include_str!("fixtures/h5_owned_closures/lending.mb");
    // 11 + 13 + 23 + (5 + 11) + 10 = 73; 73 - 73 + 42 = 42.
    single(source, 0, 42, "lending");
}

// ---------------------------------------------------------------------------
// Release: capped memory, deep chains

fn capped_closure_program(extra: &str, clear: &str) -> String {
    let text = "x".repeat(BASE_TEXT);
    format!(
        r#"use alloc::List;
type Label {{ text: string, n: u32 }}
type Handler {{ name: string, run: fn() -> u32 }}
fn by_text(text: string) -> fn() -> u32 {{ fn() -> u32 => text.len() }}
fn by_list(items: List<u32>) -> fn() -> u32 {{ fn() -> u32 => items.len() }}
fn by_label(label: Label) -> fn() -> u32 {{ fn() -> u32 => label.text.len() + label.n }}
fn counting(text: string) -> var fn() -> u32 {{
    var seen: u32 = 0;
    fn() -> u32 {{ seen += text.len(); seen }}
}}
fn growing(text: string) -> var fn() -> u32 {{
    var s := text;
    fn() -> u32 {{ s.push_str("ab"); s.len() }}
}}
fn round(keep: share List<fn() -> u32>, early: bool) -> u32 {{
    let text := "{text}".concat("");
    var items: List<u32> = [];
    items.push(1);
    items.push(2);
    let label := Label {{ text: "{text}".concat(""), n: 3 }};
    let a := by_text(text);
    let b := by_list(items);
    var c := counting("{text}".concat(""));
    let h := Handler {{ name: "{text}".concat(""), run: by_label(label) }};
    var fs: List<fn() -> u32> = [];
    fs.push(by_text("{text}".concat("")));
    let option: (fn() -> u32)? = Some(by_text("{text}".concat("")));
    let array := [by_text("{text}".concat("")), by_text("{text}".concat(""))];
    let pair := (by_text("{text}".concat("")), 1);
    var swap := by_text("{text}".concat(""));
    let old := replace(swap, by_text("{text}".concat("")));
    var g := growing("{text}".concat(""));
    {extra}
    let n := a() + b() + c() + c() + (h.run)() + fs[0]();
    let more := match option {{ Some(f) => f(), None => 0 }} + array[1]() + (pair.0)() + old() + swap() + g();
    if early {{ return n + more; }}
    n + more + h.name.len()
}}
fn main() -> u32 {{
    var keep: List<fn() -> u32> = [];
    var iteration: u32 = 0;
    var total: u32 = 0;
    loop {{
        if iteration == {ITERATIONS} {{ break; }}
        total += round(keep.share(), iteration % 2 == 0);
        {clear}
        iteration += 1;
    }}
    total
}}
"#
    )
}

fn run_capped_program(source: &str) -> (Fixture, Output) {
    let f = fixture_using(source, "[build]\nstack_size=4096\n");
    let build = f.run(&["build", "--output", "capped.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let path = f.0.join("capped.wasm");
    let (capped, _, _) = cap_memory(&fs::read(&path).unwrap());
    fs::write(&path, capped).unwrap();
    let output = f.run(&["run", "capped.wasm"]);
    (f, output)
}

#[test]
fn closure_environments_release_exactly_under_capped_memory() {
    // Per round: a() = t, b() = 2, c() = t then 2t, run() = t + 3, fs[0]() = t:
    // 6t + 5; option, array[1], pair.0, old and swap are t each and the growing
    // closure is t + 2: 12t + 7 in all. An early round returns that, the others
    // add the name (t).
    let t = BASE_TEXT as u64;
    let early = 12 * t + 7;
    let late = early + t;
    let rounds = u64::from(ITERATIONS);
    let expected = (rounds / 2) * early + (rounds / 2) * late;
    let source = capped_closure_program("", "");
    let f = fixture_using(&source, "[build]\nstack_size=4096\n");
    let run = f.run(&["run"]);
    assert!(run.status.success(), "source run: {}", text(&run.stderr));
    assert_eq!(text(&run.stdout), format!("Result: u32({expected})\n"));
    let (f, capped) = run_capped_program(&source);
    assert!(
        capped.status.success() && capped.stderr.is_empty(),
        "capped Wasm run failed: {}",
        text(&capped.stderr)
    );
    assert_eq!(text(&capped.stdout), format!("Result: i32({expected})\n"));
    let memory = wasmparser::Parser::new(0)
        .parse_all(&fs::read(f.0.join("capped.wasm")).unwrap())
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("Wasm memory section")
        .unwrap();
    assert_eq!(memory.maximum, Some(memory.initial + 1));
}

#[test]
fn mutation_check_keeping_a_closure_per_round_exhausts_the_capped_memory() {
    // The same program, but every round moves a fresh closure with a heap
    // String into a List that is never emptied: the cap must trap, so the
    // clean run above really measures the release of environments.
    let text_value = "x".repeat(BASE_TEXT);
    let keep = format!(r#"keep.push(by_text("{text_value}".concat("")));"#);
    let (_f, kept) = run_capped_program(&capped_closure_program(&keep, ""));
    assert!(!kept.status.success(), "{kept:?}");
    assert!(
        text(&kept.stderr).contains("guest heap allocation failed"),
        "{}",
        text(&kept.stderr)
    );
    // With the clear restored (a List of closures releases every environment)
    // the same shape runs clean.
    let (_f, cleared) = run_capped_program(&capped_closure_program(&keep, "keep.clear();"));
    assert!(
        cleared.status.success() && cleared.stderr.is_empty(),
        "{}",
        text(&cleared.stderr)
    );
}

#[test]
fn fixed_memory_retained_capturing_closures_exhaust_the_pool_without_growth() {
    let source = "fn make(value: i32) -> fn() -> i32 { fn() -> i32 => value }\nfn main() -> i32 { var keep: List<fn() -> i32> = []; loop value in 0..10000 { keep.push(make(value)); } keep.len() as i32 }\n";
    let f = fixture_using(
        source,
        "[build]\nalloc = false\nstack_size = 4096\nfixed_heap_pages = 1\n",
    );
    let build = f.run(&["build", "--output", "fixed-oom.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let wasm = fs::read(f.0.join("fixed-oom.wasm")).unwrap();
    assert!(
        !has_memory_grow(&wasm),
        "fixed closure builds must not emit memory.grow"
    );
    let memory = wasmparser::Parser::new(0)
        .parse_all(&wasm)
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("Wasm memory section")
        .unwrap();
    assert_eq!(memory.maximum, Some(memory.initial));
    for args in [&["run"][..], &["run", "fixed-oom.wasm"][..]] {
        let output = f.run(args);
        assert!(!output.status.success(), "{output:?}");
        assert!(
            text(&output.stderr).contains("guest heap allocation failed"),
            "{}",
            text(&output.stderr)
        );
    }
}

#[test]
fn a_deep_chain_of_closures_releases_without_recursion() {
    // 100,000 closures, each owning the previous one: dropping the last
    // releases the whole chain iteratively. (Calling a chain this deep would
    // exhaust the call stack, so the chain is only built and dropped.)
    let source = include_str!("fixtures/h5_owned_closures/deep_chain.mb");
    single(source, 0, 42, "deep chain");
    // A shallow chain also computes.
    let shallow = source
        .replace("100000", "50")
        .replace("    42\n", "    acc(0) - 8\n");
    single(&shallow, 0, 42, "shallow chain");
}
