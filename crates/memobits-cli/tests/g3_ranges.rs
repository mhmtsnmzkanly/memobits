//! G3: range loops `a..b` and `a..=b`.

mod common;

use common::Fixture;
use std::{fs, path::PathBuf};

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

/// Lower this test artifact's memory maximum while preserving every other
/// section. The extra page permits the first String blocks and then forces
/// repeated iterations to reuse released blocks.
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
        assert!(section_end <= bytes.len(), "truncated Wasm section");
        if id != 5 {
            module.extend_from_slice(&bytes[section_start..section_end]);
        } else {
            assert!(result.is_none(), "unexpected second Wasm memory section");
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
            // Replace only the maximum LEB, retaining any remaining memories.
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

fn build_wasm(f: &Fixture, name: &str) -> PathBuf {
    let build = f.run(&["build", "--core", "--output", name]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    f.0.join(name)
}

fn assert_capped_memory(wasm_path: &PathBuf, initial: u32, maximum: u32) {
    let memory = wasmparser::Parser::new(0)
        .parse_all(&fs::read(wasm_path).unwrap())
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("Wasm memory section")
        .unwrap();
    assert_eq!(memory.initial, u64::from(initial));
    assert_eq!(memory.maximum, Some(u64::from(maximum)));
}

fn project(f: &Fixture, name: &str, source: &str) {
    f.write(
        "project.toml",
        format!("[package]\nname='{name}'\n[host.cli]\nentry='main::main'\nstack_size=4096\n"),
    );
    f.write("src/main.mb", source);
}

fn run_source_and_wasm(f: &Fixture, artifact: &str, source_out: &[u8], wasm_out: &[u8]) {
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, source_out);
    build_wasm(f, artifact);
    let wasm = f.run(&["run", artifact]);
    assert!(
        wasm.status.success(),
        "Wasm failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, wasm_out);
}

fn rejects(f: &Fixture, source: &str, code: &str, text: &str) {
    f.write("src/main.mb", source);
    let check = f.run(&["check"]);
    assert!(!check.status.success(), "expected {code} for:\n{source}");
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(stderr.contains(code), "expected {code}, got: {stderr}");
    assert!(stderr.contains(text), "expected `{text}`, got: {stderr}");
}

/// Run the source and Wasm artifacts, then the Wasm artifact again with its
/// memory capped to the initial size plus one page.
fn assert_source_wasm_and_capped(f: &Fixture, artifact: &str, expected: u64) {
    run_source_and_wasm(
        f,
        artifact,
        format!("Result: u32({expected})\n").as_bytes(),
        format!("Result: i32({expected})\n").as_bytes(),
    );
    let wasm_path = f.0.join(artifact);
    let (capped, initial, maximum) = cap_memory(&fs::read(&wasm_path).unwrap());
    common::write_rewritten_wasm(&wasm_path, capped);
    let wasm = f.run(&["run", artifact]);
    assert!(
        wasm.status.success(),
        "capped Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, format!("Result: i32({expected})\n").as_bytes());
    assert_capped_memory(&wasm_path, initial, maximum);
}

const ITERATIONS: u32 = 4_096;
const TEXT_BYTES: usize = 1_024;

/// Per integer type: (name, minimum literal, maximum literal).
const WIDTHS: [(&str, &str, &str); 8] = [
    ("i8", "-128", "127"),
    ("i16", "-32768", "32767"),
    ("i32", "-2147483648", "2147483647"),
    ("i64", "-9223372036854775808", "9223372036854775807"),
    ("u8", "0", "255"),
    ("u16", "0", "65535"),
    ("u32", "0", "4294967295"),
    ("u64", "0", "18446744073709551615"),
];

/// Boundary checks for one width: inclusive ranges ending at the maximum
/// terminate without overflow, ranges starting at the minimum work, and
/// degenerate inclusive ranges run once.
fn boundary_functions() -> String {
    let mut text = String::new();
    for (ty, min, max) in WIDTHS {
        text.push_str(&format!(
            r#"fn bounds_{ty}() -> u32 {{
    let lo: {ty} = {min};
    let hi: {ty} = {max};
    var count: u32 = 0;
    var last: {ty} = lo;
    loop i in hi - 2..=hi {{ count += 1; last = i; }}
    assert(count == 3);
    assert(last == hi);
    count = 0;
    loop i in hi - 2..hi {{ count += 1; last = i; }}
    assert(count == 2);
    assert(last == hi - 1);
    count = 0;
    loop i in lo..=lo + 2 {{ count += 1; last = i; }}
    assert(count == 3);
    assert(last == lo + 2);
    count = 0;
    loop i in hi..=hi {{ count += 1; assert(i == hi); }}
    assert(count == 1);
    loop i in lo..=lo {{ count += 1; assert(i == lo); }}
    assert(count == 2);
    loop i in hi..hi {{ assert(false); }}
    loop i in lo..lo {{ assert(false); }}
    loop i in hi..=lo {{ assert(false); }}
    loop i in hi..lo {{ assert(false); }}
    loop i in hi..lo step 2 reversed {{ assert(false); }}
    loop i in lo..lo reversed {{ assert(false); }}
    loop i in lo..=hi reversed {{ assert(i == hi); break; }}
    loop i in lo..hi step 2 reversed {{ assert(i == hi - 1); break; }}
    count = 0;
    loop i in hi - 3..=hi step 2 {{ count += 1; last = i; }}
    assert(count == 2);
    assert(last == hi - 1);
    loop i in lo..=lo + 3 step 2 reversed {{ count += 1; last = i; }}
    assert(count == 4);
    assert(last == lo);
    7
}}
"#
        ));
    }
    text
}

fn boundary_program() -> String {
    let mut text = boundary_functions();
    text.push_str("fn main() -> u32 {\n    var total: u32 = 0;\n");
    for (ty, _, _) in WIDTHS {
        text.push_str(&format!("    total += bounds_{ty}();\n"));
    }
    text.push_str("    total\n}\n");
    text
}

const FULL: &str = include_str!("fixtures/g3_ranges/full.mb");

const ORDER: &str = include_str!("fixtures/g3_ranges/order.mb");

const CONTROL: &str = include_str!("fixtures/g3_ranges/control.mb");

const OWNERS: &str = include_str!("fixtures/g3_ranges/owners.mb");

fn run_main(f: &Fixture, artifact: &str, expected: u64) {
    run_source_and_wasm(
        f,
        artifact,
        format!("Result: u32({expected})\n").as_bytes(),
        format!("Result: i32({expected})\n").as_bytes(),
    );
}

#[test]
fn every_width_terminates_at_its_extremes() {
    let f = Fixture::new("memobits-g3-ranges");
    project(&f, "g3-bounds", &boundary_program());
    run_main(&f, "g3-bounds.wasm", 7 * 8);
}

#[test]
fn full_ranges_negatives_empty_and_literal_typing() {
    let f = Fixture::new("memobits-g3-ranges");
    project(&f, "g3-full", FULL);
    // 256 (u8 count) + 256 (i8 count)
    run_main(&f, "g3-full.wasm", 512);
}

#[test]
fn bounds_are_evaluated_once_in_written_order() {
    let f = Fixture::new("memobits-g3-ranges");
    project(&f, "g3-order", ORDER);
    // trace: bound digits 1 then 2 -> 12, then four iterations append 9 each.
    run_main(&f, "g3-order.wasm", 129_999);
}

#[test]
fn break_continue_return_and_nesting() {
    let f = Fixture::new("memobits-g3-ranges");
    project(&f, "g3-control", CONTROL);
    // 10 + 30 + 53 + 14 + 84 + 10 + 27 + 103
    run_main(&f, "g3-control.wasm", 331);
}

#[test]
fn range_loop_owners_are_released_under_capped_memory() {
    let f = Fixture::new("memobits-g3-ranges");
    let text = "x".repeat(TEXT_BYTES);
    project(
        &f,
        "g3-owners",
        &OWNERS
            .replace("TEXT", &text)
            .replace("ITERATIONS", &ITERATIONS.to_string()),
    );
    let t = TEXT_BYTES as u64;
    // body_owner(2): 2t + 2t + (0+1); with_continue(3): odd i = 1, 3 -> 2t;
    // with_break(5): i = 0, 1, 2 -> 3t; early(5): t + 2; lists(3): 3.
    let per_iteration = 4 * t + 1 + 2 * t + 3 * t + t + 2 + 3;
    assert_source_wasm_and_capped(&f, "g3-owners.wasm", per_iteration * u64::from(ITERATIONS));
}

#[test]
fn range_loop_misuse_is_rejected() {
    let f = Fixture::new("memobits-g3-ranges");
    project(&f, "g3-negatives", "fn main() -> u32 { 0 }");
    let wrap = |body: &str| format!("fn main() -> u32 {{\n{body}\n    0\n}}\n");
    rejects(
        &f,
        &wrap("let a: u8 = 1; let b: u32 = 5; loop i in a..b { }"),
        "TE002",
        "expected u8, found u32",
    );
    rejects(
        &f,
        &wrap("let a: u8 = 1; let b: i8 = 5; loop i in a..=b { }"),
        "TE002",
        "expected u8, found i8",
    );
    rejects(
        &f,
        &wrap("loop i in 0.0..2.5 { }"),
        "TE017",
        "range bounds must be integers",
    );
    rejects(
        &f,
        &wrap("let a: f32 = 1.0; loop i in a..a { }"),
        "TE017",
        "range bounds must be integers",
    );
    rejects(
        &f,
        &wrap("loop i in 0..true { }"),
        "TE017",
        "range bounds must be integers",
    );
    rejects(
        &f,
        &wrap("let a: u8 = 1; loop i in a..300 { }"),
        "TE008",
        "integer literal does not fit u8",
    );
    rejects(&f, &wrap("loop i in 0..3 { i = 5; }"), "TE004", "i");
    rejects(
        &f,
        &wrap("loop i in 0..9 step 0 { }"),
        "TE008",
        "range step must be positive",
    );
    rejects(
        &f,
        &wrap("loop i in 0..9 step +0 { }"),
        "TE008",
        "range step must be positive",
    );
    rejects(
        &f,
        &wrap("loop i in 0..9 step -2 { }"),
        "TE008",
        "range step must be positive",
    );
    rejects(
        &f,
        &wrap("loop i in 0..9 step 2u8 { }"),
        "TE002",
        "expected i32, found u8",
    );
    rejects(
        &f,
        &wrap("loop i in 0..3 { } assert(i == 0);"),
        "NE001",
        "i",
    );
    rejects(
        &f,
        &wrap("break;"),
        "TE020",
        "'break' is only allowed inside a loop",
    );
}

#[test]
fn step_is_captured_after_bounds_and_reverse_preserves_alignment() {
    let f = Fixture::new("memobits-stepped");
    project(
        &f,
        "stepped",
        r#"
fn bound(trace: share u32, digit: u32) -> i32 {
    trace = trace * 10 + digit;
    digit as i32
}
fn borrowed(start: borrow u64) -> u64 {
    var result: u64 = 0;
    loop i in start..9 step 3 { result = i; }
    result
}
fn change(limit: share u64) -> u64 { limit = 99; 3 }
fn main() -> u32 {
    var trace: u32 = 0;
    var digits := 0;
    loop outer: i in bound(trace.share(), 1)..bound(trace.share(), 9) step bound(trace.share(), 3) reversed {
        loop { digits = digits * 10 + i; continue outer; }
    }
    assert(digits == 741);
    assert(trace == 193);
    loop i in bound(trace.share(), 5)..bound(trace.share(), 2) step bound(trace.share(), 4) { assert(false); }
    let start := 2u64;
    assert(borrowed(start.borrow()) == 8);
    var limit: u64 = 9;
    var last: u64 = 0;
    loop i in 1..limit step change(limit.share()) { last = i; }
    assert(last == 7);
    let step := 2;
    let reversed := 8;
    loop i in -3..=reversed step step reversed { digits = i; }
    assert(digits == -3);
    trace
}
"#,
    );
    run_main(&f, "stepped.wasm", 193524);
}

#[test]
fn dynamic_nonpositive_step_traps_even_for_an_empty_range() {
    for step in ["0", "-1"] {
        let f = Fixture::new("memobits-invalid-step");
        project(&f, "bad-step", &format!("fn main() -> u32 {{ let stride := {step}; loop i in 3..1 step stride reversed {{ }} 0 }}"));
        build_wasm(&f, "invalid.wasm");
        for args in [&["run"][..], &["run", "invalid.wasm"]] {
            let output = f.run(args);
            assert!(!output.status.success());
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(error.contains("assertion failed"), "{error}");
        }
    }
}

#[test]
fn range_values_snapshot_fields_and_can_cross_calls() {
    let f = Fixture::new("memobits-range-values");
    project(
        &f,
        "range-values",
        r#"
fn sum(r: Range<i32>) -> i32 {
    var total := 0;
    loop i in r { total += i; }
    total
}
fn high<T>(r: Range<T>) -> T { r.end }
fn upper() -> RangeInclusive<u8> { 253..=255 }
fn width(r: borrow Range<i32>) -> i32 {
    var n := 0;
    loop i in r { n++; }
    n
}
fn bound(trace: share u32, digit: u32) -> i32 {
    trace = trace * 10 + digit;
    digit as i32
}
fn main() -> u32 {
    var trace: u32 = 0;
    var r := bound(trace.share(), 1)..bound(trace.share(), 4);
    assert(trace == 14);
    assert(r.start == 1);
    assert(r.end == 4);
    assert(width(r.borrow()) == 3);
    var digits := 0;
    loop i in r step 2 reversed { digits = digits * 10 + i; }
    assert(digits == 31);
    var s := 0;
    loop i in r { r.end = 2; s += i; }
    assert(s == 6);
    assert(sum(r) == 1);
    assert(sum(1 + 1..2 * 3) == 14);
    assert(high(0..42) == 42);
    assert((1..42).end == 42);
    assert((-2..=3).start == -2);
    loop i in upper() { s += i as i32; }
    assert(s == 768);
    loop i in (1..=3) { s += i; }
    assert(s == 774);
    let empty := 10..3;
    loop i in empty { assert(false); }
    trace
}
"#,
    );
    run_main(&f, "range-values.wasm", 14);
}

#[test]
fn invalid_range_value_types_and_syntax_are_diagnosed() {
    let f = Fixture::new("memobits-range-invalid");
    project(&f, "range-invalid", "fn main() -> u32 { 0 }");
    let wrap = |body: &str| format!("fn main() -> u32 {{ {body} 0 }}");
    for (body, code, message) in [
        ("let r := 0..3; loop i in r step 0 { }", "TE008", "positive"),
        (
            "let a := [1, 2]; loop i in a reversed { }",
            "TE017",
            "integer range",
        ),
        (
            "let r := 0..=false;",
            "TE017",
            "range bounds must be integers",
        ),
        ("let r := 1u32..2i32;", "TE002", "expected u32, found i32"),
        ("let r: Range<i32> = 1..=4;", "TE002", "RangeInclusive"),
        (
            "let r: Range<bool> = 1..2;",
            "TE017",
            "integer element type",
        ),
        ("let r := 1..3..4;", "SE002", "cannot be chained"),
        ("let r := ..3;", "SE002", "lower bound"),
        ("let r := 1..4; r.start = 2;", "TE004", "immutable"),
    ] {
        rejects(&f, &wrap(body), code, message);
    }
}

#[test]
fn nominal_range_shadowing_does_not_change_expression_identity() {
    let f = Fixture::new("memobits-shadow-range");
    project(&f, "shadow-range", "fn main() -> u32 { 0 }");
    rejects(
        &f,
        "type Range<T> { start: T, end: T } fn main() -> u32 { let r: Range<i32> = 1..4; 0 }",
        "TE002",
        "shadows the built-in range type",
    );
    rejects(
        &f,
        "fn main() -> u32 { let r := 1..4; let moved := r; loop i in r { } 0 }",
        "BE001",
        "after a move",
    );
}

#[test]
fn diverging_iterables_still_transfer_control() {
    let f = Fixture::new("memobits-diverging-range");
    project(
        &f,
        "diverging-range",
        r#"
fn early() -> u32 { loop i in { return 20; } { } 0 }
fn jump() -> u32 {
    loop outer: {
        loop i in { break outer; } reversed { }
        return 0;
    }
    22
}
fn main() -> u32 { early() + jump() }
"#,
    );
    run_main(&f, "diverging.wasm", 42);
}
