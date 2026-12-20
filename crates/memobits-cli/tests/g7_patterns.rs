//! G7: literal, constant, or- and guarded patterns end to end.
//!
//! Every runtime check runs from source and from the standalone Wasm
//! artifact (same result, empty stderr). The owned-guard stress runs under a
//! Wasm memory capped to the initial size plus one page, so any block that a
//! failed guard, an or-pattern leaf or an early return leaves behind makes it
//! trap; a mutated program that keeps the bound payload proves the cap bites.

#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;
use common::Fixture;
use std::{fs, process::Output};

fn make_fixture() -> Fixture {
    app_fixture("memobits-g7-patterns", "g7")
}

const LITERAL_KINDS: &str = include_str!("fixtures/g7_patterns/literal_kinds.mb");

const NESTED_LITERALS: &str = include_str!("fixtures/g7_patterns/nested_literals.mb");

const OR_PATTERNS: &str = include_str!("fixtures/g7_patterns/or_patterns.mb");

const GUARDS: &str = include_str!("fixtures/g7_patterns/guards.mb");

const CONST_MAIN: &str = include_str!("fixtures/g7_patterns/const_main.mb");

const CONST_LIMITS: &str = include_str!("fixtures/g7_patterns/const_limits.mb");

const STRESS_TEMPLATE: &str = r#"
type Msg [ Text(string), Nil ]
fn judge(m: Msg, early: bool, limit: u32) -> u32 {
    if early { return 1; }
    match m {
        Msg::Text("ab") | Msg::Text("cd") => 7,
        Msg::Text(s) if s.len() > limit => s.len(),
        Msg::Text(_) => 9,
        Msg::Nil => 11,
    }
}
fn pair(t: (string, string), early: bool) -> u32 {
    if early { return 2; }
    match t {
        (a, b) if a.len() == b.len() => a.len() + b.len(),
        (a, _) => a.len(),
    }
}
fn maybe(o: string?, early: bool, limit: u32) -> u32 {
    if early { return 3; }
    match o {
        Some("ab") => 1,
        Some(s) if s.len() > limit => s.len(),
        Some(_) => 2,
        None => 5,
    }
}
fn pack(text: string, kind: u32) -> string? ! Error {
    if kind == 2 { return Err(Error { code: 4 }); }
    if kind == 1 { return Ok(None); }
    let some: string? = Some(text);
    let result: string? ! Error = Ok(some);
    result
}
fn nested(r: string? ! Error, early: bool) -> u32 {
    if early { return 4; }
    match r {
        Ok(Some(s)) if s.len() > 4000 => 1,
        Ok(Some(s)) => s.len(),
        Ok(None) => 7,
        Err(e) if e.code == 4 => 8,
        Err(e) => e.code,
    }
}
fn main() -> u32 {
    var i: u32 = 0;
    var total: u32 = 0;
    loop {
        if i == ITERATIONS { break; }
        let early := i % 2 == 0;
        let kind := (i / 2) % 4;
        let a := "TEXT".concat("");
        let b := "ab".concat("");
        let c := "TEXT".concat("");
        if kind == 0 {
            total += judge(Msg::Text(a), early, 4000);
            total += judge(Msg::Text(b), early, 4000);
        } else if kind == 1 {
            total += pair((a, b), early);
            let b2 := "cd".concat("");
            total += pair((b2, c), early);
        } else if kind == 2 {
            total += maybe(Some(a), early, 4000);
            total += maybe(Some(b), early, 4000);
            let none: string? = None;
            total += maybe(none, early, 4000);
        } else {
            let r1 := pack(a, 0);
            total += nested(r1, early);
            let r2 := pack(b, 0);
            total += nested(r2, early);
            let r3 := pack(c, 1);
            total += nested(r3, early);
            let z := "zz".concat("");
            let r4 := pack(z, 2);
            total += nested(r4, early);
        }
        i += 1;
    }
    total
}
"#;

#[test]
fn literal_patterns_of_every_kind_run_from_source_and_wasm() {
    // Integer widths (including both extremes of each signed type), bool,
    // char and string literals; 16,379 + 1,106.
    assert_eq!(make_fixture().result(LITERAL_KINDS), "Result: i32(17485)");
}

#[test]
fn literals_nest_in_variants_tuples_and_static_or_heap_strings() {
    assert_eq!(make_fixture().result(NESTED_LITERALS), "Result: i32(55515)");
}

#[test]
fn integer_range_patterns_partition_values_and_check_coverage() {
    let f = make_fixture();
    let source = r#"
fn bucket(value: i8) -> u32 {
    match value {
        -128..=-120 => 1,
        -119..0 => 2,
        0..=100 => 3,
        101..=127 => 4,
    }
}

fn nested(value: (u8, bool)) -> u32 {
    match value {
        (0..=63, false) => 5,
        (0..=63, true) => 6,
        (64..=255, false) => 7,
        (64..=255, true) => 8,
    }
}
fn main() -> i32 {
    bucket(-128) as i32 + bucket(-1) as i32 + bucket(0) as i32
        + bucket(127) as i32 + nested((63, true)) as i32
        + nested((64, false)) as i32
}
"#;
    assert_eq!(f.result(source), "Result: i32(23)");

    let unreachable = f.rejects(
        "fn main() -> i32 { let value: u8 = 4; match value { 0..=10 => 1, 3..=7 => 2, _ => 0 } }",
        "TE032",
        "unreachable",
    );
    assert!(unreachable.contains("3..=7"), "{unreachable}");
    f.rejects(
        "fn main() -> i32 { let value: u8 = 4; match value { 0..=10 => 1, 12..=255 => 2 } }",
        "TE031",
        "literal patterns do not cover",
    );
}

#[test]
fn float_patterns_match_ieee_values_and_require_a_fallback() {
    let source = r#"
const TARGET: f64 = 3.25;
fn classify64(value: f64) -> i32 {
    match value {
        -0.0 => 1,
        TARGET => 2,
        3.5 => 3,
        _ => 4,
    }
}
fn classify32(value: f32) -> i32 {
    match value {
        1.25 => 5,
        -2.5 => 6,
        _ => 7,
    }
}
fn main() -> i32 {
    classify64(0.0) + classify64(3.5) + classify64(9.0) + classify64(3.25)
        + classify32(1.25) + classify32(-2.5) + classify32(0.0)
}
"#;
    assert_eq!(make_fixture().result(source), "Result: i32(28)");

    make_fixture().rejects(
        "fn main() -> i32 { let x: f64 = 2.0; match x { 2.0 => 1, 2.00 => 2, _ => 0 } }",
        "TE032",
        "unreachable",
    );
    make_fixture().rejects(
        "fn main() -> i32 { let x: f64 = -0.0; match x { 0.0 => 1, -0.0 => 2, _ => 0 } }",
        "TE032",
        "unreachable",
    );
    make_fixture().rejects(
        "fn main() -> i32 { let x: f64 = 2.0; match x { 2.0 => 1 } }",
        "TE031",
        "literal patterns do not cover",
    );
    make_fixture().rejects(
        "fn main() -> i32 { let x: f64 = 2.0; match x { 2 => 1, _ => 0 } }",
        "TE030",
        "integer pattern",
    );
}

#[test]
fn struct_patterns_match_selected_fields_and_release_unmentioned_owners() {
    let source = r#"
type Point { x: i32, y: i32 }
type Envelope { point: Point, tag: u32 }
type Label { text: string, code: i32 }
type GenericPoint<T> { x: T }

fn classify(point: Point) -> i32 {
    match point {
        Point { x: 40, y: 2 } => 1,
        Point { y: 2, .. } => 2,
        Point { .. } => 3,
    }
}

fn nested(value: Envelope) -> i32 {
    match value {
        Envelope { point: Point { x: 40, .. }, .. } => 4,
        _ => 5,
    }
}
fn borrowed(point: borrow Point) -> i32 {
    match point {
        Point { x: 40, .. } => 6,
        _ => 7,
    }
}
fn discard_owner(label: Label) -> i32 {
    match label {
        Label { code: 42, .. } => 8,
        _ => 9,
    }
}
fn generic(point: GenericPoint<i32>) -> i32 {
    match point {
        GenericPoint<i32> { x: 10, .. } => 10,
        _ => 0,
    }
}
fn main() -> i32 {
    let point := Point { x: 40, y: 2 };
    let other := Point { x: 3, y: 4 };
    let nested_point := Point { x: 40, y: 2 };
    let borrow_point := Point { x: 40, y: 2 };
    let envelope := Envelope { point: nested_point, tag: 0 };
    let label := Label { text: "owned".concat(""), code: 42 };
    classify(point) + classify(other) + nested(envelope)
        + borrowed(borrow_point.borrow()) + discard_owner(label)
        + generic(GenericPoint<i32> { x: 10 })
}
"#;
    assert_eq!(make_fixture().result(source), "Result: i32(32)");

    let duplicate = make_fixture().rejects(
        "type Point { x: i32 } fn main(p: Point) -> i32 { match p { Point { x, x: _ } => x } }",
        "TE030",
        "more than once",
    );
    assert!(duplicate.contains("field 'x'"), "{duplicate}");

    let incomplete = make_fixture().rejects(
        "type Point { x: i32, y: i32 } fn main(p: Point) -> i32 { match p { Point { x } => x } }",
        "TE030",
        "missing y",
    );
    assert!(incomplete.contains("without `..`"), "{incomplete}");
    make_fixture().rejects(
        "type Point { x: i32 } fn main(p: Point) -> i32 { match p { Point { absent: _ , .. } => 0 } }",
        "TE030",
        "no field 'absent'",
    );
}

#[test]
fn struct_patterns_release_ignored_owner_fields_under_a_memory_cap() {
    let text = "x".repeat(1024);
    let source = format!(
        r#"type Label {{ text: string, code: u32 }}
fn score(label: Label) -> u32 {{
    match label {{ Label {{ code: 42, .. }} => 1, _ => 0 }}
}}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop {{
        if i == {ITERATIONS} {{ break; }}
        let text := "{text}".concat("");
        total += score(Label {{ text: text, code: 42 }});
        i += 1;
    }}
    total
}}
"#
    );
    let (_fixture, output) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        format!("Result: i32({ITERATIONS})")
    );
}

#[test]
fn at_bindings_bind_the_matched_value_and_check_the_nested_pattern() {
    let f = make_fixture();
    assert_eq!(
        f.result(include_str!("fixtures/g7_patterns/at_patterns.mb")),
        "Result: i32(42)"
    );
    let diagnostic = f.rejects(
        "type Pair [ Pair(i32, i32), Empty ] fn main() -> i32 { let value := Pair::Pair(1, 2); match value { whole @ Pair::Pair(a, b) => a + b, Pair::Empty => 0 } }",
        "TE017",
        "owned non-primitive",
    );
    assert!(diagnostic.contains("in-place match"), "{diagnostic}");
}

#[test]
fn string_scrutinees_are_compared_in_place_and_not_moved() {
    // `heap` keeps its storage after matching; the match compares bytes.
    assert_eq!(
        make_fixture().result(include_str!(
            "fixtures/g7_patterns/string_match_preserves_owner.mb"
        )),
        // heap: 1 + 3; other: (4 + 4) * 10; empty: (3 + 0) * 100
        "Result: u32(384)"
    );
}

#[test]
fn or_patterns_bind_the_same_names_at_any_depth() {
    assert_eq!(make_fixture().result(OR_PATTERNS), "Result: i32(141302426)");
}

#[test]
fn guards_fall_through_and_see_the_bindings() {
    // Includes a guard that would trap (division by zero) if it ran for an
    // arm whose pattern did not match.
    assert_eq!(make_fixture().result(GUARDS), "Result: i32(711841)");
}

#[test]
fn constants_are_patterns_and_repeat_counts_take_any_const_name() {
    let f = make_fixture();
    f.write("src/limits.mb", CONST_LIMITS);
    assert_eq!(f.result(CONST_MAIN), "Result: i32(5446)");
}

#[test]
fn a_variant_of_the_matched_enum_wins_over_a_constant_of_the_same_name() {
    let f = make_fixture();
    assert_eq!(
        f.result(include_str!(
            "fixtures/g7_patterns/variant_constant_name.mb"
        )),
        "Result: i32(2130)"
    );
}

#[test]
fn guarded_arms_do_not_count_for_exhaustiveness() {
    let f = make_fixture();
    let text = f.rejects(
        "fn main() -> i32 { match true { true => 1, false if 1 > 2 => 2 } }",
        "TE031",
        "missing `false`",
    );
    assert!(text.contains("`if` guard do not count"), "{text}");
    f.rejects(
        "fn main() -> i32 { match Some(1) { Some(n) if n > 0 => n, None => 0 } }",
        "TE031",
        "missing `Some(_)`",
    );
    // With an unguarded fallback the same arms are exhaustive.
    f.write(
        "src/app.mb",
        "fn main() -> i32 { match Some(1) { Some(n) if n > 0 => n, Some(_) => 5, None => 0 } }",
    );
    assert!(f.run(&["check"]).status.success());
}

#[test]
fn literal_domains_are_infinite_except_bool() {
    let f = make_fixture();
    f.rejects(
        "fn main() -> i32 { match 3 { 1 => 1, 2 => 2 } }",
        "TE031",
        "add a `_` arm or a binding arm",
    );
    f.rejects(
        "fn main() -> i32 { match 'a' { 'a' => 1, 'b' => 2 } }",
        "TE031",
        "add a `_` arm",
    );
    f.rejects(
        "fn main() -> i32 { match \"a\" { \"a\" => 1 } }",
        "TE031",
        "add a `_` arm",
    );
    f.rejects(
        "fn main() -> i32 { match (true, 1) { (true, 1) => 1, (false, _) => 2, (true, 2) => 3 } }",
        "TE031",
        "missing `(true, _)`",
    );
    f.rejects(
        "fn main() -> i32 { match true { true => 1 } }",
        "TE031",
        "missing `false`",
    );
    // `true` and `false` cover bool; a binding covers any literal domain.
    for source in [
        "fn main() -> i32 { match true { true => 1, false => 2 } }",
        "fn main() -> i32 { match 3 { 1 => 1, n => n } }",
        "fn main() -> i32 { match (true, 1) { (true, 1) => 1, (true, _) => 3, (false, _) => 2 } }",
    ] {
        f.write("src/app.mb", source);
        let check = f.run(&["check"]);
        assert!(
            check.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&check.stderr)
        );
    }
}

#[test]
fn unreachable_arms_are_rejected() {
    let f = make_fixture();
    f.rejects(
        "fn main() -> i32 { match 3 { 1 => 1, 1 => 3, _ => 2 } }",
        "TE032",
        "pattern `1` is already matched",
    );
    f.rejects(
        "fn main() -> i32 { match 3 { _ => 1, 1 => 3 } }",
        "TE032",
        "earlier `_` arm",
    );
    f.rejects(
        "fn main() -> i32 { match 3 { n => 1, 1 => 3 } }",
        "TE032",
        "earlier `_` arm",
    );
    f.rejects(
        "fn main() -> i32 { match true { true => 1, false => 2, true => 3 } }",
        "TE032",
        "already matched",
    );
    f.rejects(
        "fn main() -> i32 { match 3 { 1 | 2 => 1, 2 => 3, _ => 2 } }",
        "TE032",
        "pattern `2`",
    );
    f.rejects(
        "fn main() -> i32 { match 3 { _ => 1, x if x > 0 => 2 } }",
        "TE032",
        "earlier `_` arm",
    );
    // A guarded earlier arm does not make a later arm unreachable.
    f.write(
        "src/app.mb",
        "fn main() -> i32 { match 3 { x if x > 5 => 1, 3 => 2, _ => 3 } }",
    );
    assert!(f.run(&["check"]).status.success());
}

#[test]
fn literal_and_constant_patterns_must_have_the_scrutinee_type() {
    let f = make_fixture();
    f.rejects(
        "fn main() -> i32 { match 3 { \"a\" => 1, _ => 2 } }",
        "TE030",
        "string literal",
    );
    f.rejects(
        "fn main() -> i32 { match true { 1 => 1, _ => 2 } }",
        "TE030",
        "is an integer, but the value being matched has type 'bool'",
    );
    f.rejects(
        "fn main() -> i32 { match 'a' { \"a\" => 1, _ => 2 } }",
        "TE030",
        "type 'char'",
    );
    f.rejects(
        "fn main() -> i32 { match 1.5 { 1 => 1, _ => 2 } }",
        "TE030",
        "type 'f64'",
    );
    f.rejects(
        "fn main() -> i32 { let x: u8 = 3; match x { 300 => 1, _ => 2 } }",
        "TE030",
        "does not fit u8",
    );
    f.rejects(
        "fn main() -> i32 { let x: u8 = 3; match x { -1 => 1, _ => 2 } }",
        "TE030",
        "does not fit u8",
    );
    f.rejects(
        "const K: u8 = 3;\nfn main() -> i32 { let x: i32 = 3; match x { K => 1, _ => 2 } }",
        "TE030",
        "type 'i32'",
    );
    f.rejects(
        "fn main() -> i32 { match \"a\" { \"{x}\" => 1, _ => 2 } }",
        "SE002",
        "placeholders",
    );
}

#[test]
fn or_pattern_alternatives_must_agree_on_names_and_types() {
    let f = make_fixture();
    f.rejects(
        "type E [ A(i32), B(i32) ]\nfn main() -> i32 { let e := E::A(1); match e { E::A(x) | E::B(_) => 1 } }",
        "TE030",
        "must bind the same names",
    );
    f.rejects(
        "type E [ A(i32), B(string), C ]\nfn main() -> i32 { let e := E::A(1); match e { E::A(x) | E::B(x) => 1, E::C => 2 } }",
        "TE030",
        "same type",
    );
    f.rejects(
        "fn main() -> i32 { match (1, 2) { (a, 1) | (1, a) | (b, 3) => 1, _ => 2 } }",
        "TE030",
        "must bind the same names",
    );
    f.rejects(
        "fn main() -> i32 { match (1, 2) { (a, a) | (a, 3) => 1, _ => 2 } }",
        "TE030",
        "more than once",
    );
}

#[test]
fn guards_must_be_bool_and_see_only_their_arms_bindings() {
    let f = make_fixture();
    f.rejects(
        "fn main() -> i32 { match 3 { x if x + 1 => 1, _ => 2 } }",
        "TE002",
        "expected bool",
    );
    f.rejects(
        "fn main() -> i32 { match 3 { 1 if q > 0 => 1, _ => 2 } }",
        "NE001",
        "unknown name 'q'",
    );
    f.rejects(
        "fn main() -> i32 { match Some(3) { Some(a) => a, None if a > 0 => 1, None => 2 } }",
        "NE001",
        "unknown name 'a'",
    );
}

#[test]
fn unsupported_shapes_are_reported_not_miscompiled() {
    let f = make_fixture();
    // F2 lifted the guard and literal limits for String-owning tuples inside an
    // enum payload (see f2_payloads.rs): both programs now build and run.
    assert_eq!(
        f.result("type Msg [ Pair((string, u32)), Nil ]\nfn text() -> string { let t := \"abc\".concat(\"\"); t }\nfn f(m: Msg) -> u32 { match m { Msg::Pair((s, n)) if n > 2 => n, Msg::Pair((s, _)) => s.len() as u32, Msg::Nil => 3 } }\nfn main() -> i32 { let m := Msg::Pair((text(), 5)); f(m) as i32 }"),
        "Result: i32(5)"
    );
    assert_eq!(
        f.result("type Msg [ Pair((string, u32)), Nil ]\nfn text() -> string { let t := \"abc\".concat(\"\"); t }\nfn f(m: Msg) -> u32 { match m { Msg::Pair((\"abc\", n)) => n, Msg::Pair((s, _)) => s.len() as u32, Msg::Nil => 3 } }\nfn main() -> i32 { let m := Msg::Pair((text(), 5)); f(m) as i32 }"),
        "Result: i32(5)"
    );
    // A whole enum or tuple is not taken by a lone binding.
    f.rejects(
        "fn main() -> i32 { match Some(1) { other => 1 } }",
        "TE030",
        "cannot take a whole enum or tuple",
    );
}

#[test]
fn repeat_counts_name_constants_of_any_spelling() {
    let f = make_fixture();
    assert_eq!(
        f.result(
            "const size: u32 = 4;\nconst Wide: u32 = 2;\nfn main() -> i32 { let a := [3; size]; let b := [1; Wide]; a[3] + b[1] }"
        ),
        "Result: i32(4)"
    );
    f.rejects(
        "fn main() -> i32 { let a := [1; n]; a[0] }",
        "NE001",
        "unknown constant 'n'",
    );
    f.rejects(
        "const n: i32 = 3;\nfn main() -> i32 { let a := [1; n]; a[0] }",
        "TE017",
        "must be a u32 constant",
    );
}

// ---- owned matches with guards under a capped Wasm memory ----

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

/// Lower the memory maximum to one page above the initial size.
fn cap_memory(bytes: &[u8]) -> Vec<u8> {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0");
    let mut module = bytes[..8].to_vec();
    let mut section_start = 8;
    let mut capped = false;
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
            assert!(initial < old_maximum);
            let mut payload = bytes[payload_start..maximum_start].to_vec();
            write_uleb(initial + 1, &mut payload);
            payload.extend_from_slice(&bytes[cursor..section_end]);
            module.push(id);
            write_uleb(payload.len() as u32, &mut module);
            module.extend_from_slice(&payload);
            capped = true;
        }
        section_start = section_end;
    }
    assert!(capped, "Wasm memory section");
    module
}

/// Build `source`, cap its memory and run it; returns the process output.
fn run_capped(source: &str) -> (Fixture, Output) {
    let f = make_fixture();
    f.write("src/app.mb", source);
    let build = f.run(&["build", "--core", "--output", "capped.wasm"]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let path = f.0.join("capped.wasm");
    let original = fs::read(&path).unwrap();
    common::write_rewritten_wasm(&path, cap_memory(&original));
    let output = f.run(&["run", "capped.wasm", "--no-fuel-limit"]);
    (f, output)
}

const ITERATIONS: u32 = 4_096;
const TEXT_BYTES: u32 = 4_096;

#[test]
fn owned_guards_release_every_payload_exactly_once_under_the_cap() {
    let text = "x".repeat(TEXT_BYTES as usize);
    let source = STRESS_TEMPLATE
        .replace("ITERATIONS", &ITERATIONS.to_string())
        .replace("TEXT", &text);
    // Per iteration (even i returns early from every call): see the program.
    let mut expected: u32 = 0;
    for i in 0..ITERATIONS {
        let early = i % 2 == 0;
        let kind = (i / 2) % 4;
        expected += match (early, kind) {
            (true, 0) => 2,
            (true, 1) => 4,
            (true, 2) => 9,
            (true, _) => 16,
            // Text(a) passes the length guard, Text("ab") hits the literal.
            (false, 0) => TEXT_BYTES + 7,
            // The length guard fails for both pairs, so the second arm runs.
            (false, 1) => TEXT_BYTES + 2,
            (false, 2) => TEXT_BYTES + 1 + 5,
            // Guarded `Ok(Some(s))` fails, falls to `Ok(Some(s))`; `Err` guard.
            (false, _) => 1 + 2 + 7 + 8,
        };
    }
    let (_f, output) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        format!("Result: i32({expected})")
    );
}

#[test]
fn mutation_check_keeping_the_bound_payload_exhausts_the_capped_memory() {
    // The same owned guarded match, once releasing the payload when the arm
    // ends and once moving it into a List that lives on. The cap must accept
    // the first and trap on the second, so a leak cannot go unnoticed.
    let text = "x".repeat(TEXT_BYTES as usize);
    let program = |arm: &str| {
        format!(
            r#"use alloc::List;
type Msg [ Text(string), Nil ]
fn main() -> u32 {{
    var keep: List<string> = [];
    var i: u32 = 0;
    var total: u32 = 0;
    loop {{
        if i == {ITERATIONS} {{ break; }}
        let a := "{text}".concat("");
        let m := Msg::Text(a);
        total += match m {{
            Msg::Text("ab") => 7,
            Msg::Text(s) if s.len() > 4000 => {arm},
            Msg::Text(_) => 9,
            Msg::Nil => 11,
        }};
        i += 1;
    }}
    total + keep.len()
}}
"#
        )
    };
    let expected = ITERATIONS * TEXT_BYTES;
    let (_f, released) = run_capped(&program("{ let n := s.len(); n }"));
    assert!(
        released.status.success() && released.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&released.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&released.stdout).trim(),
        format!("Result: i32({expected})")
    );
    let (_f, kept) = run_capped(&program("{ let n := s.len(); keep.push(s); n }"));
    assert!(!kept.status.success(), "{kept:?}");
    assert!(
        String::from_utf8_lossy(&kept.stderr).contains("guest heap allocation failed"),
        "{}",
        String::from_utf8_lossy(&kept.stderr)
    );
}

#[test]
fn or_patterns_with_owned_payloads_and_guards_release_exactly_once_under_the_cap() {
    let text = "x".repeat(TEXT_BYTES as usize);
    let source = format!(
        r#"type Msg [ A(string), B(string), C ]
fn size(m: Msg, early: bool) -> u32 {{
    if early {{ return 1; }}
    match m {{
        Msg::A(s) | Msg::B(s) if s.len() > 4000 => s.len(),
        Msg::A(_) | Msg::B(_) => 2,
        Msg::C => 3,
    }}
}}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop {{
        if i == {ITERATIONS} {{ break; }}
        let early := i % 2 == 0;
        let kind := (i / 2) % 3;
        let a := "{text}".concat("");
        let b := "ab".concat("");
        if kind == 0 {{
            total += size(Msg::A(a), early);
        }} else if kind == 1 {{
            total += size(Msg::B(b), early);
        }} else {{
            total += size(Msg::C, early);
        }}
        i += 1;
    }}
    total
}}
"#
    );
    let mut expected: u32 = 0;
    for i in 0..ITERATIONS {
        expected += match (i % 2 == 0, (i / 2) % 3) {
            (true, _) => 1,
            (false, 0) => TEXT_BYTES,
            (false, 1) => 2,
            (false, _) => 3,
        };
    }
    let (_f, output) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        format!("Result: i32({expected})")
    );
}

#[test]
fn a_heap_string_temporary_scrutinee_is_released_under_the_cap() {
    let text = "x".repeat(TEXT_BYTES as usize);
    let source = format!(
        r#"fn big(n: u32) -> string {{
    let t := "{text}".concat("");
    if n == 0 {{ "zero" }} else {{ t }}
}}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop {{
        if i == {ITERATIONS} {{ break; }}
        let k: u32 = match big(i % 3) {{
            "zero" => 1,
            s if s.len() > 4000 => 2,
            _ => 3,
        }};
        total += k;
        i += 1;
    }}
    total
}}
"#
    );
    let expected: u32 = (0..ITERATIONS)
        .map(|i| if i % 3 == 0 { 1 } else { 2 })
        .sum();
    let (_f, output) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        format!("Result: i32({expected})")
    );
}

#[test]
fn guards_work_with_control_flow_value_sinks_and_borrowed_enums() {
    // `return`/`continue`/`break` in arms and guards, owned string arm
    // values, a `var` scrutinee read again afterwards, and in-place guards
    // over a borrowed enum with String payloads.
    assert_eq!(
        make_fixture().result(include_str!("fixtures/g7_patterns/borrowed_enum_guards.mb")),
        "Result: i32(402197)"
    );
}
