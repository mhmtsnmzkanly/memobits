//! F1: method calls with aggregate arguments, heap String call results used
//! directly, hexadecimal / binary / octal literals with `_` separators, and
//! the single diagnostic for a misplaced `Self`.
//!
//! Every runtime check runs from source and from the standalone Wasm
//! artifact (same result, empty stderr). The stress programs run under a Wasm
//! memory capped to the initial size plus one page, so a block that a staged
//! call result, a method argument or an early return leaves behind makes them
//! trap; mutated programs that keep the value prove the cap bites.

#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;
use common::Fixture;
use std::{fs, process::Output};

fn make_fixture() -> Fixture {
    app_fixture("memobits-f1-followups", "f1")
}

// ---- capped Wasm memory ----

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

// ---- method calls with aggregate arguments ----

const METHOD_ARGS: &str = include_str!("fixtures/f1_followups/method_args.mb");

#[test]
fn method_calls_take_aggregate_arguments_like_function_calls() {
    // Hand-computed per call: 5 + 1 + 6 + 9 + 5 + 8 + 5 + 7 + 11 + 9 + 6 + 13
    // + 4 + 2 + 12 + 10 (the running total is 113).
    assert_eq!(make_fixture().result(METHOD_ARGS), "Result: i32(113)");
}

#[test]
fn method_argument_diagnostics_match_function_calls() {
    let f = make_fixture();
    let prelude = "type Pair { a: i32, b: i32 }\ntype Q { v: i32 }\nextend Q {\n    \
        fn eat(borrow self, r: Pair) -> i32 { r.a }\n    \
        fn look(borrow self, r: borrow Pair) -> i32 { r.a }\n    fn bump(share self, r: share Pair) { r.a = self.v; }\n}\n";
    for (body, code, text) in [
        (
            "let q := Q { v: 1 }; let r := Pair { a: 1, b: 2 }; let n := q.eat(r) + r.a; n",
            "BE001",
            "unavailable after a move",
        ),
        ("let q := Q { v: 1 }; q.eat(5)", "TE002", "expected Pair"),
        (
            "let q := Q { v: 1 }; let r := Pair { a: 1, b: 2 }; q.look(r)",
            "TE017",
            "does not match the borrow parameter access",
        ),
        (
            "var q := Q { v: 1 }; let r := Pair { a: 1, b: 2 }; q.bump(r.borrow())",
            "TE017",
            "does not match the share parameter access",
        ),
        (
            "let q := Q { v: 1 }; q.eat(Pair { a: 1, b: 2 }, 3)",
            "TE010",
            "expected 1 method arguments",
        ),
    ] {
        f.rejects(
            &format!("{prelude}fn main() -> i32 {{ {body} }}\n"),
            code,
            text,
        );
    }
}

// ---- heap String and owner call results used directly ----

const CALL_RESULTS: &str = include_str!("fixtures/f1_followups/call_results.mb");

#[test]
fn heap_string_call_results_work_in_every_value_position() {
    // xs: 4 + 4 + 2 = 10; x = 4 + 4 = 8; arr 8; tup 4 + 1; opt 4; lab 4;
    // pair 4 + 7; big 4; labels 4; some_label 4; calls 4 + 4 + 4; dup 8;
    // t2 4 + 2; k 4; picked 4.
    assert_eq!(make_fixture().result(CALL_RESULTS), "Result: i32(96)");
}

#[test]
fn call_result_forms_in_a_function_tail_and_return() {
    let source = include_str!("fixtures/f1_followups/tail_and_return.mb");
    assert_eq!(make_fixture().result(source), "Result: i32(16)");
}

const STRESS_ITERATIONS: u32 = 4_096;
const STRESS_BYTES: u32 = 4_096;

fn call_result_stress(clear: &str) -> String {
    let text = "x".repeat(STRESS_BYTES as usize);
    format!(
        r#"use alloc::List;
type Label {{ text: string }}
type Q {{ v: u32 }}
extend Q {{
    fn eat(borrow self, s: string, early: bool) -> u32 {{
        if early {{ return 1; }}
        self.v + s.len() as u32
    }}
    fn eat_label(borrow self, l: Label, early: bool) -> u32 {{
        if early {{ return 2; }}
        l.text.len() as u32
    }}
}}
fn big() -> string {{ let s := "{text}".concat(""); s }}
fn pass() -> string {{ big() }}
fn pass2(early: bool) -> string {{ if early {{ return big(); }} pass() }}
fn label() -> Label {{ Label {{ text: big() }} }}
fn label2() -> Label {{ label() }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    var xs: List<string> = [];
    let q := Q {{ v: 1 }};
    loop {{
        if i == {STRESS_ITERATIONS} {{ break; }}
        let early := i % 2 == 0;
        total += q.eat(pass2(early), early);
        total += q.eat_label(label2(), early);
        xs.push(pass());
        xs.push(big());
        let a := [pass(), big()];
        let t := (pass(), 1);
        var x := big();
        x = pass();
        x.push_str(pass());
        let some: string? = Some(pass());
        total += match some {{ Some(text) => text.len() as u32 - {STRESS_BYTES}, None => 1 }};
        total += a[0].len() as u32 + t.0.len() as u32 + x.len() as u32 + xs.len() as u32;
        {clear}
        i += 1;
    }}
    total
}}
"#
    )
}

#[test]
fn staged_call_results_and_method_arguments_release_exactly_under_the_cap() {
    let (_f, output) = run_capped(&call_result_stress("xs.clear();"));
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let mut expected: u32 = 0;
    for i in 0..STRESS_ITERATIONS {
        expected += if i % 2 == 0 {
            3
        } else {
            1 + STRESS_BYTES + STRESS_BYTES
        };
        expected += 4 * STRESS_BYTES + 2;
    }
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        format!("Result: i32({expected})")
    );
}

#[test]
fn mutation_check_keeping_pushed_call_results_exhausts_the_capped_memory() {
    // Without `xs.clear()` the staged results stay alive in the List, so the
    // same program must trap: the cap above really measures the cleanup.
    let (_f, kept) = run_capped(&call_result_stress(""));
    assert!(!kept.status.success(), "{kept:?}");
    assert!(
        String::from_utf8_lossy(&kept.stderr).contains("guest heap allocation failed"),
        "{}",
        String::from_utf8_lossy(&kept.stderr)
    );
}

// ---- integer literals ----

#[test]
fn radix_literals_and_separators_at_every_width() {
    // Each row: a typed `let`, the literal and the decimal it must equal.
    let rows: &[(&str, &str, &str)] = &[
        ("u8", "0xFF", "255"),
        ("u8", "0XfF", "255"),
        ("u8", "0b1111_1111", "255"),
        ("u8", "0o377", "255"),
        ("u8", "1_0", "10"),
        ("i8", "0x7F", "127"),
        ("i8", "-0x80", "-128"),
        ("i8", "-0b1000_0000", "-128"),
        ("i8", "-0o200", "-128"),
        ("u16", "0xFFFF", "65535"),
        ("u16", "0b1111_1111_1111_1111", "65535"),
        ("u16", "0o177_777", "65535"),
        ("i16", "0x7FFF", "32767"),
        ("i16", "-0x8000", "-32768"),
        ("u32", "0xFFFF_FFFF", "4294967295"),
        ("u32", "0o37_777_777_777", "4294967295"),
        ("u32", "4_294_967_295", "4294967295"),
        ("i32", "0x7FFF_FFFF", "2147483647"),
        ("i32", "-0x8000_0000", "-2147483648"),
        (
            "i32",
            "-0b1000_0000_0000_0000_0000_0000_0000_0000",
            "-2147483648",
        ),
        ("u64", "0xFFFF_FFFF_FFFF_FFFF", "18446744073709551615"),
        (
            "u64",
            "0o1_777_777_777_777_777_777_777",
            "18446744073709551615",
        ),
        ("i64", "0x7FFF_FFFF_FFFF_FFFF", "9223372036854775807"),
        ("i64", "-0x8000_0000_0000_0000", "-9223372036854775808"),
        ("u32", "0x0", "0"),
        ("u32", "0b0", "0"),
        ("u32", "0x00_00", "0"),
        ("u32", "1__000", "1000"),
        ("u32", "0xDEAD__BEEF", "3735928559"),
    ];
    let mut body = String::new();
    for (index, (ty, literal, decimal)) in rows.iter().enumerate() {
        body.push_str(&format!(
            "    let v{index}: {ty} = {literal};\n    let w{index}: {ty} = {decimal};\n    \
             if v{index} != w{index} {{ return {}; }}\n",
            index + 1
        ));
    }
    let source = format!("fn main() -> i32 {{\n{body}    0\n}}\n");
    assert_eq!(make_fixture().result(&source), "Result: i32(0)");
}

#[test]
fn literals_in_floats_consts_patterns_and_untyped_contexts() {
    let source = include_str!("fixtures/f1_followups/literals_in_contexts.mb");
    // 5 const flags, the array element (12 - 11), `rep`, the pattern rows, the signed
    // rows, 3 float flags, `widened` and 16 + 2 + 8 + 10.
    let expected = 5 + 1 + 2 + (1 + 20 + 300 + 4000 + 50000) + (1 + 20 + 300) + 3 + 1 + 36;
    assert_eq!(
        make_fixture().result(source),
        format!("Result: i32({expected})")
    );
}

#[test]
fn malformed_numeric_literals_are_lexer_errors() {
    let f = make_fixture();
    for (literal, text) in [
        ("0x", "expected hexadecimal digits after `0x`"),
        ("0b", "expected binary digits after `0b`"),
        ("0o", "expected octal digits after `0o`"),
        ("0x_1", "not allowed directly after `0x`"),
        ("0b_1", "not allowed directly after `0b`"),
        ("0xG", "invalid digit 'G' in hexadecimal literal"),
        ("0b12", "invalid digit '2' in binary literal"),
        ("0o8", "invalid digit '8' in octal literal"),
        ("0xFF_u128", "invalid numeric literal suffix `u128`"),
        ("0x1_", "must be followed by a digit"),
        ("1_", "must be followed by a digit"),
        ("1_000_", "must be followed by a digit"),
        ("1.5_", "must be followed by a digit"),
        ("1e5_", "must be followed by a digit"),
        ("1e_5", "expected exponent digits"),
        (
            "0x1_0000_0000_0000_0000_0000_0000_0000_0000",
            "hexadecimal literal is too large",
        ),
    ] {
        f.rejects(
            &format!("fn main() -> i32 {{ let x := {literal}; 0 }}\n"),
            "SE001",
            text,
        );
    }
}

#[test]
fn radix_literals_keep_the_contextual_range_checks() {
    let f = make_fixture();
    for (ty, literal) in [
        ("u8", "0x100"),
        ("u8", "0b1_0000_0000"),
        ("i8", "0x80"),
        ("i8", "-0x81"),
        ("u16", "0o200_000"),
        ("i32", "0x8000_0000"),
        ("u32", "0x1_0000_0000"),
        ("i64", "0x8000_0000_0000_0000"),
        ("u64", "0x1_0000_0000_0000_0000"),
    ] {
        let stderr = f.rejects(
            &format!("fn main() -> i32 {{ let x: {ty} = {literal}; 0 }}\n"),
            "TE008",
            "integer literal does not fit",
        );
        assert!(stderr.contains(ty), "{ty} {literal}: {stderr}");
    }
}

// ---- misplaced `Self` ----

#[test]
fn a_misplaced_self_reports_only_se002() {
    let f = make_fixture();
    for source in [
        "type Cell { next: Self }\nfn main() -> i32 { 0 }\n",
        "const C: Self = 1;\nfn main() -> i32 { 0 }\n",
        "fn id(x: Self) -> i32 { 0 }\nfn main() -> i32 { 0 }\n",
    ] {
        let stderr = f.rejects(source, "SE002", "only available inside an `extend` block");
        assert!(!stderr.contains("NE003"), "{source}\n{stderr}");
        assert!(
            !stderr.contains("unknown type 'Self'"),
            "{source}\n{stderr}"
        );
        // A constant's type is checked separately (TE017), so only the
        // declaration and parameter forms are exactly one diagnostic.
        if !source.starts_with("const") {
            assert_eq!(stderr.matches("error[").count(), 1, "{source}\n{stderr}");
        }
    }
    // An ordinary unknown type is still NE003.
    f.rejects(
        "fn id(x: Missing) -> i32 { 0 }\nfn main() -> i32 { 0 }\n",
        "NE003",
        "unknown type 'Missing'",
    );
}

// ---- LANG-13: numeric literal suffixes and `char as u32` ----

#[test]
fn suffixed_literals_and_char_as_u32_execute_in_source_and_wasm() {
    let source = r#"
const BASE: u64 = 1_000_u64 + 24;
const CHAR_A: u32 = 'A' as u32;
const BYTE_MASK: u8 = 0xFF_u8;

fn classify(n: u32) -> u32 {
    match n {
        0u32 => 10u32,
        1u32..=5u32 => 20u32,
        _ => 30u32,
    }
}

fn main() -> i64 {
    var total := 0u64;
    loop i in 0u32..6 {
        total += i as u64;
    }
    loop j in 0..4u32 {
        total += j as u64;
    }
    let min_i8 := -128i8;
    let half := 1f32 / 2.0f32;
    let emoji := '😀' as u32;
    let sum: u64 = BASE
        + total
        + CHAR_A as u64
        + BYTE_MASK as u64
        + classify(3u32) as u64
        + (min_i8 as i32 + 128) as u64
        + (half * 4.0f32) as u64
        + emoji as u64;
    sum as i64
}
"#;
    // BASE = 1024, total = (0+1+2+3+4+5) + (0+1+2+3) = 21, CHAR_A = 65,
    // BYTE_MASK = 255, classify(3) = 20, min_i8+128 = 0, half*4 = 2, emoji = 0x1F600 (128512)
    let expected: i64 = (1024 + 21 + 65 + 255 + 20) + 2 + 0x1F600;
    assert_eq!(
        make_fixture().result(source),
        format!("Result: i64({expected})")
    );
}

#[test]
fn suffixed_literals_and_char_casts_reject_invalid_forms() {
    let f = make_fixture();
    f.rejects(
        "fn main() -> i32 { let x: i32 = 1u64; x }\n",
        "TE002",
        "expected i32, found u64",
    );
    f.rejects(
        "fn main() -> i32 { let x := 256u8; x as i32 }\n",
        "TE008",
        "integer literal does not fit u8",
    );
    f.rejects(
        "fn main() -> i32 { let x := -1u32; x as i32 }\n",
        "TE007",
        "negation requires a signed numeric type",
    );
    f.rejects(
        "const BAD: u32 = -1u32;\nfn main() -> u32 { BAD }\n",
        "TE007",
        "negation requires a signed numeric type",
    );
    f.rejects(
        "const BAD: u8 = 'A' as u8;\nfn main() -> u8 { BAD }\n",
        "TE007",
        "numeric casts require",
    );
    f.rejects(
        "fn main() -> u8 { 'A' as u8 }\n",
        "TE007",
        "numeric casts require",
    );
    f.rejects(
        "fn main() -> char { 65u32 as char }\n",
        "TE007",
        "numeric casts require",
    );
}

#[test]
fn payload_enums_keep_move_and_equality_rules() {
    let f = make_fixture();
    f.rejects(
        "type P = enum [A, B(i32)];\nfn main() -> i32 { let a := P::A; let b := a; let c := a; 0 }\n",
        "BE001",
        "unavailable after a move",
    );
    f.rejects(
        "type P = enum [A, B(i32)];\nfn main() -> i32 { let a := P::A; let b := P::A; if a == b { 1 } else { 0 } }\n",
        "TE007",
        "enums without a visible PartialEq",
    );
}

#[test]
fn only_string_literals_skip_the_borrow_conversion() {
    let f = make_fixture();
    f.rejects(
        "fn say(text: borrow string) -> u32 { text.len() }\nfn main() -> u32 { say(\"a\".concat(\"b\")) }\n",
        "TE017",
        "concat requires",
    );
    f.rejects(
        "fn say(text: share string) {}\nfn main() -> u32 { say(\"a\"); 0 }\n",
        "TE017",
        "argument does not match the share parameter access",
    );
}

#[test]
fn artifacts_carry_relative_trap_paths_and_strip_drops_them() {
    let f = make_fixture();
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := 2147483647; let b := a + 1; b }\n",
    );
    let build = f.run(&["build", "--core", "--output", "located.wasm"]);
    assert!(build.status.success());
    let located = fs::read(f.0.join("located.wasm")).unwrap();
    let root = f.0.to_string_lossy().into_owned();
    assert!(
        !String::from_utf8_lossy(&located).contains(&root),
        "artifact must not embed the build directory"
    );
    let run = f.run(&["run", "located.wasm"]);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        stderr.contains("RE007") && stderr.contains("app.mb:1:"),
        "{stderr}"
    );
    let strip = f.run(&["build", "--core", "--strip", "--output", "stripped.wasm"]);
    assert!(strip.status.success());
    let stripped = fs::read(f.0.join("stripped.wasm")).unwrap();
    assert!(stripped.len() < located.len());
    assert_eq!(
        stripped,
        memobits_runtime::without_custom_section(&located, memobits_runtime::TRAP_SECTION)
    );
    assert!(!String::from_utf8_lossy(&stripped).contains("memobits.traps"));
    let run = f.run(&["run", "stripped.wasm"]);
    assert!(String::from_utf8_lossy(&run.stderr).contains("trapped"));
}

#[test]
fn char_from_u32_checks_its_call_shape() {
    let f = make_fixture();
    f.rejects(
        "fn main() -> i32 { let c := char::from_u32(1i64); 0 }\n",
        "TE002",
        "expected u32, found i64",
    );
    f.rejects(
        "fn main() -> i32 { let c := char::from_u32(1, 2); 0 }\n",
        "TE010",
        "char::from_u32 takes 1 argument",
    );
    f.rejects(
        "fn main() -> i32 { let c := char::nope(1); 0 }\n",
        "ME003",
        "module 'char'",
    );
    f.rejects(
        "fn main() -> i32 { let c := 65u32 as char; 0 }\n",
        "TE007",
        "numeric casts require",
    );
}

#[test]
fn float_shorthand_has_fixed_single_precision() {
    let fixture = make_fixture();
    assert_eq!(
        fixture.result(
            "const HALF: f32 = 5e-1f; fn main() -> i32 { let n := 16777217f; assert(n == 16777216f32); ((1.5f - HALF) * 42_f) as i32 }"
        ),
        "Result: i32(42)"
    );
    fixture.rejects(
        "fn main() -> f64 { 1.5f }\n",
        "TE002",
        "expected f64, found f32",
    );
}
