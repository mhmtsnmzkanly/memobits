//! A numeric literal node carries its canonical spelling and, when it differs,
//! the text as written (no side table: diagnostics read it from the node).
use memobits_diagnostics::SourceId;
use memobits_syntax::{parse, ExprKind, ItemKind, StatementKind};

fn first_let_value(source: &str) -> ExprKind {
    let parsed = parse(SourceId(0), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("expected a function")
    };
    match &body.statements[0].kind {
        StatementKind::Binding { value, .. } => value.kind.clone(),
        other => panic!("expected a let, found {other:?}"),
    }
}

#[test]
fn radix_and_separated_literals_keep_what_was_written() {
    for (written, canonical) in [
        ("0x1F", "31"),
        ("0b1000_0001", "129"),
        ("0o17", "15"),
        ("1_000", "1000"),
        ("1_0.5_0", "10.50"),
    ] {
        let ExprKind::Number(number) =
            first_let_value(&format!("fn f() {{ let x := {written}; }}"))
        else {
            panic!("expected a number")
        };
        assert_eq!(number.canonical, canonical, "{written}");
        assert_eq!(number.written(), written);
        assert_eq!(number.written.as_deref(), Some(written));
    }
    // A plain literal has nothing extra to remember.
    let ExprKind::Number(plain) = first_let_value("fn f() { let x := 42; }") else {
        panic!("expected a number")
    };
    assert_eq!(plain.canonical, "42");
    assert_eq!(plain.suffix, None);
    assert_eq!(plain.written, None);
    assert_eq!(plain.written(), "42");
}

#[test]
fn suffixed_numeric_literals_record_suffix_and_written_spelling() {
    for (written, canonical, suffix) in [
        ("1i8", "1", Some("i8")),
        ("2i16", "2", Some("i16")),
        ("3i32", "3", Some("i32")),
        ("4i64", "4", Some("i64")),
        ("5u8", "5", Some("u8")),
        ("6u16", "6", Some("u16")),
        ("7u32", "7", Some("u32")),
        ("8u64", "8", Some("u64")),
        ("9f", "9", Some("f32")),
        ("1.5f", "1.5", Some("f32")),
        ("1e-3_f", "1e-3", Some("f32")),
        ("0x1f", "31", None),
        ("9f32", "9", Some("f32")),
        ("10f64", "10", Some("f64")),
        ("1.5f32", "1.5", Some("f32")),
        ("1_000_u64", "1000", Some("u64")),
        ("1.25_f64", "1.25", Some("f64")),
        ("1e3f32", "1e3", Some("f32")),
        ("0xFFu8", "255", Some("u8")),
        ("0xFF_u8", "255", Some("u8")),
        ("0b1010_u16", "10", Some("u16")),
        ("0o77u32", "63", Some("u32")),
        // `f` is a hex digit, so `0x1f32` is an unsuffixed hex integer.
        ("0x1f32", "7986", None),
    ] {
        let ExprKind::Number(number) =
            first_let_value(&format!("fn f() {{ let x := {written}; }}"))
        else {
            panic!("expected a number for {written}")
        };
        assert_eq!(number.canonical, canonical, "{written}");
        assert_eq!(number.suffix, suffix, "{written}");
        assert_eq!(number.written(), written, "{written}");
    }
}

#[test]
fn invalid_numeric_suffixes_and_non_expression_suffixes_are_rejected() {
    for (source, expected) in [
        (
            "fn f() { let x := 1u128; }",
            "invalid numeric literal suffix `u128`",
        ),
        (
            "fn f() { let x := 1foo; }",
            "invalid numeric literal suffix `foo`",
        ),
        (
            "fn f() { let x := 1.5u32; }",
            "integer suffix `u32` is not allowed on a floating-point literal",
        ),
        (
            "fn f() { let x := 1e5i64; }",
            "integer suffix `i64` is not allowed on a floating-point literal",
        ),
        (
            "fn f() { let x := 0b10f; }",
            "floating-point suffix `f` is not allowed on a binary literal",
        ),
        (
            "fn f() { let x := 0o77_f; }",
            "floating-point suffix `f` is not allowed on a octal literal",
        ),
        (
            "fn f() { let x := 1.5ff; }",
            "invalid numeric literal suffix `ff`",
        ),
        (
            "fn f() { let x := 0b10f32; }",
            "floating-point suffix `f32` is not allowed on a binary literal",
        ),
        (
            "fn f() { let x := 0o77f64; }",
            "floating-point suffix `f64` is not allowed on a octal literal",
        ),
        (
            "fn f() { let x := 0xFF_u128; }",
            "invalid numeric literal suffix `u128`",
        ),
        (
            "fn f() { let t := (1, 2); let x := t.0u32; }",
            "expected identifier",
        ),
        (
            "fn f(a: array<i32, 4u32>) {}",
            "expected nonnegative integer literal",
        ),
    ] {
        let parsed = parse(SourceId(0), source);
        assert!(
            parsed
                .diagnostics
                .iter()
                .any(|d| d.message.contains(expected)),
            "{source}: expected `{expected}`, got {:?}",
            parsed.diagnostics
        );
    }
}

#[test]
fn formatter_preserves_numeric_suffixes_and_char_as_u32() {
    let source = "fn f(c: char) -> u64 {\n    var sum := 0u64;\n    loop i in 0u32..6 {\n        sum += i as u64;\n    }\n    let b := 0xFF_u8;\n    let x := 1.5f32;\n    let short := 1.5f;\n    sum + (c as u32) as u64 + b as u64 + x as u64\n}\n";
    let formatted =
        memobits_syntax::format::format_source(SourceId(0), source).expect("formats cleanly");
    assert_eq!(formatted, source);
    let second =
        memobits_syntax::format::format_source(SourceId(0), &formatted).expect("idempotent");
    assert_eq!(second, formatted);
}

#[test]
fn tuple_projections_do_not_merge_into_a_decimal_literal() {
    for projection in ["a.0.1", "a.0 /* comment */ .1", "a.10.1"] {
        let ExprKind::Field { base, name } =
            first_let_value(&format!("fn f() {{ let v := {projection}; }}"))
        else {
            panic!("missing outer projection")
        };
        assert_eq!(name, "1");
        assert!(matches!(base.kind, ExprKind::Field { .. }));
    }
    let ExprKind::Number(n) = first_let_value("fn f() { let x := 0.1; }") else {
        panic!("expected a decimal")
    };
    assert_eq!(n.canonical, "0.1");
}
