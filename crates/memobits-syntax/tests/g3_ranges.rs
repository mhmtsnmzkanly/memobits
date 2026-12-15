//! Integer range expressions and loop headers.
use memobits_diagnostics::SourceId;
use memobits_syntax::{parse, Expr, ExprKind, ItemKind, Statement, StatementKind};

fn parse_body(source: &str) -> (Vec<Statement>, Vec<String>) {
    let parsed = parse(SourceId(0), source);
    let messages = parsed
        .diagnostics
        .iter()
        .map(|d| d.message.clone())
        .collect();
    let statements = parsed
        .module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            ItemKind::Function { body, .. } => Some(body.statements.clone()),
            _ => None,
        })
        .unwrap_or_default();
    (statements, messages)
}

fn range(source: &str) -> (Expr, Expr, bool) {
    let (statements, messages) = parse_body(source);
    assert!(messages.is_empty(), "{messages:?}");
    let StatementKind::RangeLoop {
        start,
        end,
        inclusive,
        ..
    } = &statements[0].kind
    else {
        panic!("expected a range loop, found {:?}", statements[0].kind)
    };
    (start.clone(), end.clone(), *inclusive)
}

fn binary(expr: &Expr) -> (&str, &Expr, &Expr) {
    match &expr.kind {
        ExprKind::Binary {
            operator,
            left,
            right,
        } => (operator.as_str(), left, right),
        other => panic!("expected a binary expression, found {other:?}"),
    }
}

#[test]
fn half_open_and_inclusive_ranges() {
    let (start, end, inclusive) = range("fn f() { loop i in 0..n { } }");
    assert!(matches!(start.kind, ExprKind::Number(_)));
    assert!(matches!(end.kind, ExprKind::Path(_)));
    assert!(!inclusive);
    let (_, _, inclusive) = range("fn f() { loop i in 0..=n { } }");
    assert!(inclusive);
}

#[test]
fn bounds_are_full_expressions_below_the_range() {
    let (start, end, _) = range("fn f() { loop i in a + 1..b * 2 { } }");
    let (operator, left, right) = binary(&start);
    assert_eq!(operator, "+");
    assert!(matches!(left.kind, ExprKind::Path(_)));
    assert!(matches!(right.kind, ExprKind::Number(_)));
    let (operator, _, right) = binary(&end);
    assert_eq!(operator, "*");
    assert!(matches!(right.kind, ExprKind::Number(_)));

    let (start, end, inclusive) = range("fn f() { loop i in x as u8..=len(v) - 1 || z { } }");
    assert!(matches!(start.kind, ExprKind::Cast { .. }));
    assert_eq!(binary(&end).0, "||");
    assert!(inclusive);
    let (start, _, _) = range("fn f() { loop i in -3..3 { } }");
    assert!(matches!(start.kind, ExprKind::Unary { .. }));
    let (start, _, _) = range("fn f() { loop i in (a + 1)..c { } }");
    assert_eq!(binary(&start).0, "+");
}

#[test]
fn non_range_loops_are_unchanged() {
    let (statements, messages) = parse_body("fn f() { loop x in items { } loop { break; } }");
    assert!(messages.is_empty(), "{messages:?}");
    assert!(matches!(statements[0].kind, StatementKind::ForEach { .. }));
    assert!(matches!(statements[1].kind, StatementKind::Loop(_)));
}

#[test]
fn ranges_are_non_associative_values_below_arithmetic() {
    for source in [
        "fn f() { let r := 0..5; }",
        "fn f() { let r := 0..=5; }",
        "fn f() { g(1 + 2..5 * 3); }",
        "fn f() { loop i in g(0..5) { } }",
        "fn f() { loop i in (0..5) { } }",
    ] {
        let (_, messages) = parse_body(source);
        assert!(messages.is_empty(), "{source}: {messages:?}");
    }
    for source in [
        "fn f() { let r := ..5; }",
        "fn f() { let r := 1..; }",
        "fn f() { loop i in 0..5..9 { } }",
        "fn f() { let r := 1..=2..3; }",
    ] {
        let (_, messages) = parse_body(source);
        assert!(!messages.is_empty(), "{source}");
    }
}

#[test]
fn step_and_reverse_modifiers_follow_the_bounds() {
    for header in [
        "0..10 step 2",
        "0..=10 reversed",
        "-2..n step stride() reversed",
    ] {
        let source = format!("fn f() {{ loop i in {header} {{ }} }}");
        range(&source);
        let formatted = memobits_syntax::format::format_source(SourceId(0), &source).unwrap();
        assert!(formatted.contains(header), "{formatted}");
    }
    let (_, messages) = parse_body("fn f() { loop i in 0..10 reversed step 2 { } }");
    assert!(!messages.is_empty());
}

#[test]
fn step_needs_an_expression() {
    let (_, messages) = parse_body("fn f() { loop i in 0..10 step ; { } }");
    assert!(!messages.is_empty());
}
