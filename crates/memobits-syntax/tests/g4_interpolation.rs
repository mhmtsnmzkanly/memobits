use memobits_diagnostics::SourceId;
use memobits_syntax::{parse, ExprKind, InterpolationPart, ItemKind, StatementKind};

fn initializer(literal: &str) -> (ExprKind, Vec<String>) {
    let source = format!("fn main() {{ let s := \"{literal}\"; }}");
    let parsed = parse(SourceId(7), &source);
    let messages = parsed
        .diagnostics
        .iter()
        .map(|d| format!("{}: {}", d.code, d.message))
        .collect();
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("function")
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!("binding")
    };
    (value.kind.clone(), messages)
}

fn shape(literal: &str) -> Vec<String> {
    let (kind, messages) = initializer(literal);
    assert!(messages.is_empty(), "{messages:?}");
    let ExprKind::Interpolation(parts) = kind else {
        panic!("expected an interpolation for {literal:?}")
    };
    parts
        .iter()
        .map(|part| match part {
            InterpolationPart::Text(text) => format!("text:{text}"),
            InterpolationPart::Value(value) => match &value.kind {
                ExprKind::Path(path) => format!("name:{}", path.join("::")),
                other => panic!("{other:?}"),
            },
            InterpolationPart::FormattedValue(value, format) => match &value.kind {
                ExprKind::Path(path) => format!(
                    "formatted:{}:{}:{}:{}",
                    path.join("::"),
                    format.width,
                    format.fill as char,
                    match format.alignment {
                        memobits_syntax::InterpolationAlignment::Left => "left",
                        memobits_syntax::InterpolationAlignment::Center => "center",
                        memobits_syntax::InterpolationAlignment::Right => "right",
                    }
                ),
                other => panic!("{other:?}"),
            },
        })
        .collect()
}

#[test]
fn placeholders_split_text_and_keep_source_order() {
    assert_eq!(shape("{a}"), ["name:a"]);
    assert_eq!(shape("x = {x}!"), ["text:x = ", "name:x", "text:!"]);
    assert_eq!(shape("{a}{b}{a}"), ["name:a", "name:b", "name:a"]);
    assert_eq!(shape("{{{a}}}"), ["text:{", "name:a", "text:}"]);
    assert_eq!(shape("é{größe}😀"), ["text:é", "name:größe", "text:😀"]);
}

#[test]
fn width_specifiers_parse_alignment_fill_and_keep_identifier_spans() {
    assert_eq!(
        shape("[{name:>8}]"),
        ["text:[", "formatted:name:8: :right", "text:]"]
    );
    assert_eq!(
        shape("{name:<4}{name:^5}{name:06}"),
        [
            "formatted:name:4: :left",
            "formatted:name:5: :center",
            "formatted:name:6:0:right",
        ]
    );
    assert_eq!(shape("{name:1024}"), ["formatted:name:1024: :right"]);
    let source = "fn main() { let s := \"{name:>8}\"; }";
    let parsed = parse(SourceId(7), source);
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("function")
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!("binding")
    };
    let ExprKind::Interpolation(parts) = &value.kind else {
        panic!("interpolation")
    };
    let InterpolationPart::FormattedValue(name, _) = &parts[0] else {
        panic!("formatted name")
    };
    assert_eq!(&source[name.span.start..name.span.end], "name");
}

#[test]
fn integer_radix_specifiers_parse_without_changing_the_width_rules() {
    assert_eq!(
        shape("{value:x}{value:b}{value:o}{value:>8x}{value:08x}"),
        [
            "formatted:value:1: :right",
            "formatted:value:1: :right",
            "formatted:value:1: :right",
            "formatted:value:8: :right",
            "formatted:value:8:0:right",
        ]
    );
    let parsed = parse(
        SourceId(7),
        "fn main() { let s := \"{value:x}{value:X}{value:b}{value:o}\"; }",
    );
    assert!(parsed.diagnostics.is_empty());
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("function")
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!("binding")
    };
    let ExprKind::Interpolation(parts) = &value.kind else {
        panic!("interpolation")
    };
    let radices = parts
        .iter()
        .map(|part| match part {
            InterpolationPart::FormattedValue(_, format) => format.radix,
            other => panic!("unexpected part: {other:?}"),
        })
        .collect::<Vec<_>>();
    assert_eq!(
        radices,
        [
            memobits_syntax::InterpolationRadix::HexLower,
            memobits_syntax::InterpolationRadix::HexUpper,
            memobits_syntax::InterpolationRadix::Binary,
            memobits_syntax::InterpolationRadix::Octal,
        ]
    );
}

#[test]
fn integer_radix_prefixes_parse_before_width_and_radix() {
    let parsed = parse(
        SourceId(7),
        "fn main() { let s := \"{a:#x}|{b:#08X}|{c:>#8b}\"; }",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("function")
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!("binding")
    };
    let ExprKind::Interpolation(parts) = &value.kind else {
        panic!("interpolation")
    };
    let formats = parts
        .iter()
        .filter_map(|part| match part {
            InterpolationPart::FormattedValue(_, format) => Some(*format),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(formats.len(), 3);
    assert!(formats.iter().all(|format| format.prefix));
    assert_eq!(
        formats
            .iter()
            .map(|format| format.width)
            .collect::<Vec<_>>(),
        [1, 8, 8]
    );
}

#[test]
fn float_precision_specifiers_parse_with_optional_width_and_alignment() {
    let parsed = parse(
        SourceId(7),
        "fn main() { let s := \"{a:.0}|{b:.2}|{c:>8.4}\"; }",
    );
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("function")
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!("binding")
    };
    let ExprKind::Interpolation(parts) = &value.kind else {
        panic!("interpolation")
    };
    let formats = parts
        .iter()
        .filter_map(|part| match part {
            InterpolationPart::FormattedValue(_, format) => Some(format),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(formats.len(), 3);
    assert_eq!(formats[0].precision, Some(0));
    assert_eq!(formats[1].precision, Some(2));
    assert_eq!(formats[2].precision, Some(4));
    assert_eq!(formats[2].width, 8);
}

#[test]
fn escaped_braces_alone_make_a_plain_literal_with_unescaped_text() {
    for (literal, text) in [
        ("{{}}", "{}"),
        ("a}}b{{c", "a}b{c"),
        ("", ""),
        ("plain", "plain"),
    ] {
        let (kind, messages) = initializer(literal);
        assert!(messages.is_empty(), "{messages:?}");
        assert_eq!(kind, ExprKind::StringLiteral(text.into()), "{literal:?}");
    }
}

#[test]
fn placeholder_spans_cover_the_identifier() {
    let source = "fn main() { let s := \"ab {name} cd\"; }";
    let parsed = parse(SourceId(7), source);
    assert!(parsed.diagnostics.is_empty());
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!("function")
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!("binding")
    };
    let ExprKind::Interpolation(parts) = &value.kind else {
        panic!("interpolation")
    };
    let InterpolationPart::Value(name) = &parts[1] else {
        panic!("name")
    };
    assert_eq!(&source[name.span.start..name.span.end], "name");
}

#[test]
fn malformed_braces_are_lexical_errors() {
    for (literal, message) in [
        ("{", "unterminated `{`"),
        ("{}", "empty `{}`"),
        ("}", "unmatched `}`"),
        ("{a}}", "unmatched `}`"),
    ] {
        let (_, messages) = initializer(literal);
        assert_eq!(messages.len(), 1, "{literal:?}: {messages:?}");
        assert!(messages[0].starts_with("SE001"), "{messages:?}");
        assert!(messages[0].contains(message), "{literal:?}: {messages:?}");
    }
    for literal in [
        "{name:}",
        "{name:foo}",
        "{name:>0}",
        "{name:1025}",
        "{name:.1025}",
        "{name:.}",
        "{name::4}",
    ] {
        let (_, messages) = initializer(literal);
        assert_eq!(messages.len(), 1, "{literal:?}: {messages:?}");
        assert!(messages[0].starts_with("SE001"), "{messages:?}");
        assert!(
            messages[0].contains("format specifier"),
            "{literal:?}: {messages:?}"
        );
    }
}

#[test]
fn expression_placeholders_keep_paths_named_arguments_and_original_offsets() {
    let source = r#"fn f() { let s := "é\n{ util::sum(x: n + 1):04x} {a ?? b}"; }"#;
    let parsed = parse(SourceId(2), source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let ItemKind::Function { body, .. } = &parsed.module.items[0].kind else {
        panic!()
    };
    let StatementKind::Binding { value, .. } = &body.statements[0].kind else {
        panic!()
    };
    let ExprKind::Interpolation(parts) = &value.kind else {
        panic!()
    };
    let InterpolationPart::FormattedValue(expr, _) = &parts[1] else {
        panic!()
    };
    assert_eq!(
        &source[expr.span.start..expr.span.end],
        "util::sum(x: n + 1)"
    );
    assert!(matches!(expr.kind, ExprKind::Call { .. }));
    let out = memobits_syntax::format::format_source(SourceId(2), source).unwrap();
    assert!(out.contains("{a ?? b}"));
}

#[test]
fn invalid_expression_points_into_original_literal() {
    let source = r#"fn f() { let s := "é\n{a b}"; }"#;
    let parsed = parse(SourceId(2), source);
    let span = parsed.diagnostics[0].span.unwrap();
    assert_eq!(&source[span.start..span.end], "b");
    let source = r#"fn f() { let s := "é\n{a @ b}"; }"#;
    let parsed = parse(SourceId(2), source);
    let span = parsed.diagnostics[0].span.unwrap();
    assert_eq!(&source[span.start..span.end], "@");
}

#[test]
fn raw_strings_require_a_local_but_backtick_characters_work() {
    let parsed = parse(SourceId(2), "fn f() { let s := \"{`abc`}\"; }");
    assert!(parsed
        .diagnostics
        .iter()
        .any(|d| d.message.contains("raw string")));
    assert!(initializer("{'`'}").1.is_empty());
}
