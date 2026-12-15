#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;

#[test]
fn spreads_evaluate_sources_once_in_order_and_release_partial_lists() {
    let f = app_fixture("memobits-spread", "spread");
    f.write(
        "project.toml",
        "[package]\nname='spread'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n",
    );
    assert_eq!(
        f.result(
            r#"
fn next(n: share i32) -> i32 { n += 1; n.copy() }
fn batch(n: share i32) -> List<i32> {
    let a := next(n.share());
    let b := next(n.share());
    [a, b]
}
fn build(n: share i32) -> List<i32> {
    [next(n.share()), ..batch(n.share()), next(n.share()), ..5..7]
}
fn early(value: i32?) -> i32? {
    let part: List<i32> = [1, 2];
    let result: List<i32> = [..part, value?, ..part];
    Some(result[2])
}
fn main() -> i32 {
    var n := 0;
    let a := build(n.share());
    assert(n == 4);
    assert(a.len() == 6);
    loop i in 0u32..6u32 { assert(a[i] == (i as i32) + 1); }
    let pair: array<i32, 2> = [7, 8];
    let b: List<i32> = [..pair, ..a, ..pair];
    assert(b.len() == 10);
    assert(pair[0] == 7);
    assert(a[5] == 6);
    loop i in 0..4096 { assert(early(None).is_none()); }
    early(Some(42)) ?? 0
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn spreads_need_context_and_cannot_move_out_of_a_borrowed_source() {
    let f = app_fixture("memobits-invalid-spread", "spread");
    for body in [
        "let values := [..0..3];",
        "let values: array<i32, 3> = [..0..3];",
    ] {
        f.rejects(&format!("fn main() {{ {body} }}"), "TE002", "List<T>");
    }
    f.rejects(
        "fn main() { let values: List<i32> = [..0..3; 2]; }",
        "SE002",
        "spread",
    );
    f.rejects(
        r#"fn main() {
        let items: List<string> = ["a"];
        let other: List<string> = [..items];
    }"#,
        "TE017",
        "reference values",
    );
}

#[test]
fn list_comprehensions_filter_transform_and_stop() {
    let f = app_fixture("memobits-comprehension", "comprehension");
    assert_eq!(
        f.result(
            r#"
fn collect(items: borrow List<string>) -> List<u32> {
    [loop word in items {
        if word.len() == 0 { continue; }
        if word.len() > 3 { break; }
        word.len()
    }]
}
fn main() -> i32 {
    let words: List<string> = ["a", "", "bb", "stop", "c"];
    let sizes := collect(words.borrow());
    assert(sizes.len() == 2);
    assert(sizes[0] == 1);
    assert(sizes[1] == 2);
    assert(words.len() == 5);
    let values: List<i32> = [loop n in 1..=7 step 2 reversed { n * 6 }];
    assert(values.len() == 4);
    assert(values[3] == 6);
    values[0]
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn list_mutations_reject_lent_owners_before_lowering() {
    let f = app_fixture("memobits-list-loan", "loan");
    for action in ["push(item)", "try_push(item)", "insert(0, item)"] {
        for (ty, initial) in [("string", r#""a""#), ("Row", "Row { n: 1 }")] {
            let source = format!(
                r#"
type Row {{ n: i32 }}
fn main() {{
    let items: List<{ty}> = [{initial}];
    var output: List<{ty}> = [];
    loop item in items {{ output.{action}; }}
}}
"#
            );
            let error = f.rejects(&source, "TE017", "reference values");
            assert!(!error.contains("TE018"));
        }
    }
    assert_eq!(
        f.result(
            r#"
type State [Ready, Done]
fn main() -> i32 {
    let states: List<State> = [State::Ready];
    let result: List<State> = [..states];
    if result[0] == State::Ready { 42 } else { 0 }
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn early_comprehension_returns_release_partial_owners_and_nested_lists() {
    let f = app_fixture("memobits-list-cleanup", "cleanup");
    f.write(
        "project.toml",
        "[package]\nname='cleanup'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n",
    );
    assert_eq!(
        f.result(
            r#"fn build(input: i32?) -> i32? {
    let values: List<string> = [loop i in 0..3 {
        let text := "entry".concat("!");
        if i == 2 && input.is_none() { return None; }
        text
    }];
    Some(values.len() as i32)
}
fn main() -> i32 {
    loop i in 0..4096 {
        assert(build(None).is_none());
    }
    let grid: List<List<i32>> = [loop i in 0..2 {
        [loop j in 0..2 { 40 + i + j }]
    }];
    assert((build(Some(1)) ?? 0) == 3);
    grid[1][1]
}"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn invalid_comprehensions_report_source_errors() {
    let f = app_fixture("memobits-invalid-builder", "builder");
    for (body, code, message) in [
        ("let a := [loop n in 0..2 { n }];", "TE002", "List<T>"),
        (
            "let a: List<i32> = [loop n in 0..2 { n; }];",
            "SE002",
            "final element",
        ),
        ("let a: List<i32> = [loop { 1 }];", "SE002", "loop name in"),
        (
            "let a: List<i32> = [loop n in 0..2 { false }];",
            "TE002",
            "expected i32",
        ),
        (
            "var a: List<i32> = [1]; let b: List<i32> = [loop x in a { a.push(x); x }];",
            "BE005",
            "borrowed",
        ),
    ] {
        f.rejects(&format!("fn main() {{ {body} }}"), code, message);
    }
}

#[test]
fn propagated_payloads_reach_an_owner_before_collection_insertion() {
    let f = app_fixture("memobits-propagated-item", "propagation");
    f.write("project.toml", "[package]\nname='propagation'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n");
    let source = r#"fn build(i: i32) -> string? {
    if i == 2 { return None; }
    let s := "a".concat("b");
    Some(s)
}
fn make(count: i32) -> i32? {
    let xs: List<string> = [loop i in 0..count { build(i)? }];
    Some(xs.len() as i32)
}
fn main() -> i32 {
    loop i in 0..4096 {
        assert(make(3).is_none());
        assert((make(2) ?? 0) == 2);
    }
    42
}"#;
    assert_eq!(f.result(source), "Result: i32(42)");
    let nested = source.replace("build(i)?", "{ build(i)? }");
    assert_eq!(f.result(&nested), "Result: i32(42)");
    for (ty, init) in [
        ("List<i32>", "[i]"),
        ("List<string>", r#"["abc"]"#),
        ("Box<i32>", "Box(i)"),
    ] {
        let program = source
            .replace("-> string?", &format!("-> {ty}?"))
            .replace(
                r#"let s := "a".concat("b");"#,
                &format!("let s: {ty} = {init};"),
            )
            .replace("let xs: List<string>", &format!("let xs: List<{ty}>"));
        assert_eq!(f.result(&program), "Result: i32(42)");
    }
    for method in [
        "push(build(i)?)",
        "try_push(build(i)?)",
        "insert(0, build(i)?)",
    ] {
        let program = source.replace(
            "let xs: List<string> = [loop i in 0..count { build(i)? }];",
            &format!("var xs: List<string> = []; loop i in 0..count {{ xs.{method}; }}"),
        );
        assert_eq!(f.result(&program), "Result: i32(42)");
    }
}

#[test]
fn fixed_array_owns_early_elements_across_propagation() {
    let f = app_fixture("memobits-array-propagation", "array_owners");
    f.write("project.toml", "[package]\nname='array_owners'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n");
    for (ty, init, read) in [
        ("string", r#""a".concat("b")"#, "xs[0].len()"),
        ("List<i32>", "[42, 1]", "xs[0].len()"),
        ("List<string>", r#"["abc", "def"]"#, "xs[0].len()"),
        ("Box<i32>", "Box(2)", "2"),
        ("array<List<i32>, 2>", "[[1, 2], [1]]", "xs[0][0].len()"),
        ("array<string, 2>", r#"[text(), "c"]"#, "xs[0][0].len()"),
    ] {
        let source = format!(
            r#"fn text() -> string {{ let s := "a".concat("b"); s }}
fn build(ok: bool) -> {ty}? {{
    if !ok {{ return None; }}
    let item: {ty} = {init};
    Some(item)
}}
fn make(ok: bool) -> u32? {{
    let xs: array<{ty}, 2> = [build(true)?, build(ok)?];
    Some({read})
}}
fn main() -> i32 {{
    loop i in 0..4096 {{
        assert(make(false).is_none());
        assert((make(true) ?? 0) == 2);
    }}
    42
}}"#
        );
        assert_eq!(f.result(&source), "Result: i32(42)");
    }
}

#[test]
fn nested_array_literals_bind_every_heap_owner() {
    let f = app_fixture("memobits-array-literal", "nested");
    f.write(
        "project.toml",
        "[package]\nname='nested'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n",
    );
    assert_eq!(
        f.result(
            r#"fn text() -> string { let s := "a".concat("b"); s }
fn main() -> i32 {
    loop i in 0..4096 {
        let a: array<array<string, 2>, 2> = [[text(), "a"], ["b", text()]];
        assert(a[0][0].len() == 2);
        assert(a[1][1].len() == 2);
    }
    42
}"#
        ),
        "Result: i32(42)"
    );
}
