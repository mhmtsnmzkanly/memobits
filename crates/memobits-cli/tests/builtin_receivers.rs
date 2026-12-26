//! Receiver equivalence for Core operations. Library collections are covered separately.
mod common;

use common::Fixture;

fn verify(source: &str) {
    let f = Fixture::new("builtin-receivers");
    f.write(
        "project.toml",
        "[package]\nname='receivers'\n[host.cli]\nentry='app::main'\n",
    );
    f.write("src/app.mb", source);
    for args in [
        vec!["run"],
        vec!["build", "--core", "--output", "test.wasm"],
        vec!["run", "test.wasm"],
    ] {
        let output = f.run(&args);
        assert!(
            output.status.success(),
            "{args:?}: {}\n{source}",
            String::from_utf8_lossy(&output.stderr)
        );
        if args[0] == "run" {
            assert_eq!(output.stdout, b"Result: i32(42)\n", "{args:?}");
        }
    }
}

#[test]
fn integer_methods_read_local_and_projected_values() {
    // The operation registry is mirrored here so new methods require a receiver decision.
    let scalar = [
        "bit_and(1)",
        "bit_or(1)",
        "bit_xor(1)",
        "count_ones()",
        "count_zeros()",
        "leading_ones()",
        "leading_zeros()",
        "trailing_ones()",
        "trailing_zeros()",
        "rotate_left(1)",
        "rotate_right(1)",
        "abs()",
        "pow(1)",
        "wrapping_add(1)",
        "wrapping_sub(1)",
        "wrapping_mul(2)",
        "wrapping_neg()",
        "wrapping_shl(1)",
        "wrapping_shr(1)",
        "saturating_add(1)",
        "saturating_sub(1)",
        "saturating_mul(2)",
    ];
    let checked = [
        "checked_add(1)",
        "checked_sub(1)",
        "checked_mul(2)",
        "checked_div(2)",
        "checked_rem(2)",
        "checked_neg()",
        "checked_shl(1)",
        "checked_shr(1)",
    ];
    let overflow = [
        "overflowing_add(1)",
        "overflowing_sub(1)",
        "overflowing_mul(2)",
        "overflowing_neg()",
    ];
    for ty in ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"] {
        let mut source = format!(
            "type S {{ v: {ty} }} type O {{ s: S }}\nfn read(x: share {ty}) -> {ty} {{ x.wrapping_add(1) }}\n"
        );
        let mut calls = String::new();
        let setup = format!(
            "var v: {ty} = 42; var s := S {{ v: 42 }}; var o := O {{ s: S {{ v: 42 }} }};\n"
        );
        let mut index = 0;
        for (group, methods) in [
            (0, scalar.as_slice()),
            (1, checked.as_slice()),
            (2, overflow.as_slice()),
        ] {
            for method in methods {
                if ty.starts_with('u') && *method == "abs()" {
                    continue;
                }
                source.push_str(&format!(
                    "fn case_{index}(x: borrow {ty}, y: share {ty}) {{\n{setup}"
                ));
                for receiver in [
                    "s.v",
                    "o.s.v",
                    "v.borrow()",
                    "s.v.borrow()",
                    "o.s.v.borrow()",
                    "x",
                    "y",
                ] {
                    match group {
                        0 => source.push_str(&format!("assert({receiver}.{method} == v.{method});\n")),
                        1 => source.push_str(&format!("assert(({receiver}.{method} ?? 0) == (v.{method} ?? 0));\n")),
                        _ => source.push_str(&format!("{{ let a := {receiver}.{method}; let b := v.{method}; assert(a.0 == b.0); assert(a.1 == b.1); }}\n")),
                    }
                }
                source.push_str("}\n");
                calls.push_str(&format!("case_{index}(v.borrow(), second.share());"));
                index += 1;
            }
        }
        source.push_str(&format!("fn main() -> i32 {{ {setup} var second: {ty} = 42; {calls} assert(read(v.share()) == 43); assert(read(s.v.share()) == 43); assert(read(o.s.v.share()) == 43); 42 }}"));
        verify(&source);
    }
}

#[test]
fn strings_read_projected_and_referenced_values() {
    let mut source = String::from(
        r#"
type S { v: string }
type O { s: S }
fn read(x: borrow string) {
    assert(x.len() == 2);
    assert(x.starts_with("a"));
    assert(x.ends_with("b"));
}
fn append(x: share string) { x.push_str("c"); }
fn main() -> i32 {
    var v := "ab";
    var s := S { v: "ab" };
    var o := O { s: S { v: "ab" } };
"#,
    );
    let mut loan_checks = String::new();
    for access in ["borrow", "share"] {
        loan_checks.push_str(&format!("fn check_{access}(x: {access} string) {{"));
        for predicate in [
            "len() == 2",
            "is_char_boundary(1)",
            "starts_with(\"a\")",
            "ends_with(\"b\")",
            "find(\"b\").is_some()",
            "byte_at(0).is_some()",
            "scalar_at(0).is_some()",
            "next_scalar(0).is_some()",
            "slice(0,1).is_some()",
            "concat(\"c\").len() == 3",
            "split_next(\",\",0).is_some()",
            "view(0,1).is_some()",
        ] {
            loan_checks.push_str(&format!("assert(x.{predicate});"));
        }
        loan_checks.push('}');
    }
    source = source.replacen("fn main()", &format!("{loan_checks} fn main()"), 1);
    for receiver in [
        "v",
        "s.v",
        "o.s.v",
        "v.borrow()",
        "s.v.borrow()",
        "o.s.v.borrow()",
    ] {
        for predicate in [
            "len() == 2",
            "is_char_boundary(1)",
            "starts_with(\"a\")",
            "ends_with(\"b\")",
            "find(\"b\").is_some()",
            "byte_at(0).is_some()",
            "scalar_at(0).is_some()",
            "next_scalar(0).is_some()",
            "slice(0,1).is_some()",
            "concat(\"c\").len() == 3",
            "split_next(\",\",0).is_some()",
        ] {
            source.push_str(&format!("assert({receiver}.{predicate});\n"));
        }
    }
    source.push_str("assert(v.view(0,1).is_some()); assert(s.v.view(0,1).is_some()); assert(o.s.v.view(0,1).is_some()); read(v.borrow()); read(s.v.borrow()); read(o.s.v.borrow()); check_borrow(v.borrow()); check_borrow(o.s.v.borrow()); check_share(o.s.v.share()); append(v.share()); assert(v.len() == 3); 42 }");
    verify(&source);
}

#[test]
fn byte_arrays_read_fields_and_elements() {
    verify(
        r#"
type S { v: array<u8, 2> }
type O { s: S }
fn read(x: borrow array<u8, 2>) {
    assert(x.validate_utf8(2).is_ok());
    assert(x.view_str(0, 2).is_some());
}
fn shared(x: share array<u8, 2>) {
    assert(x.validate_utf8(2).is_ok());
    assert(x.view_str(0, 2).is_some());
    match x.to_utf8_string(2) {
        Ok(text) => assert(text.len() == 2),
        Err(_) => assert(false),
    }
}
fn main() -> i32 {
    var v: array<u8, 2> = [65, 66];
    var s := S { v: [65, 66] };
    var o := O { s: S { v: [65, 66] } };
    let rows: array<array<u8, 2>, 2> = [[65, 66], [255, 66]];
    assert(v.validate_utf8(2).is_ok());
    assert(s.v.validate_utf8(2).is_ok());
    assert(o.s.v.validate_utf8(2).is_ok());
    assert(o.s.v.view_str(0, 2).is_some());
    assert(rows[0].view_str(0, 2).is_some());
    assert(rows[1].validate_utf8(2).is_err());
    match o.s.v.to_utf8_string(2) {
        Ok(text) => assert(text.len() == 2),
        Err(_) => assert(false),
    }
    read(v.borrow());
    read(s.v.borrow());
    read(o.s.v.borrow());
    shared(v.share());
    shared(s.v.share());
    shared(o.s.v.share());
    42
}
"#,
    );
}

#[test]
fn lists_and_outcomes_read_projected_values() {
    verify(
        r#"
type S { v: List<i32> }
type O { s: S }
type Maybe { v: i32? }
type Wrapped { m: Maybe }
type Outcome { v: i32 ! Error }
fn read(x: borrow List<i32>) {
    assert(x.len() == 2);
    assert(x.capacity() >= 2);
    assert(x.get(0).is_some());
    assert(x.contains(1));
    assert(x.index_of(1).is_some());
}
fn predicates(m: borrow i32?, r: share i32 ! Error) {
    assert(m.is_some());
    assert(!m.is_none());
    assert(r.is_ok());
    assert(!r.is_err());
}
fn update(x: share List<i32>) {
    x.push(3);
    assert(x.try_push(4).is_none());
    assert(x.try_reserve(8));
    x.reserve(10);
    x.insert(0, 9);
    assert(x.remove(0) == 9);
    assert(x.pop().is_some());
    x.clear();
    x.shrink();
}
fn main() -> i32 {
    var v: List<i32> = [1, 2];
    var s := S { v: [1, 2] };
    var o := O { s: S { v: [1, 2] } };
    assert(s.v.len() == 2);
    assert(o.s.v.capacity() >= 2);
    assert(o.s.v.get(0).is_some());
    assert(s.v.contains(1));
    assert(o.s.v.index_of(1).is_some());
    read(v.borrow());
    read(s.v.borrow());
    read(o.s.v.borrow());
    update(v.share());
    update(s.v.share());
    update(o.s.v.share());
    assert(o.s.v.len() == 0);
    var m := Wrapped { m: Maybe { v: Some(42) } };
    assert(m.m.v.is_some());
    assert(!m.m.v.borrow().is_none());
    var result := Outcome { v: Ok(42) };
    predicates(m.m.v.borrow(), result.v.share());
    assert(result.v.is_ok());
    assert(!result.v.borrow().is_err());
    42
}
"#,
    );
}

#[test]
fn receiver_restrictions_are_reported() {
    let cases = [
        (
            "let x := \"ab\"; x.borrow().view(0,1).is_some()",
            "String view() requires",
        ),
        (
            "let x := \"ab\"; x.push_str(\"c\"); true",
            "push_str() requires",
        ),
        (
            "let x: List<i32> = [1]; x.borrow().contains(1)",
            "contains() on a List needs",
        ),
        (
            "let x: List<i32> = [1]; x.borrow().index_of(1).is_some()",
            "index_of() on a List needs",
        ),
        ("let x: List<i32> = [1]; x.push(2); true", "push() requires"),
        (
            "let x: array<u8, 2> = [65,66]; x.borrow().view_str(0,2).is_some()",
            "view_str() requires",
        ),
    ];
    for (body, diagnostic) in cases {
        let f = Fixture::new("builtin-receivers-negative");
        f.write(
            "project.toml",
            "[package]\nname='receivers'\n[host.cli]\nentry='app::main'\n",
        );
        f.write(
            "src/app.mb",
            format!("fn main() -> i32 {{ let ignored := {{ {body} }}; 42 }}"),
        );
        let result = f.run(&["check"]);
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(
            !result.status.success() && stderr.contains(diagnostic),
            "{body}: {stderr}"
        );
    }
}

#[test]
fn byte_conversion_reads_named_loans_and_fields() {
    verify(
        r#"
type S { v: u8 }
type O { s: S }
fn read(x: borrow u8) -> u32 { x.to_u32() }
fn update(x: share u8) -> u32 { x.to_u32() }
fn main() -> i32 {
    var v: u8 = 42;
    let s := S { v: 42 };
    let o := O { s: S { v: 42 } };
    assert(v.to_u32() == 42);
    assert(s.v.to_u32() == 42);
    assert(o.s.v.to_u32() == 42);
    assert(read(v.borrow()) == 42);
    assert(read(o.s.v.borrow()) == 42);
    assert(update(v.share()) == 42);
    42
}
"#,
    );
}

#[test]
fn numeric_array_search_reads_places_and_loans() {
    verify(
        r#"
type S { v: array<i32, 2> }
type O { s: S }
fn borrowed(x: borrow array<i32, 2>) {
    assert(x.contains(42));
    assert((x.index_of(42) ?? 9) == 1);
}
fn shared(x: share array<i32, 2>) {
    assert(x.contains(42));
    assert((x.index_of(42) ?? 9) == 1);
}
fn main() -> i32 {
    var v: array<i32, 2> = [7, 42];
    var s := S { v: [7, 42] };
    var o := O { s: S { v: [7, 42] } };
    assert(v.contains(42));
    assert(s.v.contains(42));
    assert(o.s.v.contains(42));
    assert((v.index_of(42) ?? 9) == 1);
    assert((s.v.index_of(42) ?? 9) == 1);
    assert((o.s.v.index_of(42) ?? 9) == 1);
    borrowed(v.borrow());
    borrowed(s.v.borrow());
    borrowed(o.s.v.borrow());
    shared(v.share());
    shared(s.v.share());
    shared(o.s.v.share());
    42
}
"#,
    );
}
