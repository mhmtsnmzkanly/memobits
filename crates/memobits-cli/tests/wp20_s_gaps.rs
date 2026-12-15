//! WP20 reconciliation closures: small source + standalone Wasm tests and exact
//! diagnostics for I1, G1, G2, OP1 and D1 acceptance clauses.

mod common;
#[path = "common/reconciliation.rs"]
mod reconciliation_support;

use common::Fixture;
use reconciliation_support::reconciliation_fixture;

fn make_fixture() -> Fixture {
    reconciliation_fixture("memobits-wp20", "wp20")
}

impl Fixture {
    fn rejects(&self, code: &str) -> String {
        self.rejects_with("analyze-project", code)
    }
}

const DRAW_TYPES: &str = "pub type Point { pub x: i32 }\n\
    pub interface Draw { fn draw(borrow self) -> i32; }\n";
const DRAW_EXTENSION: &str = "use self::main::{Point, Draw}; \
    pub extend Point of Draw { fn draw(borrow self) -> i32 { self.x } } \
    pub fn ping() -> i32 { 0 } pub fn pong() -> i32 { 1 }";
const NO_EXTENSION: &str = "no visible extension implements 'main::Draw::draw' for Point";

// ---- I1 ----

#[test]
fn grouped_selector_chain_runs_in_source_and_wasm() {
    let f = make_fixture();
    f.write(
        "src/main.mb",
        include_str!("fixtures/wp20_s_gaps/interface_return.mb"),
    );
    f.both("Result: i32(42)\n");
}

#[test]
fn grouped_symbol_import_does_not_activate_an_extension() {
    let f = make_fixture();
    f.write(
        "src/main.mb",
        format!(
            "use self::graphics::{{ping, pong}};\n{DRAW_TYPES}\
             fn main() -> i32 {{ let point := Point {{ x: 42 }}; point.draw() of Draw }}"
        ),
    );
    f.write("src/graphics.mb", DRAW_EXTENSION);
    let stderr = f.rejects("TE007");
    assert!(stderr.contains(NO_EXTENSION), "{stderr}");
}

#[test]
fn transitive_and_prelude_references_do_not_activate_an_interface_extension() {
    let f = make_fixture();
    f.write("src/graphics.mb", DRAW_EXTENSION);
    f.write("src/bridge.mb", "use graphics; pub fn marker() {}");
    let main = format!(
        "{DRAW_TYPES}fn main() -> i32 {{ let point := Point {{ x: 42 }}; point.draw() of Draw }}"
    );
    // Transitive: main imports bridge, bridge imports the extension module.
    f.write("src/main.mb", format!("use bridge;\n{main}"));
    let stderr = f.rejects("TE007");
    assert!(stderr.contains(NO_EXTENSION), "{stderr}");

    // Prelude alias to a symbol of the extension module.
    f.write("src/main.mb", &main);
    f.write(
        "project.toml",
        "[package]\nname='wp20'\n[host.cli]\nentry='main::main'\n[prelude]\nmarker='graphics::ping'\n",
    );
    let stderr = f.rejects("TE007");
    assert!(stderr.contains(NO_EXTENSION), "{stderr}");

    // Positive control: a direct module import activates it.
    f.write(
        "project.toml",
        "[package]\nname='wp20'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", format!("use graphics;\n{main}"));
    f.both("Result: i32(42)\n");
}

// ---- G1 ----

#[test]
fn generic_function_specialization_limit_is_reported() {
    let f = make_fixture();
    let mut source = String::new();
    for index in 0..257 {
        source.push_str(&format!("type Marker{index} {{}}\n"));
    }
    source.push_str("fn ping<T>(value: T) -> i32 { 1 }\nfn main() {\n");
    for index in 0..257 {
        source.push_str(&format!("ping(Marker{index} {{}});\n"));
    }
    source.push_str("}\n");
    f.write("src/main.mb", &source);
    let stderr = f.rejects("TE007");
    assert!(
        stderr.contains("generic specialization limit exceeded (maximum 256 distinct functions)"),
        "{stderr}"
    );
}

// ---- G2 ----

#[test]
fn wrong_annotated_output_type_is_rejected_directly_and_through_generics() {
    let f = make_fixture();
    let prelude = "use core::ops::Add; \
        type Left { value: i32 } type Right { value: i32 } \
        type Sum { value: i32 } type Other { value: i32 } \
        extend Left of Add { type Rhs = Right; type Output = Sum; \
            fn add(self, rhs: Right) -> Sum { Sum { value: self.value + rhs.value } } } ";
    f.write(
        "src/main.mb",
        format!(
            "{prelude}fn main() -> i32 {{ let r: Other = Left {{ value: 1 }} + Right {{ value: 2 }}; r.value }}"
        ),
    );
    let stderr = f.rejects("TE002");
    assert!(stderr.contains("expected Other, found Sum"), "{stderr}");

    f.write(
        "src/main.mb",
        format!(
            "{prelude}fn go<T>(l: T, r: T::Rhs) -> T::Output where T: Add {{ l + r }} \
             fn main() -> i32 {{ let r: Other = go(Left {{ value: 1 }}, Right {{ value: 2 }}); r.value }}"
        ),
    );
    let stderr = f.rejects("TE002");
    assert!(stderr.contains("expected Other, found Sum"), "{stderr}");

    // Positive control: the declared Output type is accepted.
    f.write(
        "src/main.mb",
        format!(
            "{prelude}fn go<T>(l: T, r: T::Rhs) -> T::Output where T: Add {{ l + r }} \
             fn main() -> i32 {{ let r: Sum = go(Left {{ value: 40 }}, Right {{ value: 2 }}); r.value }}"
        ),
    );
    f.both("Result: i32(42)\n");
}

// ---- OP1 ----

#[test]
fn mixed_type_primitive_arithmetic_is_not_coerced() {
    let f = make_fixture();
    for operator in ["+", "-", "*", "/", "%"] {
        f.write(
            "src/main.mb",
            format!(
                "fn main() -> i32 {{ let a: u32 = 1; let b: i32 = 1; let c := a {operator} b; 0 }}"
            ),
        );
        let stderr = f.rejects("TE002");
        assert!(
            stderr.contains("expected u32, found i32"),
            "{operator}: {stderr}"
        );
    }
}

#[test]
fn signed_shifts_and_compound_bit_operations_accept_every_width_but_need_u32_counts() {
    let f = make_fixture();
    for ty in ["i8", "i16", "i64", "u8", "u16", "u64"] {
        for shift in ["<<", ">>"] {
            f.write(
                "src/main.mb",
                format!("fn main() -> {ty} {{ let a: {ty} = 1; a {shift} 1 }}"),
            );
            let output = f.run(&["analyze-project"]);
            assert!(output.status.success(), "{ty} {shift}: {output:?}");
            f.write(
                "src/main.mb",
                format!("fn main() -> {ty} {{ let a: {ty} = 1; let n: i32 = 1; a {shift} n }}"),
            );
            let stderr = f.rejects("TE002");
            assert!(
                stderr.contains("expected u32, found i32"),
                "{ty} {shift}: {stderr}"
            );
        }
        for compound in ["<<=", ">>=", "&=", "|=", "^="] {
            f.write(
                "src/main.mb",
                format!("fn main() -> {ty} {{ var a: {ty} = 1; a {compound} 1; a }}"),
            );
            let output = f.run(&["analyze-project"]);
            assert!(output.status.success(), "{ty} {compound}: {output:?}");
        }
    }
    f.write(
        "src/main.mb",
        "fn main() -> f64 { var a: f64 = 1.0; a <<= 1; a }",
    );
    let stderr = f.rejects("TE007");
    assert!(
        stderr.contains("bitwise compound assignment requires an integer binding"),
        "{stderr}"
    );
}

#[test]
fn unary_plus_not_complement_range_update_and_optional_have_no_overload() {
    let f = make_fixture();
    let prelude = "use core::ops::Neg; type Cell { value: i32 } \
        interface Pos { fn pos(self) -> Cell; } interface Not { fn not(self) -> Cell; } \
        extend Cell of Pos { fn pos(self) -> Cell { self } } \
        extend Cell of Not { fn not(self) -> Cell { self } } \
        extend Cell of Neg { type Output = Cell; fn neg(self) -> Cell { self } } ";
    let cases = [
        ("+x", "TE007"),
        ("!x", "TE002"),
        ("~x", "TE007"),
        ("x++", "SE002"),
        ("x ?? y", "TE029"),
        ("x..y", "TE017"),
        ("x..=y", "TE017"),
    ];
    for (expression, code) in cases {
        f.write(
            "src/main.mb",
            format!(
                "{prelude}fn main() {{ let x := Cell {{ value: 1 }}; let y := Cell {{ value: 2 }}; let z := {expression}; }}"
            ),
        );
        let stderr = f.rejects(code);
        match expression {
            "+x" => assert!(
                stderr.contains("unary arithmetic requires a number"),
                "{stderr}"
            ),
            "x..y" | "x..=y" => {
                assert!(stderr.contains("range bounds must be integers"), "{stderr}")
            }
            "!x" => assert!(stderr.contains("expected bool, found Cell"), "{stderr}"),
            "~x" => assert!(stderr.contains("`~` requires an integer"), "{stderr}"),
            _ => {}
        }
    }
    // Positive control: user `-` still selects Neg for the same type.
    f.write(
        "src/main.mb",
        format!(
            "{prelude}fn main() -> i32 {{ let x := Cell {{ value: 42 }}; let y := -x; y.value }}"
        ),
    );
    f.both("Result: i32(42)\n");
}

#[test]
fn all_five_primitive_u32_compound_operators_match_source_and_wasm() {
    let f = make_fixture();
    // 4294967295 &= 255 -> 255; |= 3840 -> 4095; ^= 1365 -> 2730;
    // <<= 4 -> 43680; >>= 2 -> 10920; then +2 to land on 10922.
    f.write(
        "src/main.mb",
        include_str!("fixtures/wp20_s_gaps/bitwise_assign.mb"),
    );
    f.both("Result: Ok(u32(10922))\n");
}

// ---- D1 ----

#[test]
fn bodyless_and_empty_nominal_types_run_trailing_methods_in_source_and_wasm() {
    let f = make_fixture();
    f.write(
        "src/main.mb",
        "type Token; extend { fn kind(borrow self) -> i32 { 1 } }\n\
         type Empty {} extend { fn kind(borrow self) -> i32 { 41 } }\n\
         fn probe(token: borrow Token) -> i32 { token.kind() }\n\
         fn main() -> i32 { let e := Empty {}; let token := Token(); e.kind() + probe(token.borrow()) }",
    );
    f.both("Result: i32(42)\n");
}

#[test]
fn named_enum_and_struct_reference_payloads_stay_rejected() {
    let f = make_fixture();
    for source in [
        "type Named [ Held((borrow i32)?), Free ] fn main() {}",
        "type Named { r: (borrow i32)? } fn main() {}",
    ] {
        f.write("src/main.mb", source);
        let stderr = f.rejects("TE017");
        assert!(
            stderr.contains("reference type arguments require embedded-loan tracking"),
            "{source}: {stderr}"
        );
    }
}
