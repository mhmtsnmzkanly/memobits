#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn compile_time_and_runtime_calls_agree() {
    let f = app_fixture("formula", "formula");
    f.write(
        "src/math.mb",
        r#"
pub const fn bytes(n: u32, width: u32) -> u32 => n * width;
pub const fn size(n: u32) -> u32 { bytes(n, 2) }
pub const fn below(n: u32) -> bool { n != 0 && 42 / n < 3 }
"#,
    );
    f.write("src/facade.mb", "pub use math::size as len;");
    assert_eq!(
        f.result(
            r#"
use facade::len;
const SIZE: u32 = len(21);
const EMPTY: bool = math::below(0);
const fn plus(n: u32) -> u32 { n + 1 }
const fn keep(x: bool) -> bool { x || math::below(0) }
const FLAG: bool = keep(true);
const DOUBLE: u32 = plus(plus(40));
fn main() -> i32 {
 let data: array<u8, SIZE> = [1; SIZE];
 assert(data[41] == 1);
 assert(DOUBLE == SIZE);
 assert(FLAG);
 assert(!EMPTY);
 assert(math::below(0) == EMPTY);
 assert(len(21) == SIZE);
 SIZE as i32
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn reject_invalid_bodies_and_calls_even_when_unused() {
    let f = app_fixture("const-invalid", "formula");
    for src in [
        "const fn f(x: string) -> u32 { x.len() }",
        "const fn f(x: borrow u32) -> u32 { x }",
        "const fn f(var x: u32) -> u32 { x }",
        "const fn f(x: u32 = 1) -> u32 { x }",
        "const fn f<T>(x: T) -> T { x }",
        "const fn f() -> u32 { loop {} }",
        "const fn f() -> u32 { let x := 1; x }",
        "fn g() -> u32 { 42 } const fn f() -> u32 { g() }",
        "const fn f(n: u32) -> u32 { n } const fn g() -> u32 { f(n: 1) }",
    ] {
        f.rejects(
            &format!("{src} fn main() -> i32 {{ 0 }}"),
            "LE005",
            "const fn",
        );
    }
    f.rejects(
        "const fn f(x: bool) -> bool { x || 3 } fn main() -> i32 { 0 }",
        "TE002",
        "bool",
    );
    f.rejects("const fn f(n: u32) -> u32 { g(n) } const fn g(n: u32) -> u32 { f(n) } fn main() -> i32 { 0 }","LE004","cycle");
}

#[test]
fn argument_and_arithmetic_errors_are_located() {
    let f = app_fixture("const-errors", "formula");
    for (init, code, hint) in [
        ("bump(255)", "LE001", "app::bump"),
        ("bump(1u32)", "TE002", "expected u8"),
        ("bump()", "TE010", "expects"),
        ("div(0)", "LE002", "division"),
    ] {
        f.rejects(&format!("const fn bump(n: u8) -> u8 {{ n + 1 }} const fn div(n: u8) -> u8 {{ 42 / n }} const N: u8 = {init}; fn main() -> i32 {{ 0 }}"),code,hint);
    }
    f.write("src/math.mb", "const fn secret() -> u32 { 42 }");
    f.rejects(
        "const N: u32 = math::secret(); fn main() -> i32 { N as i32 }",
        "ME007",
        "private",
    );
}

#[test]
fn work_and_depth_are_independent_limits() {
    let f = app_fixture("const-depth", "formula");
    let mut src = String::from("const fn f00(x: u32) -> u32 { x * 2 }\n");
    for i in 1..=10 {
        let prev = i - 1;
        src += &format!("const fn f{i:02}(x: u32) -> u32 {{ f{prev:02}(x) + f{prev:02}(x) }}\n");
    }
    assert_eq!(f.result(&format!("{src}const A: u32 = Z + f09(1); const Z: u32 = f09(1); fn main() -> i32 {{ A as i32 }}")),"Result: i32(2048)");
    f.rejects(
        &format!("{src}const A: u32 = f10(1); fn main() -> i32 {{ 0 }}"),
        "LE006",
        "step budget",
    );
    for i in 11..=64 {
        let prev = i - 1;
        src += &format!("const fn f{i:02}(x: u32) -> u32 {{ f{prev:02}(x) }}\n");
    }
    f.rejects(&format!("{src}fn main() -> i32 {{ 0 }}"), "LE006", "depth");
}

#[test]
fn qualified_source_package_export_folds_without_a_runtime_call() {
    let f = app_fixture("const-package", "formula");
    f.write("project.toml", "[package]\nname='app'\n[host.cli]\nentry='app::main'\n[dependencies.geometry]\ntype='source'\npath='lib'\nimport=[]\n");
    f.write(
        "lib/project.toml",
        "[package]\nname='math'\n[exports]\nbytes='api::twice'\n",
    );
    f.write(
        "lib/src/api.mb",
        "pub const fn twice(n: u32) -> u32 { n * 2 }",
    );
    f.write(
        "src/app.mb",
        "use geometry; const SIZE: u32 = geometry::bytes(21); fn main() -> i32 { SIZE as i32 }",
    );
    assert!(f.run(&["lock"]).status.success());
    let output = f.run(&["build", "--core", "--output", "folded.wasm"]);
    assert!(output.status.success(), "{output:?}");
    let bytes = std::fs::read(f.0.join("folded.wasm")).unwrap();
    for part in wasmparser::Parser::new(0).parse_all(&bytes) {
        if let wasmparser::Payload::CodeSectionEntry(body) = part.unwrap() {
            for op in body.get_operators_reader().unwrap() {
                assert!(!matches!(op.unwrap(), wasmparser::Operator::I32Mul));
            }
        }
    }
    assert_eq!(f.run(&["run", "folded.wasm"]).stdout, b"Result: i32(42)\n");
}

#[test]
fn nested_constant_arguments_share_a_depth_guard() {
    let f = app_fixture("const-depth-mixed", "formula");
    let mut src = String::from("const fn id(n: u32) -> u32 { n }\n");
    for i in 0..40 {
        src += &format!("const A{i:02}: u32 = id(id(A{:02}));\n", i + 1);
    }
    src += "const A40: u32 = 42; fn main() -> i32 { 0 }";
    f.rejects(&src, "LE006", "depth");
}
