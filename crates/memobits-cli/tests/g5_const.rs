//! G5: module-level constants `const NAME: T = expr;`.
//!
//! Runtime checks run from source and from the standalone Wasm artifact.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "memobits-g5-const-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }

    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn project(f: &Fixture, build: &str, source: &str) {
    let build = if build.is_empty() {
        String::new()
    } else {
        format!("[build]\n{build}\n")
    };
    f.write(
        "project.toml",
        &format!("[package]\nname='g5'\nentry='main::main'\n{build}"),
    );
    f.write("src/main.mb", source);
}

const OK: &str = "Result: i32(42)\n";

/// Run from source and from the standalone artifact; both must print
/// `Result: i32(42)` and nothing on stderr.
fn run_source_and_wasm(f: &Fixture) {
    let source = f.run(&["run"]);
    assert!(
        source.status.success() && source.stderr.is_empty(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&source.stdout), OK);
    let build = f.run(&["build", "--output", "g5.wasm"]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "g5.wasm"]);
    assert!(
        wasm.status.success() && wasm.stderr.is_empty(),
        "Wasm failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&wasm.stdout), OK);
}

/// `mb check` must fail with `code` and mention `text`; returns stderr.
fn rejects(f: &Fixture, source: &str, code: &str, text: &str) -> String {
    f.write("src/main.mb", source);
    let check = f.run(&["check"]);
    assert!(!check.status.success(), "expected {code} for:\n{source}");
    let stderr = String::from_utf8_lossy(&check.stderr).into_owned();
    assert!(
        stderr.contains(&format!("error[{code}]")),
        "expected {code} for:\n{source}\ngot: {stderr}"
    );
    assert!(
        stderr.contains(text),
        "expected `{text}` for:\n{source}\ngot: {stderr}"
    );
    stderr
}

fn runs(f: &Fixture, source: &str) {
    project(f, "", source);
    run_source_and_wasm(f);
}

#[test]
fn every_const_type_works_from_source_and_wasm() {
    let f = Fixture::new();
    runs(
        &f,
        include_str!("fixtures/g5_const/scalar_types.mb"),
    );
}

#[test]
fn const_expressions_use_checked_arithmetic_casts_and_operators() {
    let f = Fixture::new();
    runs(
        &f,
        include_str!("fixtures/g5_const/constant_expressions.mb"),
    );
}

#[test]
fn constants_cross_modules_and_may_appear_in_any_order() {
    let f = Fixture::new();
    f.write(
        "src/geometry.mb",
        "use limits::{SIDES, SCALE as FACTOR};\n\
         pub const PERIMETER: u32 = SIDES * FACTOR * UNIT;\n\
         pub const UNIT: u32 = 5;\n\
         const PRIVATE_ONE: u32 = 1;\n\
         pub const DERIVED: u32 = PRIVATE_ONE + 1;\n",
    );
    f.write(
        "src/limits.mb",
        "pub const SIDES: u32 = 4;\npub const SCALE: u32 = 3;\npub const NAME: string = \"limits\";\n",
    );
    project(
        &f,
        "",
        include_str!("fixtures/g5_const/cross_module_constants.mb"),
    );
    run_source_and_wasm(&f);
    // Private constants stay private; unknown members are diagnosed.
    rejects(
        &f,
        "use geometry::PRIVATE_ONE;\nfn main() -> i32 { 0 }\n",
        "ME007",
        "definition 'geometry::PRIVATE_ONE' is private",
    );
    rejects(
        &f,
        "use geometry;\nfn main() -> i32 { let x := geometry::PRIVATE_ONE; 0 }\n",
        "ME007",
        "definition 'geometry::PRIVATE_ONE' is private",
    );
    rejects(
        &f,
        "use geometry::MISSING;\nfn main() -> i32 { 0 }\n",
        "ME006",
        "geometry::MISSING",
    );
    // A const is not a type and not an entry point.
    rejects(
        &f,
        "use limits::SIDES;\nfn f(x: SIDES) {}\nfn main() -> i32 { 0 }\n",
        "ME008",
        "is not a type",
    );
}

#[test]
fn array_lengths_const_arguments_repeat_counts_and_range_bounds_use_constants() {
    let f = Fixture::new();
    runs(
        &f,
        include_str!("fixtures/g5_const/array_and_range_constants.mb"),
    );
    rejects(
        &f,
        "const SIZE: u32 = 4;\nfn main() -> i32 { let a: array<u8, SIZE> = [1, 2, 3, 4]; a[SIZE] as i32 }\n",
        "TE008",
        "constant array index 4 is out of bounds for length 4",
    );
    rejects(
        &f,
        "const SIZE: u8 = 4;\nfn f(a: array<u8, SIZE>) {}\nfn main() -> i32 { 0 }\n",
        "TE017",
        "an array length or const argument must be a u32 constant",
    );
    rejects(
        &f,
        "fn main() -> i32 { let a := [0; MISSING]; 0 }\n",
        "NE001",
        "unknown constant 'MISSING'",
    );
    rejects(
        &f,
        "const SIZE: u8 = 4;\nfn main() -> i32 { let a := [0; SIZE]; 0 }\n",
        "TE017",
        "an array repeat count must be a u32 constant",
    );
}

#[test]
fn interpolation_reads_constants_as_identifiers() {
    let f = Fixture::new();
    runs(
        &f,
        include_str!("fixtures/g5_const/interpolation_constants.mb"),
    );
    // Float constants fold with Rust's `Display` text (see f3_floats.rs).
    runs(
        &f,
        "const RATE: f64 = 1.5;\nfn main() -> i32 { let s := \"{RATE}\"; assert(s.len() == 3); 42 }\n",
    );
}

#[test]
fn local_names_shadow_constants() {
    let f = Fixture::new();
    runs(
        &f,
        include_str!("fixtures/g5_const/shadowing.mb"),
    );
}

#[test]
fn string_constants_are_static_literals_without_the_alloc_layer() {
    let f = Fixture::new();
    project(
        &f,
        "alloc = false",
        include_str!("fixtures/g5_const/no_alloc_strings.mb"),
    );
    run_source_and_wasm(&f);
    let wasm = fs::read(f.0.join("g5.wasm")).unwrap();
    let memory = wasmparser::Parser::new(0)
        .parse_all(&wasm)
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("literal data needs a memory")
        .unwrap();
    assert_eq!(memory.maximum, Some(memory.initial), "no heap growth");
}

#[test]
fn const_errors_use_exact_codes() {
    let f = Fixture::new();
    project(&f, "", "fn main() {}\n");
    // Overflow, division by zero and shift counts keep the LE codes and the
    // wording of statically known expressions.
    for source in [
        "const A: u8 = 255 + 1;",
        "const A: u32 = 4294967295 * 2;",
        "const A: i32 = -2147483647 - 2;",
        "const N: i8 = -128;\nconst A: i8 = -N;",
        "const B: i8 = 127;\nconst A: i8 = B + 1;",
        "const B: u64 = 18446744073709551615;\nconst A: u64 = B + 1;",
        "const A: i32 = -2147483648 / -1;",
        "const A: u32 = 0 - 1;",
    ] {
        rejects(
            &f,
            &format!("{source}\nfn main() {{}}\n"),
            "LE001",
            "integer overflow in statically known expression",
        );
    }
    for source in [
        "const A: u32 = 1 / 0;",
        "const A: u32 = 5 % 0;",
        "const Z: u32 = 0;\nconst A: u32 = 5 / Z;",
        "const A: i32 = 1 / (3 - 3);",
    ] {
        rejects(
            &f,
            &format!("{source}\nfn main() {{}}\n"),
            "LE002",
            "division or remainder by zero",
        );
    }
    for source in [
        "const A: u32 = 1 << 32;",
        "const N: u32 = 40;\nconst A: u32 = 1 >> N;",
    ] {
        rejects(
            &f,
            &format!("{source}\nfn main() {{}}\n"),
            "LE003",
            "u32 shift count must be less than 32",
        );
    }
    // Errors are reported even for a constant nothing uses.
    rejects(
        &f,
        "const UNUSED: u8 = 255 + 1 - 1;\nfn main() {}\n",
        "LE001",
        "integer overflow",
    );
    // Literals must fit the declared type.
    rejects(
        &f,
        "const A: u8 = 256;\nfn main() {}\n",
        "TE008",
        "integer literal does not fit u8",
    );
    rejects(
        &f,
        "const A: u32 = -1;\nfn main() {}\n",
        "TE002",
        "expected u32, found i32",
    );
    // The value type must match the declared type; there is no coercion.
    rejects(
        &f,
        "const A: u32 = true;\nfn main() {}\n",
        "TE002",
        "expected u32, found bool",
    );
    rejects(
        &f,
        "const A: f64 = 1;\nfn main() {}\n",
        "TE002",
        "expected f64, found i32",
    );
    rejects(
        &f,
        "const A: bool = 1;\nfn main() {}\n",
        "TE002",
        "expected bool, found i32",
    );
    rejects(
        &f,
        "const A: string = 'c';\nfn main() {}\n",
        "TE002",
        "expected string, found char",
    );
    rejects(
        &f,
        "const A: u8 = 1;\nconst B: u32 = A;\nfn main() {}\n",
        "TE002",
        "expected u32, found u8",
    );
    rejects(
        &f,
        "const A: u8 = 1;\nconst B: u32 = A + 1000;\nfn main() {}\n",
        "TE008",
        "integer literal does not fit u8",
    );
    // The type annotation is required and must be a simple scalar type.
    rejects(
        &f,
        "const A = 5;\nfn main() {}\n",
        "SE002",
        "needs a type annotation",
    );
    for ty in ["Foo", "array<u8, 2>", "u8?", "String", "i32 ! Error"] {
        rejects(
            &f,
            &format!("const A: {ty} = 5;\nfn main() {{}}\n"),
            "TE017",
            "a const type must be an integer type, f32, f64, bool, char or string",
        );
    }
}

#[test]
fn cycles_name_the_constants_involved() {
    let f = Fixture::new();
    project(&f, "", "fn main() {}\n");
    let stderr = rejects(
        &f,
        "const A: u32 = A;\nfn main() {}\n",
        "LE004",
        "constant cycle: A -> A",
    );
    assert!(stderr.contains("src/main.mb:1:"), "{stderr}");
    rejects(
        &f,
        "const A: u32 = B;\nconst B: u32 = C + 1;\nconst C: u32 = A * 2;\nfn main() {}\n",
        "LE004",
        "constant cycle: A -> B -> C -> A",
    );
    // A cycle through two modules names the modules.
    f.write("src/other.mb", "use main::A;\npub const B: u32 = A + 1;\n");
    let stderr = rejects(
        &f,
        "use other::B;\npub const A: u32 = B;\nfn main() {}\n",
        "LE004",
        "constant cycle:",
    );
    assert!(stderr.contains("other::B"), "{stderr}");
    assert!(stderr.contains("main::A"), "{stderr}");
    // A cycle is reported once and does not hide later independent errors.
    let stderr = rejects(
        &f,
        "const A: u32 = B;\nconst B: u32 = A;\nconst C: u8 = 255 + 1;\nfn main() {}\n",
        "LE004",
        "constant cycle: A -> B -> A",
    );
    assert_eq!(stderr.matches("error[LE004]").count(), 1, "{stderr}");
    assert!(stderr.contains("error[LE001]"), "{stderr}");
    // Dependencies that are not cycles are fine, in any order.
    project(
        &f,
        "",
        "const C: u32 = B + A;\nconst B: u32 = A * 2;\nconst A: u32 = 4;\nfn main() -> i32 { if C == 12 { 42 } else { 1 } }\n",
    );
    run_source_and_wasm(&f);
}

#[test]
fn non_constant_initializers_are_rejected() {
    let f = Fixture::new();
    project(&f, "", "fn main() {}\n");
    for (source, text) in [
        (
            "fn f() -> u32 { 1 }\nconst A: u32 = f();",
            "a call is not allowed in a const initializer",
        ),
        (
            "fn f() -> u32 { 1 }\nconst A: u32 = f;",
            "`f` is not a constant",
        ),
        (
            "type Color [ Red, Green ]\nconst A: u32 = Color::Red;",
            "`Color::Red` is not a constant",
        ),
        (
            "const A: u32 = if true { 1 } else { 2 };",
            "a block, `if` or `match` is not allowed",
        ),
        (
            "const A: u32 = { 1 };",
            "a block, `if` or `match` is not allowed",
        ),
        (
            "const A: string = \"x\".concat(\"y\");",
            "a call is not allowed",
        ),
        (
            "const N: u32 = 3;\nconst A: string = \"n={N}\";",
            "string interpolation is not allowed in a const initializer",
        ),
        (
            "const A: u32 = [1, 2][0];",
            "this expression is not allowed",
        ),
    ] {
        rejects(&f, &format!("{source}\nfn main() {{}}\n"), "LE005", text);
    }
    // A name that does not exist at all is an ordinary unknown name.
    rejects(
        &f,
        "const A: u32 = missing;\nfn main() {}\n",
        "NE001",
        "unknown name 'missing'",
    );
    // Locals do not exist at module level; a function parameter name is
    // unknown in an initializer.
    rejects(
        &f,
        "fn f(x: u32) -> u32 { x }\nconst A: u32 = x;\nfn main() {}\n",
        "NE001",
        "unknown name 'x'",
    );
}

#[test]
fn constants_follow_the_value_namespace_and_are_read_only() {
    let f = Fixture::new();
    project(&f, "", "fn main() {}\n");
    // A const and a function, type or second const share one namespace.
    for source in [
        "const A: u32 = 1;\nfn A() {}",
        "fn A() {}\nconst A: u32 = 1;",
        "const A: u32 = 1;\ntype A { x: u32 }",
        "const A: u32 = 1;\nconst A: u32 = 2;",
    ] {
        rejects(
            &f,
            &format!("{source}\nfn main() {{}}\n"),
            "ME005",
            "duplicate module binding 'A'",
        );
    }
    // An import cannot reuse a local const name either.
    f.write("src/other.mb", "pub const A: u32 = 1;\n");
    rejects(
        &f,
        "use other::A;\nconst A: u32 = 2;\nfn main() {}\n",
        "ME005",
        "duplicate module binding 'A'",
    );
    // Assignment, compound assignment and mutation through a place.
    for body in ["A = 2;", "A += 1;", "A[0] = 1;"] {
        rejects(
            &f,
            &format!("const A: u32 = 1;\nfn main() {{ {body} }}\n"),
            "TE004",
            "cannot assign to constant 'A'",
        );
    }
    // A constant is not callable or a type.
    f.write("src/other.mb", "");
    rejects(
        &f,
        "const A: u32 = 1;\nfn main() { let x := A(); }\n",
        "TE011",
        "expression is not callable",
    );
    // A pattern identifier that names a constant is a constant pattern (G7);
    // its type must be the matched type.
    rejects(
        &f,
        "const ZERO: u32 = 0;\nfn main() -> i32 { match 1 { ZERO => 1, _ => 2 } }\n",
        "TE030",
        "type 'i32'",
    );
}

#[test]
fn constants_inline_their_values_in_tests_and_standalone_analysis() {
    let f = Fixture::new();
    project(
        &f,
        "",
        include_str!("fixtures/g5_const/test_and_analysis.mb"),
    );
    let test = f.run(&["test"]);
    assert!(
        test.status.success() && test.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&test.stderr)
    );
    let text = String::from_utf8_lossy(&test.stdout);
    assert!(text.contains("2 passed"), "{text}");
    let check = f.run(&["check"]);
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    // The standalone analysis commands fold constants of a single file too.
    f.write(
        "single.mb",
        "const N: u32 = 4;\nfn f(a: array<u8, N>) -> u32 { N }\nfn main() -> i32 { 0 }\n",
    );
    for command in ["analyze", "ownership"] {
        let out = f.run(&[command, "single.mb"]);
        assert!(
            out.status.success(),
            "{command}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    f.write("single.mb", "const N: u8 = 255 + 1;\nfn main() {}\n");
    let out = f.run(&["analyze", "single.mb"]);
    assert!(!out.status.success());
    assert!(String::from_utf8_lossy(&out.stderr).contains("error[LE001]"));
    // The syntax command only parses.
    let out = f.run(&["syntax", "single.mb"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn constants_participate_in_static_checks_like_literals() {
    let f = Fixture::new();
    project(&f, "", "fn main() {}\n");
    // A constant operand of a statically known expression overflows at
    // compile time exactly as the literal would.
    rejects(
        &f,
        "const TOP: u8 = 255;\nfn main() -> i32 { let x: u8 = TOP + 1; x as i32 }\n",
        "LE001",
        "integer overflow in statically known expression",
    );
    rejects(
        &f,
        "const ZERO: i32 = 0;\nfn main() -> i32 { 10 / ZERO }\n",
        "LE002",
        "division or remainder by zero",
    );
    rejects(
        &f,
        "const SHIFT: u32 = 33;\nfn main() -> i32 { let x: u32 = 1; (x << SHIFT) as i32 }\n",
        "LE003",
        "u32 shift count must be less than 32",
    );
    // Types still must match at the use site.
    rejects(
        &f,
        "const SMALL: u8 = 1;\nfn main() -> i32 { let x: u32 = 1; (x + SMALL) as i32 }\n",
        "TE002",
        "expected u32, found u8",
    );
    // A literal beside a constant takes the constant's type.
    project(
        &f,
        "",
        "const SMALL: u8 = 200;\nfn main() -> i32 { let x := 1 + SMALL; let y := SMALL - 100; if x == 201 && y == 100 { 42 } else { 1 } }\n",
    );
    run_source_and_wasm(&f);
    // Dynamic overflow with a constant operand still traps at run time.
    project(
        &f,
        "",
        "const TOP: u8 = 255;\nfn bump(n: u8) -> u8 { n + TOP }\nfn main() -> i32 { bump(1) as i32 }\n",
    );
    let out = f.run(&["run"]);
    assert!(!out.status.success());
}
