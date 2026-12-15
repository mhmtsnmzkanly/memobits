//! `mb check` runs every build stage without writing an artifact.
mod common;

use common::Fixture;
use std::process::Output;

fn fixture(source: &str) -> Fixture {
    let f = Fixture::new("memobits-check");
    f.write(
        "project.toml",
        "[package]\nname='checked'\nentry='main::main'\n",
    );
    f.write("src/main.mb", source);
    f
}

fn failure(output: Output, code: &str, message: &str) {
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty());
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains(code), "{text}");
    assert!(text.contains(message), "{text}");
}

#[test]
fn check_reports_explicit_borrow_access_before_whole_value_error() {
    let f = fixture(
        "type P { x: i32 } fn read(p: borrow P) {} fn main() { let p := P { x: 1 }; read(p); }",
    );
    let output = f.run(&["check"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = String::from_utf8(output.stderr).unwrap();
    let access = text
        .find("argument does not match the borrow parameter access")
        .unwrap();
    let general = text
        .find("whole arrays and structs can only be moved")
        .unwrap();
    assert!(access < general, "{text}");
    assert!(!f.0.join("target").exists());
}

#[test]
fn check_succeeds_without_writing_an_artifact() {
    let f = fixture("fn main() -> i32 ! Error { Ok(1 + 2) }");
    let output = f.run(&["check"]);
    assert!(output.status.success(), "{output:?}");
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .starts_with("Check passed"));
    assert!(!f.0.join("target").exists());
    // build still writes the artifact it always did.
    assert!(f.run(&["build"]).status.success());
    assert!(f.0.join("target/memobits/app.wasm").exists());
}

#[test]
fn check_reports_type_errors_like_build() {
    let f = fixture("fn main() -> i32 ! Error { let x: i32 = true; Ok(x) }");
    let output = f.run(&["check"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let checked = String::from_utf8(output.stderr).unwrap();
    assert!(checked.contains("TE"), "{checked}");
    let built = f.run(&["build"]);
    assert_eq!(String::from_utf8(built.stderr).unwrap(), checked);
    assert!(!f.0.join("target").exists());
}

#[test]
fn check_reports_wasm_layout_gates_without_an_artifact() {
    let f = fixture(r#"pub fn main() -> string { "é" }"#);
    failure(
        f.run(&["check"]),
        "LE900",
        "exported signatures cannot use String",
    );
    assert!(!f.0.join("target").exists());
}

#[test]
fn check_rejects_build_only_options() {
    let f = fixture("fn main() -> i32 ! Error { Ok(1) }");
    failure(
        f.run(&["check", "--output", "x.wasm"]),
        "PE004",
        "unexpected argument",
    );
}

#[test]
fn bang_result_entry_runs_in_source_and_wasm() {
    let f = fixture(
        "fn half(n: i32) -> i32? ! Error { if n > 0 { Ok(Some(n / 2)) } else { Ok(None) } }
         fn main() -> i32 ! Error {
             let ok: bool = true;
             match half(84) { Ok(o) => match o { Some(v) => if ok { Ok(v) } else { Ok(0) }, None => Ok(0) }, Err(e) => Err(e) }
         }",
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(i32(42))\n");
    assert!(source.stderr.is_empty(), "{source:?}");
    let build = f.run(&["build", "--output", "out.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "out.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: Ok(i32(42))\n");
    assert!(wasm.stderr.is_empty(), "{wasm:?}");
}

#[test]
fn check_explains_misplaced_parameter_access() {
    let f = fixture("fn wrong(share level: i32) {} fn main() -> i32 ! Error { Ok(42) }");
    let output = f.run(&["check"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert!(output.stdout.is_empty());
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains("error[SE002]: expected identifier"), "{text}");
    assert!(
        text.contains(
            "help: write parameter access after the colon: `name: borrow T` or `name: share T`"
        ),
        "{text}"
    );
    assert!(!f.0.join("target").exists());
}

#[test]
fn check_reports_type_and_ownership_errors_in_independent_functions() {
    let f = fixture(
        r#"fn bad_type() -> i32 { true }
fn take(value: string) {}
fn main() {
    bad_type();
    let value := "hello".concat(" world");
    take(value);
    take(value);
}"#,
    );
    for command in ["check", "build", "run", "test", "ownership-project"] {
        let output = f.run(&[command]);
        assert_eq!(output.status.code(), Some(1), "{command}: {output:?}");
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(text.contains("TE"), "{command}: {text}");
        assert!(text.contains("BE001"), "{command}: {text}");
        assert!(!f.0.join("target").exists());
    }
}

#[test]
fn check_reports_independent_ownership_errors_when_invalid_function_has_closures() {
    let f = fixture(
        r#"fn bad_type() -> i32 {
    let capture := 4;
    let read := fn() -> i32 { capture };
    read();
    true
}
fn take(value: string) {}
fn main() {
    let value := "hello".concat(" world");
    take(value);
    take(value);
}"#,
    );
    let output = f.run(&["check"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains("TE"), "{text}");
    assert!(text.contains("BE001"), "{text}");
    assert!(!f.0.join("target").exists());
}

#[test]
fn check_recovers_with_nested_and_independent_closures() {
    for bad in [
        r#"let a := 2; let f := fn() -> i32 { let g := fn() -> i32 { a }; g() }; f(); true"#,
        r#"let f := fn() -> i32 { true }; f(); 0"#,
    ] {
        let source = format!(
            r#"fn bad_type() -> i32 {{ {bad} }}
fn take(value: string) {{}}
fn main() {{
    let n := 7;
    let good := fn() -> i32 {{ n }};
    good();
    let value := "hello".concat(" world");
    take(value);
    take(value);
}}"#
        );
        let f = fixture(&source);
        let output = f.run(&["check"]);
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(text.contains("TE"), "{text}");
        assert!(text.contains("BE001"), "{text}");
        assert!(!f.0.join("target").exists());
    }
}

#[test]
fn check_reports_independent_ownership_errors_when_method_body_has_type_error() {
    let f = fixture(
        r#"type Counter { value: i32 } extend {
    fn invalid(borrow self) -> i32 { let captured := self.value; let f := fn() -> i32 { captured }; f(); true }
}
fn take(value: string) {}
fn main() {
    let value := "hello".concat(" world");
    take(value);
    take(value);
}"#,
    );
    let output = f.run(&["check"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains("TE"), "{text}");
    assert!(text.contains("BE001"), "{text}");
    assert!(!f.0.join("target").exists());
}

#[test]
fn check_recovers_from_interface_method_type_errors() {
    let f = fixture(
        r#"interface Measure { fn value(borrow self) -> i32; }
type Counter { value: i32 }
extend Counter of Measure { fn value(borrow self) -> i32 { true } }
fn take(value: string) {}
fn main() { let text := "a".concat("b"); take(text); take(text); }"#,
    );
    let output = f.run(&["check"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains("TE"), "{text}");
    assert!(text.contains("BE001"), "{text}");
}

#[test]
fn diagnostics_recover_from_generic_function_and_method_body_errors() {
    for declaration_and_calls in [
        r#"fn bad<T>(value: T) -> i32 { true } | bad(1); bad(false);"#,
        r#"type Counter { n: i32 } extend { fn bad<T>(borrow self, value: T) -> i32 { let local := 1; let read := fn() -> i32 { local }; read(); true } } | let counter := Counter { n: 0 }; counter.bad(1); counter.bad(false);"#,
    ] {
        let (declarations, calls) = declaration_and_calls.split_once('|').unwrap();
        let source = format!(
            r#"{declarations}
fn take(value: string) {{}}
fn main() {{ {calls} let value := "hello".concat("!"); take(value); take(value); }}"#
        );
        let fixture = fixture(&source);
        for command in ["check", "build", "run"] {
            let output = fixture.run(&[command]);
            assert_eq!(output.status.code(), Some(1), "{command}: {output:?}");
            let text = String::from_utf8(output.stderr).unwrap();
            assert!(text.contains("TE002"), "{command}: {text}");
            assert!(text.contains("BE001"), "{command}: {text}");
            assert!(!fixture.0.join("target").exists());
        }
    }
}

fn error_codes(text: &str) -> Vec<&str> {
    text.match_indices("error[")
        .map(|(start, _)| &text[start + 6..start + 11])
        .collect()
}

#[test]
fn declaration_errors_poison_only_their_dependents() {
    // Each case pairs a declaration-level type error with an independent
    // ownership error in `main`; the dependents of the broken declaration
    // are skipped instead of being lowered from invalid declarations.
    for (declarations, code) in [
        // A bad function signature, used through another function.
        (
            r#"fn broken(var text: borrow string) -> i32 { 1 }
fn dependent(text: borrow string) -> i32 { broken(text) }"#,
            "TE017",
        ),
        // A bad field type, used through signatures and bodies.
        (
            r#"interface Measure { fn measure(borrow self) -> i32; }
type Holder<T> where T: Measure { item: T }
type Bad { holder: Holder<i32> }
fn make(bad: Bad) -> Bad { bad }
fn dependent(bad: Bad) -> i32 { let again := make(bad); 0 }"#,
            "TE007",
        ),
        // A bad extension header and a bad method signature.
        (
            r#"interface Measure { fn measure(borrow self) -> i32; }
type Holder<T> where T: Measure { item: T }
extend Holder<i32> { fn size(borrow self) -> i32 { 1 } }
type Counter { n: i32 }
extend { fn view(borrow self, var other: borrow string) -> i32 { 1 } }
fn dependent(counter: borrow Counter) -> i32 { counter.view("x") }"#,
            "TE017",
        ),
    ] {
        let source = format!(
            r#"{declarations}
fn take(value: string) {{}}
fn main() {{
    let value := "hello".concat(" world");
    take(value);
    take(value);
}}"#
        );
        let f = fixture(&source);
        for command in ["check", "build", "run", "test", "ownership-project"] {
            let output = f.run(&[command]);
            assert_eq!(output.status.code(), Some(1), "{command}: {output:?}");
            let text = String::from_utf8(output.stderr).unwrap();
            assert!(text.contains(code), "{command}: {text}");
            assert!(text.contains("BE001"), "{command}: {text}");
            assert!(!f.0.join("target").exists(), "{command}");
        }
    }
}

#[test]
fn dependents_of_a_broken_declaration_report_nothing_more() {
    // `dependent` and `indirect` rely on `broken`; analyzing them would
    // report the move in `dependent` as well. Only the declaration error and
    // the independent error in another module are reported.
    let f = fixture(
        r#"use helpers::take;
fn broken(var text: borrow string) -> i32 { 1 }
fn dependent() -> i32 { let owned := "a".concat("b"); take(owned); broken(owned.borrow()) }
fn indirect() -> i32 { dependent() }
fn main() -> i32 { 0 }"#,
    );
    f.write(
        "src/helpers.mb",
        r#"pub fn take(value: string) {}
fn independent() {
    let value := "hello".concat(" world");
    take(value);
    take(value);
}"#,
    );
    for command in ["check", "build", "run", "test", "ownership-project"] {
        let output = f.run(&[command]);
        assert_eq!(output.status.code(), Some(1), "{command}: {output:?}");
        let text = String::from_utf8(output.stderr).unwrap();
        assert_eq!(error_codes(&text), ["TE017", "BE001"], "{command}: {text}");
        assert!(text.contains("helpers.mb:5:10"), "{command}: {text}");
        assert!(!f.0.join("target").exists(), "{command}");
    }
}
