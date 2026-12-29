//! `mb check` runs every build stage without writing an artifact.
mod common;

use common::Fixture;
use std::process::Output;

fn fixture(source: &str) -> Fixture {
    let f = Fixture::new("memobits-check");
    f.write(
        "project.toml",
        "[package]\nname='checked'\n[host.cli]\nentry='main::main'\n",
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
    assert!(f.run(&["build", "--core"]).status.success());
    assert!(f.0.join("target/cli/checked.wasm").exists());
}

#[test]
fn check_reports_type_errors_like_build() {
    let f = fixture("fn main() -> i32 ! Error { let x: i32 = true; Ok(x) }");
    let output = f.run(&["check"]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    let checked = String::from_utf8(output.stderr).unwrap();
    assert!(checked.contains("TE"), "{checked}");
    let built = f.run(&["build", "--core"]);
    assert_eq!(String::from_utf8(built.stderr).unwrap(), checked);
    assert!(!f.0.join("target").exists());
}

#[test]
fn check_accepts_owned_text_without_an_artifact() {
    let f = fixture(r#"pub fn main() -> string { "é" }"#);
    assert!(f.run(&["check"]).status.success());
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
    let build = f.run(&["build", "--core", "--output", "out.wasm"]);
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

#[test]
fn recovery_distinguishes_shadowing_and_non_references() {
    for body in [
        r#"let broken := "a".concat("b"); take(broken); take(broken);"#,
        r#"let x := "broken".concat("b"); take(x); take(x);"#,
        r#"// broken
let x := "a".concat("b"); take(x); take(x);"#,
        r#"let x := Data { broken: 1 }; let s := "a".concat("b"); take(s); take(s);"#,
    ] {
        let f = fixture(&format!(
            "fn broken(var text: borrow string) {{}}\ntype Data {{ broken: i32 }}\nfn take(s: string) {{}}\nfn main() {{ {body} }}"
        ));
        let output = f.run(&["check"]);
        let text = String::from_utf8(output.stderr).unwrap();
        assert_eq!(error_codes(&text), ["TE017", "BE001"], "{body}: {text}");
        assert!(!f.0.join("target").exists());
    }
}

#[test]
fn recovery_tracks_reexports_without_poisoning_same_named_functions() {
    let f = fixture(
        r#"use api::renamed as bad;
fn broken() {}
fn take(s: string) {}
fn dependent() { bad("x"); let s := "x".concat("y"); take(s); take(s); }
fn main() { broken(); let s := "x".concat("y"); take(s); take(s); }"#,
    );
    f.write("src/api.mb", "pub use other::broken as renamed;");
    f.write("src/other.mb", "pub fn broken(var text: borrow string) {}");
    for command in ["check", "build", "run", "test", "ownership-project"] {
        let output = f.run(&[command]);
        let text = String::from_utf8(output.stderr).unwrap();
        assert_eq!(error_codes(&text), ["TE017", "BE001"], "{command}: {text}");
        assert!(text.contains("main.mb:5:"), "{command}: {text}");
        assert!(!f.0.join("target").exists());
    }
}

#[test]
fn recovery_distinguishes_methods_by_receiver() {
    let f = fixture(
        r#"type Bad { n: i32 } extend { fn read(borrow self, var s: borrow string) {} }
type Good { n: i32 } extend { fn read(borrow self, s: borrow string) {} }
fn take(s: string) {}
fn dependent(b: borrow Bad) { b.read("x"); let s := "x".concat("y"); take(s); take(s); }
fn main() { let g := Good { n: 1 }; g.read("x"); let s := "x".concat("y"); take(s); take(s); }"#,
    );
    let output = f.run(&["check"]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert_eq!(error_codes(&text), ["TE017", "BE001"], "{text}");
    assert!(text.contains("main.mb:5:"), "{text}");
}

#[test]
fn recovery_separates_associated_bodies_and_trailing_extension_headers() {
    let f = fixture(
        r#"interface Measure { fn measure(borrow self) -> i32; }
type Holder<T> where T: Measure { item: T }
type Bad { holder: Holder<i32> } extend {
    fn read(borrow self) { let s := "x".concat("y"); take(s); take(s); }
}
fn broken(var text: borrow string) {}
fn take(s: string) {}
type Good { n: i32 } extend {
    fn associated() { broken("x"); }
    fn read(borrow self) { let s := "x".concat("y"); take(s); take(s); }
}
fn main() { let g := Good { n: 1 }; g.read(); }"#,
    );
    let output = f.run(&["check"]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains("TE007") && text.contains("TE017"), "{text}");
    assert_eq!(text.matches("error[BE001]").count(), 1, "{text}");
    assert!(text.contains("main.mb:10:"), "{text}");
}

#[test]
fn recovery_skips_the_enclosing_body_for_a_bad_method_in_a_closure() {
    let f = fixture(
        r#"type Bad { n: i32 } extend { fn read(borrow self, var s: borrow string) {} }
fn take(s: string) {}
fn dependent() {
    let f := fn() { let b := Bad { n: 1 }; b.read("x"); };
    f();
    let s := "x".concat("y"); take(s); take(s);
}
fn main() { let s := "x".concat("y"); take(s); take(s); }"#,
    );
    let output = f.run(&["check"]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert_eq!(error_codes(&text), ["TE017", "BE001"], "{text}");
    assert!(text.contains("main.mb:8:"), "{text}");
}

#[test]
fn recovery_propagates_method_dependencies_through_default_results() {
    let f = fixture(
        r#"type Bad { n: i32 } extend { fn read(borrow self, var s: borrow string) -> i32 { 1 } }
fn take(s: string) {}
fn value(b: borrow Bad) -> i32 defaults b.read("a") { return; }
fn dependent(b: borrow Bad) { value(b); let s := "x".concat("y"); take(s); take(s); }
fn main() { let s := "x".concat("y"); take(s); take(s); }"#,
    );
    let output = f.run(&["check"]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert_eq!(error_codes(&text), ["TE017", "BE001"], "{text}");
    assert!(text.contains("main.mb:5:"), "{text}");
}

#[test]
fn recovery_respects_type_parameters_shadowing_imports() {
    let f = fixture(
        r#"use other::T;
fn take(s: string) {}
fn identity<T>(a: T) -> T { let x := "x".concat("y"); take(x); take(x); a }
fn main() { identity(42); }"#,
    );
    f.write(
        "src/other.mb",
        r#"pub interface Measure { fn measure(borrow self) -> i32; }
pub type Holder<T> where T: Measure { pub item: T }
pub type T { pub holder: Holder<i32> }"#,
    );
    let output = f.run(&["check"]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert_eq!(error_codes(&text), ["TE007", "BE001"], "{text}");
    assert!(text.contains("main.mb:3:"), "{text}");
}

#[test]
fn recovery_skips_calls_without_a_generic_method_specialization() {
    let f = fixture(
        r#"type Wrap<T> { v: T } extend { fn dup<T>(borrow self, x: T) -> u32 { 1 } }
type Good { n: i32 } extend { fn dup(borrow self) {} }
fn take(s: string) {}
fn dependent() { let w := Wrap<u32> { v: 1 }; w.dup(true); }
fn main() { let g := Good { n: 1 }; g.dup(); let s := "x".concat("y"); take(s); take(s); }"#,
    );
    let output = f.run(&["check"]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert_eq!(error_codes(&text), ["TE007", "BE001"], "{text}");
    assert!(text.contains("main.mb:5:"), "{text}");
}

#[test]
fn recovery_keeps_independent_errors_when_an_outer_closure_has_no_facts() {
    let f = fixture(
        r#"fn broken(var text: borrow string) {}
fn invalid() { let outer := fn(x) { let inner := fn() -> i32 { 1 }; inner(); }; }
fn take(s: string) {}
fn main() { let s := "x".concat("y"); take(s); take(s); }"#,
    );
    let output = f.run(&["check"]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert_eq!(error_codes(&text), ["TE017", "TE002", "BE001"], "{text}");
    assert!(text.contains("main.mb:4:"), "{text}");
}

#[test]
fn export_boundary_rejects_tuple_after_successful_source_check() {
    let f = fixture("fn main() {}\npub fn check(p: (i32, i32)) -> i32 { p.0 }\n");
    f.write("project.toml", "[package]\nname='checked'\n[host.cli]\nentry='main::main'\n[exports]\ncheck='main::check'\n");
    let checked = f.run(&["check"]);
    assert!(checked.status.success(), "{checked:?}");
    let built = f.run(&["build", "--core", "--lib", "--output", "rejected.wasm"]);
    assert_eq!(built.status.code(), Some(1), "{built:?}");
    let message = String::from_utf8_lossy(&built.stderr);
    assert!(message.contains("LE900"), "{message}");
    assert!(
        message.contains("exported signatures cannot take structs"),
        "{message}"
    );
    assert!(!f.0.join("rejected.wasm").exists());
}

#[test]
fn checked_control_flow_and_aggregate_execute_in_all_modes() {
    let f = fixture(
        r#"
type Pair { left: i32, right: i32 }
fn choose(flag: bool) -> Pair {
    if flag { Pair { left: 20, right: 22 } }
    else { Pair { left: 1, right: 2 } }
}
fn main() -> i32 {
    let p := choose(true);
    p.left + p.right
}
test fn chosen() {
    let p := choose(true);
    assert(p.left + p.right == 42);
}
"#,
    );
    for args in [
        &["check"][..],
        &["test"][..],
        &["run"][..],
        &["build", "--core", "--output", "out.wasm"][..],
        &["run", "out.wasm"][..],
    ] {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
        if args[0] == "run" {
            assert_eq!(output.stdout, b"Result: i32(42)\n");
        }
    }
}
