//! Regression tests for four compiler type-checking and lowering bugs:
//!
//! 1. `type` aliases bypassing generic `where` bounds (`TE007`).
//! 2. Dead tail expressions after diverging statements skipping type checks (`TE002`).
//! 3. Array repetition `[value; N]` of owned `fn(...)` / `var fn(...)` closures (`TE017`, never `TE018`).
//! 4. Generic functions and generic types with concrete `where` bound violations (`TE007`).

use memobits_analysis::{check_resolved_types, check_types, lower_module, lower_resolved};
use memobits_diagnostics::{Diagnostic, SourceId};
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use memobits_syntax::parse;
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT_FIXTURE: AtomicUsize = AtomicUsize::new(0);

struct ProjectFixture(PathBuf);

impl ProjectFixture {
    fn new(main: &str) -> Self {
        let root = std::env::temp_dir().join(format!(
            "mb-compiler-bug-regressions-{}-{}",
            std::process::id(),
            NEXT_FIXTURE.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("project.toml"),
            "[package]\nname='test'\n[host.cli]\nentry='main::main'\n",
        )
        .unwrap();
        fs::write(root.join("src/main.mb"), main).unwrap();
        Self(root)
    }

    fn check(&self) -> Vec<Diagnostic> {
        let project = Project::load(&self.0, None).unwrap();
        let resolution = resolve(&project, Target::Application);
        assert!(
            resolution.diagnostics.is_empty(),
            "unexpected resolution diagnostics: {:?}",
            resolution.diagnostics
        );
        check_resolved_types(&project, &resolution)
    }

    fn lower(&self) -> Result<memobits_ir::Program, Vec<Diagnostic>> {
        let project = Project::load(&self.0, None).unwrap();
        let resolution = resolve(&project, Target::Application);
        assert!(
            resolution.diagnostics.is_empty(),
            "unexpected resolution diagnostics: {:?}",
            resolution.diagnostics
        );
        lower_resolved(&project, &resolution)
    }
}

impl Drop for ProjectFixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn check_standalone(source: &str) -> Vec<Diagnostic> {
    let parsed = parse(SourceId(701), source);
    assert!(
        parsed.diagnostics.is_empty(),
        "unexpected parse diagnostics for:\n{source}\n{:?}",
        parsed.diagnostics
    );
    check_types(&parsed.module)
}

fn lower_standalone(source: &str) -> Result<memobits_ir::Program, Vec<Diagnostic>> {
    let parsed = parse(SourceId(702), source);
    assert!(
        parsed.diagnostics.is_empty(),
        "unexpected parse diagnostics for:\n{source}\n{:?}",
        parsed.diagnostics
    );
    lower_module(&parsed.module, "test", &["main".into()])
}

fn codes(diagnostics: &[Diagnostic]) -> Vec<String> {
    diagnostics.iter().map(|d| d.code.to_string()).collect()
}

fn assert_has_code(diagnostics: &[Diagnostic], expected: &str, context: &str) {
    let found = codes(diagnostics);
    assert!(
        found.iter().any(|code| code == expected),
        "{context}: expected {expected}, got {found:?} ({diagnostics:?})"
    );
}

fn assert_no_code(diagnostics: &[Diagnostic], forbidden: &str, context: &str) {
    let found = codes(diagnostics);
    assert!(
        !found.iter().any(|code| code == forbidden),
        "{context}: did not expect {forbidden}, got {found:?} ({diagnostics:?})"
    );
}

const TAG_PREAMBLE: &str = "\
interface Tag {}
type NoTag { x: i32 }
type HasTag { x: i32 }
extend HasTag of Tag {}
type Holder<T> where T: Tag { val: T }
type MaybeTag<T> where T: Tag [ Empty, Full(T) ]
";

// -----------------------------------------------------------------------------
// Bug 1: `type` aliases and generic `where` bounds (`TE007`)
// -----------------------------------------------------------------------------

#[test]
fn bug1_unused_struct_alias_violating_where_bound_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        type BadAlias = Holder<NoTag>;
        fn main() -> i32 {{ 0 }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "unused BadAlias");
    let lower_errors = fixture.lower().expect_err("lowering must reject BadAlias");
    assert_has_code(&lower_errors, "TE007", "lowering unused BadAlias");
}

#[test]
fn bug1_constructed_struct_alias_violating_where_bound_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        type BadAlias = Holder<NoTag>;
        fn main() -> i32 {{
            let h: BadAlias = BadAlias {{ val: NoTag {{ x: 10 }} }};
            h.val.x
        }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "constructed BadAlias");
    let lower_errors = fixture
        .lower()
        .expect_err("lowering must reject constructed BadAlias");
    assert_has_code(&lower_errors, "TE007", "lowering constructed BadAlias");
}

#[test]
fn bug1_enum_alias_violating_where_bound_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        type BadEnum = MaybeTag<NoTag>;
        fn main() -> i32 {{
            let m: BadEnum = BadEnum::Empty;
            0
        }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "enum alias BadEnum");
    let lower_errors = fixture.lower().expect_err("lowering must reject BadEnum");
    assert_has_code(&lower_errors, "TE007", "lowering BadEnum");
}

#[test]
fn bug1_phantom_generic_alias_wrapping_invalid_bounded_type_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        type Phantom<T> {{ x: i32 }}
        type BadPhantom = Phantom<Holder<NoTag>>;
        fn main() -> i32 {{ 0 }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "BadPhantom");
    let lower_errors = fixture
        .lower()
        .expect_err("lowering must reject BadPhantom");
    assert_has_code(&lower_errors, "TE007", "lowering BadPhantom");
}

#[test]
fn bug1_valid_alias_satisfying_where_bound_succeeds() {
    let source = format!(
        "{TAG_PREAMBLE}
        type GoodAlias = Holder<HasTag>;
        fn main() -> i32 {{
            let h: GoodAlias = GoodAlias {{ val: HasTag {{ x: 7 }} }};
            h.val.x
        }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let program = fixture
        .lower()
        .unwrap_or_else(|errors| panic!("valid alias should lower: {errors:?}"));
    program.validate().unwrap();
}

// -----------------------------------------------------------------------------
// Bug 2: Dead tail expressions after diverging statements (`TE002`)
// -----------------------------------------------------------------------------

#[test]
fn bug2_dead_tail_after_return_in_nonunit_function_is_te002() {
    let source = r#"fn f() -> i32 { return 42; "not an i32" }"#;
    let diagnostics = check_standalone(source);
    assert_has_code(&diagnostics, "TE002", source);
}

#[test]
fn bug2_dead_tail_after_return_in_unit_function_is_te002() {
    let source = r#"fn f() { return; "not unit" }"#;
    let diagnostics = check_standalone(source);
    assert_has_code(&diagnostics, "TE002", source);
}

#[test]
fn bug2_dead_tail_in_typed_block_expression_is_te002() {
    let source = r#"fn f() -> i32 { let x: i32 = { return 1; "bad" }; x }"#;
    let diagnostics = check_standalone(source);
    assert_has_code(&diagnostics, "TE002", source);
}

#[test]
fn bug2_dead_tail_in_if_else_branch_is_te002() {
    let source = r#"fn f(c: bool) -> i32 { if c { return 1; "bad" } else { 2 } }"#;
    let diagnostics = check_standalone(source);
    assert_has_code(&diagnostics, "TE002", source);
}

#[test]
fn bug2_dead_nonunit_tail_in_branchless_if_is_te002() {
    let source = r#"fn f(c: bool) { if c { return; "bad" } }"#;
    let diagnostics = check_standalone(source);
    assert_has_code(&diagnostics, "TE002", source);
}

#[test]
fn bug2_valid_dead_tails_and_diverging_blocks_succeed() {
    for source in [
        "fn f() -> i32 { return 42; 1 }",
        "fn f() -> i32 { return 42; }",
        "fn f() -> i32 { return 42; { return 1; } }",
        "fn f(c: bool) -> i32 { let x := if c { return 1; } else { return 2; 3 }; x }",
    ] {
        let diagnostics = check_standalone(source);
        assert!(diagnostics.is_empty(), "{source}: {diagnostics:?}");
    }
}

#[test]
fn bug2_diverging_block_in_reference_parameter_checks_reference_tail() {
    let valid_borrow = "\
fn read(s: borrow string) -> u32 { s.len() }
fn main() -> u32 {
    let unused := \"hi\";
    read({ return 1; unused.borrow() })
}";
    let diagnostics = check_standalone(valid_borrow);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");

    let mismatched_ref = "\
fn mutate(s: share string) {}
fn main() {
    let unused := \"hi\";
    mutate({ return; unused.borrow() });
}";
    let diagnostics = check_standalone(mismatched_ref);
    assert_has_code(&diagnostics, "TE002", "borrow tail for share parameter");
}

// -----------------------------------------------------------------------------
// Bug 3: Array repetition `[value; N]` of owned `fn(...)` / `var fn(...)`
//        closures (`TE017`, never `TE018`)
// -----------------------------------------------------------------------------

fn assert_array_repeat_te017_not_te018_standalone(source: &str, label: &str) {
    let check_diags = check_standalone(source);
    assert_has_code(&check_diags, "TE017", &format!("analysis: {label}"));
    assert_no_code(&check_diags, "TE018", &format!("analysis: {label}"));

    let lower_errors = lower_standalone(source)
        .expect_err(&format!("lowering should fail for {label}:\n{source}"));
    assert_has_code(&lower_errors, "TE017", &format!("lowering: {label}"));
    assert_no_code(&lower_errors, "TE018", &format!("lowering: {label}"));
}

#[test]
fn bug3_capturing_fn_closure_repeat_is_te017_not_te018() {
    let source = "\
fn main() {
    let x := 10;
    let fs := [fn() -> i32 { x + 1 }; 3];
}";
    assert_array_repeat_te017_not_te018_standalone(source, "capturing fn() -> i32 repeat");
}

#[test]
fn bug3_capturing_var_fn_closure_repeat_is_te017_not_te018() {
    let source = "\
fn main() {
    var x := 0;
    let fs := [fn() -> i32 { x = x + 1; x }; 3];
}";
    assert_array_repeat_te017_not_te018_standalone(source, "capturing var fn() -> i32 repeat");
}

#[test]
fn bug3_bound_closure_variable_repeat_is_te017_not_te018() {
    let source = "\
fn main() {
    let x := 10;
    let f := fn() -> i32 { x + 1 };
    let fs := [f; 3];
}";
    assert_array_repeat_te017_not_te018_standalone(source, "bound closure variable repeat");
}

#[test]
fn bug3_non_capturing_named_function_repeat_is_te017_not_te018() {
    let source = "\
fn inc(n: i32) -> i32 { n + 1 }
fn main() {
    let fs := [inc; 3];
}";
    assert_array_repeat_te017_not_te018_standalone(source, "named function repeat");
}

#[test]
fn bug3_generic_repeat_instantiated_with_closure_is_te017_not_te018() {
    let source = "\
fn mk<T, const N: u32>(v: T) -> array<T, N> { [v; N] }
fn main() {
    let x := 1;
    let f := fn() -> i32 { x + 1 };
    let fs: array<fn() -> i32, 3> = mk(f);
}";
    let fixture = ProjectFixture::new(source);
    let check_diags = fixture.check();
    assert_has_code(
        &check_diags,
        "TE017",
        "analysis: generic repeat with fn() -> i32",
    );
    assert_no_code(
        &check_diags,
        "TE018",
        "analysis: generic repeat with fn() -> i32",
    );

    let lower_errors = fixture
        .lower()
        .expect_err("lowering should fail for generic repeat with fn() -> i32");
    assert_has_code(
        &lower_errors,
        "TE017",
        "lowering: generic repeat with fn() -> i32",
    );
    assert_no_code(
        &lower_errors,
        "TE018",
        "lowering: generic repeat with fn() -> i32",
    );
}

#[test]
fn bug3_compound_types_containing_closure_repeat_are_te017_not_te018() {
    let struct_case = "\
type Wrap { f: fn() -> i32 }
fn main() {
    let x := 1;
    let w := Wrap { f: fn() -> i32 { x + 1 } };
    let ws := [w; 2];
}";
    assert_array_repeat_te017_not_te018_standalone(struct_case, "struct containing closure");

    let tuple_case = "\
fn main() {
    let x := 1;
    let pair := (1, fn() -> i32 { x + 1 });
    let ps := [pair; 2];
}";
    assert_array_repeat_te017_not_te018_standalone(tuple_case, "tuple containing closure");

    let enum_case = "\
type Callback [ Empty, Ready(fn() -> i32) ]
fn main() {
    let x := 1;
    let c := Callback::Ready(fn() -> i32 { x + 1 });
    let cs := [c; 2];
}";
    assert_array_repeat_te017_not_te018_standalone(enum_case, "enum containing closure");
}

#[test]
fn bug3_zero_and_one_length_closure_repeats_are_te017_not_te018() {
    let zero_len = "\
fn main() {
    let x := 1;
    let f := fn() -> i32 { x + 1 };
    let fs := [f; 0];
}";
    assert_array_repeat_te017_not_te018_standalone(zero_len, "[f; 0]");

    let one_len = "\
fn main() {
    let x := 1;
    let f := fn() -> i32 { x + 1 };
    let fs := [f; 1];
}";
    assert_array_repeat_te017_not_te018_standalone(one_len, "[f; 1]");
}

#[test]
fn bug3_diverging_element_with_closure_array_annotation_is_te017_not_te018() {
    let source = "\
fn main() -> i32 {
    let fs: array<fn() -> i32, 3> = [{ return 0; }; 3];
    0
}";
    assert_array_repeat_te017_not_te018_standalone(
        source,
        "diverging element with array<fn() -> i32, 3> annotation",
    );
}

// -----------------------------------------------------------------------------
// Bug 4: Generic functions and generic types with concrete `where` violations
//        (`TE007`)
// -----------------------------------------------------------------------------

#[test]
fn bug4_unused_generic_function_with_concrete_where_violation_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        fn unused<T>(x: T, h: Holder<NoTag>) -> i32 {{ h.val.x }}
        fn main() -> i32 {{ 0 }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "unused generic function");
    let lower_errors = fixture
        .lower()
        .expect_err("lowering must reject unused generic function with where violation");
    assert_has_code(&lower_errors, "TE007", "lowering unused generic function");
}

#[test]
fn bug4_unused_generic_struct_with_concrete_where_violation_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        type Wrap<T> {{ x: T, h: Holder<NoTag> }}
        fn main() -> i32 {{ 0 }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "unused generic struct");
    let lower_errors = fixture
        .lower()
        .expect_err("lowering must reject unused generic struct with where violation");
    assert_has_code(&lower_errors, "TE007", "lowering unused generic struct");
}

#[test]
fn bug4_unused_generic_enum_with_concrete_where_violation_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        type WrapEnum<T> [ A(T), B(Holder<NoTag>) ]
        fn main() -> i32 {{ 0 }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "unused generic enum");
    let lower_errors = fixture
        .lower()
        .expect_err("lowering must reject unused generic enum with where violation");
    assert_has_code(&lower_errors, "TE007", "lowering unused generic enum");
}

#[test]
fn bug4_partially_generic_compound_type_with_concrete_where_violation_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        fn pair<T>(p: (T, Holder<NoTag>)) -> i32 {{ 0 }}
        fn main() -> i32 {{ 0 }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "partially generic compound type");
    let lower_errors = fixture
        .lower()
        .expect_err("lowering must reject partially generic compound type with where violation");
    assert_has_code(
        &lower_errors,
        "TE007",
        "lowering partially generic compound type",
    );
}

#[test]
fn bug4_generic_inherent_extension_method_with_concrete_where_violation_is_te007() {
    let source = format!(
        "{TAG_PREAMBLE}
        type Boxed<T> {{ inner: T }} extend {{
            fn bad(borrow self, h: Holder<NoTag>) -> i32 {{ h.val.x }}
        }}
        fn main() -> i32 {{ 0 }}
        "
    );
    let fixture = ProjectFixture::new(&source);
    let diagnostics = fixture.check();
    assert_has_code(&diagnostics, "TE007", "generic inherent extension method");
    let lower_errors = fixture
        .lower()
        .expect_err("lowering must reject generic inherent extension method with where violation");
    assert_has_code(
        &lower_errors,
        "TE007",
        "lowering generic inherent extension method",
    );
}

#[test]
fn bug4_type_parameter_shadowing_concrete_type_does_not_emit_spurious_te007() {
    let source = "\
interface Tag {}
type T { x: i32 }
type HasTag { x: i32 }
extend HasTag of Tag {}
type Holder<T> where T: Tag { val: T }
fn ok_unused<T>(h: Holder<T>) -> i32 where T: Tag { 0 }
fn ok<T>(h: Holder<T>) -> i32 where T: Tag { 0 }
fn main() -> i32 {
    let h := Holder<HasTag> { val: HasTag { x: 1 } };
    ok<HasTag>(h)
}
";
    let fixture = ProjectFixture::new(source);
    let diagnostics = fixture.check();
    assert_no_code(
        &diagnostics,
        "TE007",
        "type parameter T shadowing concrete type T",
    );
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let program = fixture
        .lower()
        .unwrap_or_else(|errors| panic!("shadowed type parameter should lower: {errors:?}"));
    program.validate().unwrap();
}
