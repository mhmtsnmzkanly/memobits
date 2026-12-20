#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn grouped_constants_have_independent_names_and_shared_visibility() {
    let f = app_fixture("grouped", "sizes");
    f.write(
        "src/sizes.mb",
        "pub const { TOTAL: i32 = N * SCALE, N: i32 = 21, }; const { SCALE: i32 = 2 };",
    );
    assert_eq!(
        f.result("use sizes::{TOTAL, N}; fn main() -> i32 { TOTAL + N - 21 }"),
        "Result: i32(42)"
    );
    f.rejects(
        "use sizes::SCALE; fn main() -> i32 { SCALE }",
        "ME007",
        "SCALE",
    );
}

#[test]
fn invalid_groups_do_not_create_a_new_scope() {
    let f = app_fixture("group-errors", "sizes");
    for (group, code) in [
        ("const {};", "SE002"),
        ("const { A = 1 };", "SE002"),
        ("const { A: i32 = 1, pub B: i32 = 2 };", "SE002"),
        ("const { A: i32 = 1 }", "SE002"),
        ("const { A: i32 = 1, A: i32 = 2 };", "ME005"),
        ("const A: i32 = 2; const { A: i32 = 1 };", "ME005"),
        ("const { A: i32 = B, B: i32 = A };", "LE004"),
    ] {
        f.rejects(&format!("{group} fn main() -> i32 {{ 0 }}"), code, code);
    }
}

#[test]
fn group_formatting_preserves_comments_and_nested_commas() {
    let f = app_fixture("group-format", "sizes");
    f.write(
        "src/app.mb",
        "const{ A:array<i32,2> =[1,2], // pair\n B:i32=42, }; fn main()->i32{ B }",
    );
    let result = f.run(&["fmt"]);
    assert!(result.status.success(), "{result:?}");
    let text = std::fs::read_to_string(f.0.join("src/app.mb")).unwrap();
    assert!(text.contains("// pair"), "{text}");
    assert!(f.run(&["fmt", "--check"]).status.success());
    assert_eq!(f.result(&text), "Result: i32(42)");
}
