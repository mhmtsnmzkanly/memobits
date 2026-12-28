//! Pin distinctions between type inspection, validated IR and backend eligibility.
mod common;
use common::Fixture;

fn app(name: &str) -> Fixture {
    let f = Fixture::new(name);
    f.write(
        "project.toml",
        "[package]\nname='limits'\n[host.cli]\nentry='main::main'\n",
    );
    f
}

fn passes(f: &Fixture, command: &str) {
    let output = f.run(&[command]);
    assert!(output.status.success(), "{command}: {output:?}");
}

fn refuses(f: &Fixture, command: &str, code: &str) -> String {
    let output = f.run(&[command]);
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(
        !output.status.success() && text.contains(code),
        "{command}: {text}"
    );
    assert!(!f.0.join("target").exists());
    text
}

#[test]
fn f04_and_f40_temporary_loan_and_later_arm_context() {
    let f = app("loan-inference");
    let source = r#"type Item { n: u32 }
fn make() -> Item { Item { n: 42 } }
fn inspect(item: borrow Item) -> u32 { item.n }
fn main() -> u32 {
    let n := match false { true => 0, false => inspect(make().borrow()) };
    n
}"#;
    f.write("src/main.mb", source);
    assert_eq!(f.run(&["run"]).stdout, b"Result: u32(42)\n");
    f.write(
        "src/main.mb",
        source.replace("    let n", "    let saved := make().borrow();\n    let n"),
    );
    assert!(refuses(&f, "check", "TE017").contains("main.mb:5:"));
    f.write(
        "src/main.mb",
        source.replace("true => 0", "true => 4294967296"),
    );
    assert!(refuses(&f, "check", "TE008").contains("main.mb:5:"));
}

#[test]
fn f38_independent_ownership_diagnostic_survives_a_bad_body() {
    let f = app("recovery-order");
    let source = r#"fn wrong() -> i32 { true }
fn take(value: string) {}
fn main() {
    wrong();
    let x := "a".concat("b");
    take(x);
    take(x);
}"#;
    f.write("src/main.mb", source);
    assert!(!refuses(&f, "analyze-project", "TE").contains("BE001"));
    for command in ["ownership-project", "check", "build"] {
        let text = refuses(&f, command, "BE001");
        assert!(
            text.find("TE").unwrap() < text.find("BE001").unwrap(),
            "{text}"
        );
        assert!(
            text.contains("main.mb:1:") && text.contains("main.mb:7:"),
            "{text}"
        );
    }
    f.write("src/main.mb", source.replace("true", "42"));
    passes(&f, "analyze-project");
    refuses(&f, "ownership-project", "BE001");
    f.write(
        "src/main.mb",
        source.replace("true", "42").replace("    take(x);\n", ""),
    );
    passes(&f, "check");
}

#[test]
fn f39_tuple_projection_and_backend_transport_are_separate_gates() {
    let f = app("tuple-gates");
    let source = r#"fn main() -> u32 {
    let text := "xy".concat("!");
    let (value, count) := (text, 39u32);
    value.len() + count
}"#;
    f.write("src/main.mb", source);
    assert_eq!(f.run(&["run"]).stdout, b"Result: u32(42)\n");
    f.write(
        "src/main.mb",
        source.replace("(text, 39u32)", "((text, 39u32), 2u32).0"),
    );
    refuses(&f, "ownership-project", "TE017");
    f.write(
        "src/main.mb",
        r#"type Record { pair: (string, string), count: u32 }
fn consume(record: Record) {}
fn main() {
    let left := "a".concat("");
    let right := "b".concat("");
    let pair := (left, right);
    consume(Record { pair: pair, count: 0 });
}"#,
    );
    passes(&f, "analyze-project");
    passes(&f, "ownership-project");
    let output = f.run(&["build", "--core", "--output", "denied.wasm"]);
    assert!(
        !output.status.success() && String::from_utf8_lossy(&output.stderr).contains("LE900"),
        "{output:?}"
    );
    assert!(!f.0.join("denied.wasm").exists());
}

#[test]
fn be005_dynamic_positions_require_checked_pair_access() {
    let f = app("checked-pair");
    f.write(
        "src/main.mb",
        r#"fn pair(a: share array<i32, 3>, b: share array<i32, 3>) {}
fn main() {
    var rows := [[1, 2, 3], [4, 5, 6]];
    var i := 0;
    var j := 1;
    pair(rows[i].share(), rows[j].share());
}"#,
    );
    passes(&f, "analyze-project");
    refuses(&f, "ownership-project", "BE005");
    f.write(
        "src/algorithms.mb",
        include_str!("../../memobits-core/portable/src/algorithms.mb"),
    );
    f.write(
        "src/main.mb",
        r#"use algorithms;
type Account { n: i32 }
fn transfer(a: share Account, b: share Account) { a.n -= 1; b.n += 1; }
fn main() -> i32 {
    var xs: List<Account> = [Account { n: 1 }, Account { n: 41 }];
    if algorithms::update_pair(xs.share(), 1, 1, transfer) { return -1; }
    if algorithms::update_pair(xs.share(), 2, 0, transfer) { return -2; }
    if xs[0].n != 1 || xs[1].n != 41 { return -3; }
    if !algorithms::update_pair(xs.share(), 0, 1, transfer) { return -4; }
    xs[1].n
}"#,
    );
    let result = f.run(&["run"]);
    assert_eq!(result.stdout, b"Result: i32(42)\n", "{result:?}");
}
