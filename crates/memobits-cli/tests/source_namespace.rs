mod common;
use common::Fixture;

fn packages(api: &str, source: &str) -> Fixture {
    let f = Fixture::new("source-namespace");
    f.write("dep/project.toml", "[package]\nname='library'\nversion='0.1.0'\n[host.cli]\nentry='api::main'\n[exports]\nanswer='api::id'\n");
    f.write("dep/src/api.mb", format!("{api}\nfn main() -> i32 {{ 0 }}"));
    f.write("project.toml", "[package]\nname='consumer'\n[host.cli]\nentry='main::main'\n[dependencies.foo]\ntype='source'\npath='dep'\nimport=[]\n");
    f.write(
        "src/main.mb",
        format!("{source}\ntest fn smoke() {{ assert(main() == 42); }}"),
    );
    f
}

fn verify(f: &Fixture) {
    for args in [
        vec!["lock"],
        vec!["check"],
        vec!["test"],
        vec!["run"],
        vec!["build", "--core", "--output", "consumer.wasm"],
        vec!["run", "consumer.wasm"],
    ] {
        let result = f.run(&args);
        assert!(result.status.success(), "{args:?} {result:?}");
        if args[0] == "test" {
            assert!(
                String::from_utf8_lossy(&result.stdout).contains("1 passed"),
                "{result:?}"
            );
        } else if args[0] == "run" {
            assert_eq!(result.stdout, b"Result: i32(42)\n");
        }
    }
}

fn verify_denied(f: &Fixture, expected: &str) {
    let lock = f.run(&["lock"]);
    assert!(lock.status.success(), "{lock:?}");
    let result = f.run(&["check"]);
    assert!(!result.status.success(), "{result:?}");
    assert!(
        String::from_utf8_lossy(&result.stderr).contains(expected),
        "{result:?}"
    );
}

#[test]
fn qualified_alias_and_selective_import_resolve_the_same_export() {
    verify(&packages(
        "pub fn id(n: i32) -> i32 { n }",
        "use foo; use foo::answer; fn main() -> i32 { answer(20) + foo::answer(22) }",
    ));
}

#[test]
fn package_alias_can_match_an_internal_module() {
    let f = packages(
        "use foo::Bar; pub fn id(n: i32) -> i32 { let b := Bar { x: n }; b.x }",
        "use foo::answer; fn main() -> i32 { answer(42) }",
    );
    f.write("dep/src/foo.mb", "pub type Bar { pub x: i32 }");
    verify(&f);
}

#[test]
fn tests_belong_to_the_declaring_package() {
    let f = packages(
        "pub fn id(n: i32) -> i32 { n } test fn internal() { assert(id(1) == 1); }",
        "use foo::answer; fn main() -> i32 { answer(42) }",
    );
    verify(&f);
    let lib = f.run(&["test", "--project", "dep/project.toml"]);
    assert!(lib.status.success(), "{lib:?}");
    assert!(
        String::from_utf8_lossy(&lib.stdout).contains("api::internal"),
        "{lib:?}"
    );
}

#[test]
fn qualified_calls_cannot_bypass_export_selection() {
    let f = packages(
        "pub fn id(n: i32) -> i32 { n }",
        "use foo; fn main() -> i32 { foo::api::id(42) }",
    );
    verify_denied(&f, "not a selected export");
}

#[test]
fn qualified_constants_use_the_declaring_package_module() {
    let f = packages(
        "use data; pub fn id() -> i32 { data::VALUES[0] + data::OFFSET }",
        "use foo; use data; fn main() -> i32 { foo::answer() + data::OFFSET }",
    );
    f.write("src/data.mb", "pub const OFFSET: i32 = 1;");
    f.write(
        "dep/src/data.mb",
        "pub const VALUES: array<i32, 1> = [39]; pub const OFFSET: i32 = 2;",
    );
    verify(&f);
    f.write(
        "dep/src/data.mb",
        "pub const VALUES: array<i32, 1> = [39]; const OFFSET: i32 = 2;",
    );
    verify_denied(&f, "private");
}

#[test]
fn qualified_record_literals_follow_the_selected_export_alias() {
    let f = packages(
        "pub type Point { pub value: i32 } pub type Hidden { pub value: i32 }",
        "use foo; fn main() -> i32 { let point: foo::Position = foo::Position { value: 42 }; point.value }",
    );
    f.write(
        "dep/project.toml",
        "[package]\nname='library'\n[exports]\nPosition='api::Point'\nHidden='api::Hidden'\n",
    );
    f.write("project.toml", "[package]\nname='consumer'\n[host.cli]\nentry='main::main'\n[dependencies.foo]\ntype='source'\npath='dep'\nimport=['api::Point']\nmemory='internal'\n");
    verify(&f);
    for ty in ["foo::Hidden", "foo::api::Point"] {
        f.write(
            "src/main.mb",
            format!("use foo; fn main() -> i32 {{ let p := {ty} {{ value: 42 }}; p.value }}"),
        );
        verify_denied(&f, "not a selected export");
    }
}

#[test]
fn nested_namespace_import_preserves_export_alias_and_selection() {
    let f = packages(
        "use inner; pub fn id() -> i32 { inner::increment(41) }",
        "use foo; fn main() -> i32 { foo::answer() }",
    );
    f.write("dep/project.toml", "[package]\nname='library'\n[exports]\nanswer='api::id'\n[dependencies.inner]\ntype='source'\npath='../inner'\nimport=['math::inc']\nmemory='internal'\n");
    f.write(
        "inner/project.toml",
        "[package]\nname='inner'\n[exports]\nincrement='math::inc'\nother='math::other'\n",
    );
    f.write(
        "inner/src/math.mb",
        "pub fn inc(n: i32) -> i32 { n + 1 } pub fn other() -> i32 { 42 }",
    );
    verify(&f);
    for call in ["inner::other()", "inner::math::inc(41)"] {
        f.write(
            "dep/src/api.mb",
            format!("use inner; pub fn id() -> i32 {{ {call} }}"),
        );
        verify_denied(&f, "not a selected export");
    }
}
