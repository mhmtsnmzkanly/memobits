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
    assert!(f.run(&["lock"]).status.success());
    let result = f.run(&["check"]);
    assert!(!result.status.success());
    assert!(
        String::from_utf8_lossy(&result.stderr).contains("not a selected export"),
        "{result:?}"
    );
}
