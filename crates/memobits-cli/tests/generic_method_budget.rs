mod common;

use common::Fixture;

#[test]
fn unused_siblings_do_not_exhaust_the_receiver_method_budget() {
    let f = Fixture::new("memobits-method-budget");
    f.write(
        "project.toml",
        "[package]\nname='method-budget'\n[host.cli]\nentry='main::main'\n",
    );
    let mut source = String::from("type Wrap<T> { value: T } extend {\n");
    for index in 0..255 {
        source.push_str(&format!("fn unused{index}(borrow self) -> i32 {{ 0 }}\n"));
    }
    source.push_str(
        "fn inner(borrow self) -> i32 { 42 }
         fn outer(borrow self) -> i32 { self.inner() }
         }
         fn main() { let w := Wrap<i32> { value: 1 }; assert(w.outer() == 42); }",
    );
    f.write("src/main.mb", &source);
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn only_selected_generic_method_bodies_are_checked() {
    let f = Fixture::new("memobits-method-selection");
    f.write(
        "project.toml",
        "[package]\nname='method-selection'\n[host.cli]\nentry='main::main'\n",
    );
    let source = "type Wrap<T> { value: T } extend {\n\
        fn broken(borrow self) -> i32 { true }\n\
        fn valid(borrow self) -> i32 { 42 }\n\
        fn indirect(borrow self) -> i32 { self.broken() }\n}\n\
        fn main() -> i32 { let w := Wrap<i32> { value: 0 }; w.valid() }\n\
        test fn check_wrapper() { assert(main() == 42); }\n";
    f.write("src/main.mb", source);
    for args in [&["check"][..], &["run"], &["test"], &["build"]] {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
    }
    for call in ["w.broken()", "w.indirect()"] {
        f.write("src/main.mb", source.replace("w.valid()", call));
        for args in [&["check"][..], &["run"], &["test"], &["build"]] {
            let output = f.run(args);
            assert!(!output.status.success(), "{call}: {args:?}");
            let stderr = String::from_utf8_lossy(&output.stderr);
            assert!(
                stderr.contains("error[TE002]: expected i32, found bool"),
                "{stderr}"
            );
            assert!(stderr.contains("true"), "{stderr}");
        }
    }
    for declaration in [
        "fn broken(borrow self) -> Missing { 0 }",
        "fn broken(borrow self) -> i32 where T: Missing { 0 }",
    ] {
        f.write(
            "src/main.mb",
            source.replace("fn broken(borrow self) -> i32 { true }", declaration),
        );
        let output = f.run(&["check"]);
        assert!(!output.status.success(), "{declaration}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("error[NE003]: unknown type 'Missing'"),
            "{stderr}"
        );
    }
}
