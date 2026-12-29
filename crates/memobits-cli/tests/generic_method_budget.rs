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
