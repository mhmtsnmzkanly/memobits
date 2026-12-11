//! Read scalar fields from temporary aggregate call results.
mod common;
use common::Fixture;

#[test]
fn scalar_fields_of_temporary_owners_run_in_source_and_wasm() {
    let f = Fixture::new("memobits-f04");
    f.write(
        "project.toml",
        "[package]\nname='f04'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
type Point { x: u32, label: string }
fn make() -> Point { let label := "hello".concat("!"); Point { x: 42, label: label } }
fn tuple() -> (u32, bool) { (20, true) }
fn main() -> u32 { make().x + tuple().0 - 20 }
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--output", "f04.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn temporary_fields_do_not_grant_owner_or_reference_access() {
    let f = Fixture::new("memobits-f04-negative");
    f.write(
        "project.toml",
        "[package]\nname='f04-negative'\nentry='main::main'\n",
    );
    for body in [
        "let text := make().label;",
        "let reference := make().x.borrow();",
        "make().x = 5;",
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"
type Point {{ x: u32, label: string }}
fn make() -> Point {{ Point {{ x: 42, label: "hello" }} }}
fn main() {{ {body} }}
"#
            ),
        );
        let output = f.run(&["check"]);
        assert!(!output.status.success(), "accepted {body}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains("TE0"), "{body}: {stderr}");
    }
}

#[test]
fn heap_temporary_receivers_support_owned_and_borrowed_methods() {
    let f = Fixture::new("memobits-f04-method");
    f.write(
        "project.toml",
        "[package]\nname='f04-method'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
type Item { text: string, n: u32 } extend {
    fn read(borrow self) -> u32 { self.text.len() + self.n }
    fn take(self) -> u32 { self.text.len() + self.n }
    fn update(share self) -> u32 { self.n += 2; self.n }
}
fn make() -> Item { let text := "x".concat("y"); Item { text: text, n: 40 } }
fn main() -> u32 { make().read() + make().take() + make().update() }
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(126)\n");
    let build = f.run(&["build", "--output", "f04-method.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-method.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(126)\n");
}

#[test]
fn temporary_box_receivers_support_borrow_share_and_owned_methods() {
    let f = Fixture::new("memobits-f04-box");
    f.write(
        "project.toml",
        "[package]\nname='f04-box'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
use alloc::Box;
type Item { text: string, n: u32 } extend {
    fn read(borrow self) -> u32 { self.text.len() + self.n }
    fn update(share self) -> u32 { self.n += 2; self.n }
    fn take(self) -> u32 { self.text.len() + self.n }
}
fn make() -> Box<Item> { let text := "x".concat("y"); Box(Item { text: text, n: 40 }) }
fn main() -> u32 { make().read() + make().update() + make().take() }
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(126)\n");
    let build = f.run(&["build", "--output", "f04-box.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-box.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(126)\n");
}

#[test]
fn temporary_boxed_text_and_list_support_read_methods() {
    let f = Fixture::new("memobits-f04-box-builtins");
    f.write(
        "project.toml",
        "[package]\nname='f04-box-builtins'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
use alloc::Box;
use alloc::List;
fn text() -> Box<string> { let s := "hello".concat("!"); Box(s) }
fn list() -> Box<List<u32>> { let xs: List<u32> = [10, 20]; Box(xs) }
fn main() -> u32 {
    let item := match list().get(1) { Some(n) => n, None => 0 };
    let capacity_ok := list().capacity() >= 2;
    text().len() + list().len() + item + if capacity_ok { 0 } else { 100 }
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(28)\n");
    let build = f.run(&["build", "--output", "f04-box-builtins.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-box-builtins.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(28)\n");
}

#[test]
fn temporary_box_read_cannot_escape_or_mutate_its_owner() {
    let f = Fixture::new("memobits-f04-box-builtins-negative");
    f.write(
        "project.toml",
        "[package]\nname='f04-box-negative'\nentry='main::main'\n",
    );
    for body in ["let v := text().view(0, 1);", "list().push(4);"] {
        f.write(
            "src/main.mb",
            format!(
                r#"
use alloc::Box;
use alloc::List;
fn text() -> Box<string> {{ Box("hello") }}
fn list() -> Box<List<u32>> {{ let xs: List<u32> = []; Box(xs) }}
fn main() {{ {body} }}
"#
            ),
        );
        let result = f.run(&["check"]);
        assert!(!result.status.success(), "accepted {body}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains("TE017"), "{body}: {stderr}");
    }
}
