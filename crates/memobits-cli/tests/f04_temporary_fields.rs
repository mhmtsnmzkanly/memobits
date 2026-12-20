//! Temporary owner reads, moves, method receivers and loan boundaries.
mod common;
use common::Fixture;

#[test]
fn scalar_fields_of_temporary_owners_run_in_source_and_wasm() {
    let f = Fixture::new("memobits-f04");
    f.write(
        "project.toml",
        "[package]\nname='f04'\n[host.cli]\nentry='main::main'\n",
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
    let build = f.run(&["build", "--core", "--output", "f04.wasm"]);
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
        "[package]\nname='f04-negative'\n[host.cli]\nentry='main::main'\n",
    );
    for (body, code) in [
        ("let reference := make().x.borrow();", "TE017"),
        ("let reference := make().label.view(0, 1);", "TE017"),
        ("make().x = 5;", "TE006"),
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
        assert!(stderr.contains(code), "{body}: {stderr}");
    }
}

#[test]
fn heap_temporary_receivers_support_owned_and_borrowed_methods() {
    let f = Fixture::new("memobits-f04-method");
    f.write(
        "project.toml",
        "[package]\nname='f04-method'\n[host.cli]\nentry='main::main'\n",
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
    let build = f.run(&["build", "--core", "--output", "f04-method.wasm"]);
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
        "[package]\nname='f04-box'\n[host.cli]\nentry='main::main'\n",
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
    let build = f.run(&["build", "--core", "--output", "f04-box.wasm"]);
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
        "[package]\nname='f04-box-builtins'\n[host.cli]\nentry='main::main'\n",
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
    let build = f.run(&["build", "--core", "--output", "f04-box-builtins.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-box-builtins.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(28)\n");
}

#[test]
fn temporary_box_view_cannot_escape_or_mutate_borrowed_owner() {
    let f = Fixture::new("memobits-f04-box-builtins-negative");
    f.write(
        "project.toml",
        "[package]\nname='f04-box-negative'\n[host.cli]\nentry='main::main'\n",
    );
    for body in [
        "let v := text().view(0, 1);",
        "let values := list(); let borrowed := values.borrow(); borrowed.push(4);",
    ] {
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

#[test]
fn temporary_aggregate_borrow_arguments_run_without_escaping() {
    let f = Fixture::new("memobits-f04-temporary-borrow");
    f.write(
        "project.toml",
        "[package]\nname='f04-borrow'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
type Item { text: string, n: u32 }
fn make() -> Item { let text := "x".concat("y"); Item { text: text, n: 40 } }
fn inspect(item: borrow Item) -> u32 { item.text.len() + item.n }
fn main() -> u32 { inspect(make().borrow()) }
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "f04-borrow.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-borrow.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn temporary_borrow_handles_supported_aggregate_kinds_and_rejects_escape() {
    let f = Fixture::new("memobits-f04-borrow-kinds");
    f.write(
        "project.toml",
        "[package]\nname='f04-borrow-kinds'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::Box;
type Label { text: string }
type State [Empty, Full(u32)]
fn tuple() -> (u32, u32) { (20, 22) }
fn array() -> array<u32, 2> { [20, 22] }
fn state() -> State { State::Full(42) }
fn boxed() -> Box<Label> { let text := "hi".concat(""); Box(Label { text: text }) }
fn tuple_sum(pair: borrow (u32, u32)) -> u32 { pair.0 + pair.1 }
fn array_sum(values: borrow array<u32, 2>) -> u32 { values[0] + values[1] }
fn state_value(value: borrow State) -> u32 { match value { State::Empty => 0, State::Full(n) => n } }
fn boxed_len(value: borrow Box<Label>) -> u32 { value.text.len() }
fn main() -> u32 { tuple_sum(tuple().borrow()) + array_sum(array().borrow()) + state_value(state().borrow()) + boxed_len(boxed().borrow()) }
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(128)\n");
    let build = f.run(&["build", "--core", "--output", "f04-borrow-kinds.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-borrow-kinds.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(128)\n");

    for body in [
        "let r := make().borrow();",
        "let r := make().share();",
        "let indirect := take; indirect(make().share());",
        "inspect({ make().borrow() });",
        "let indirect := inspect; indirect(make().borrow());",
        "inspect(other().borrow());",
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"
type Item {{ text: string }}
type Other {{ text: string }}
fn make() -> Item {{ Item {{ text: "hello" }} }}
fn other() -> Other {{ Other {{ text: "hello" }} }}
fn take(item: share Item) {{}}
fn inspect(item: borrow Item) {{}}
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

#[test]
fn temporary_aggregate_projections_can_be_read_without_moving_fields() {
    let f = Fixture::new("memobits-f04-projections");
    f.write(
        "project.toml",
        "[package]\nname='f04-projections'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::Box;
use alloc::List;
type Inner { n: u32 } extend { fn value(borrow self) -> u32 { self.n } }
type Item { text: string, inner: Inner, values: List<u32> }
type Numbers { nums: array<u32, 2> }
fn numbers() -> Numbers { Numbers { nums: [10, 15] } }
fn make() -> Item {
    let text := "xy".concat("");
    let values: List<u32> = [3, 4];
    Item { text: text, inner: Inner { n: 8 }, values: values }
}
fn boxed() -> Box<Item> { Box(make()) }
fn main() -> u32 {
    let joined := make().text.concat("!");
    make().text.len() + make().inner.n + make().values.len() + numbers().nums[0] + boxed().inner.n + make().inner.value() + joined.len() + 1
}
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "f04-projections.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-projections.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn temporary_projected_owners_lend_for_match_and_iteration() {
    let f = Fixture::new("memobits-f04-projection-loans");
    f.write(
        "project.toml",
        "[package]\nname='f04-projection-loans'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
use alloc::List;
type State [Empty, Full(string)]
type Item { state: State, values: List<u32> }
fn make() -> Item {
    let text := "hello".concat("!");
    let values: List<u32> = [10, 20];
    Item { state: State::Full(text), values: values }
}
fn main() -> u32 {
    let n := match make().state { State::Empty => 0u32, State::Full(text) => text.len() };
    var total: u32 = 0;
    loop value in make().values { total += value; }
    n + total + 6
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "f04-projection-loans.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-projection-loans.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn indexing_owned_temporary_call_results_runs_in_source_and_wasm() {
    let f = Fixture::new("memobits-f04-index");
    f.write(
        "project.toml",
        "[package]\nname='f04-index'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
use alloc::Box;
use alloc::List;
fn values() -> List<u32> { [10, 20] }
fn numbers() -> array<u32, 2> { [1, 2] }
fn boxed() -> Box<List<u32>> { Box(values()) }
fn main() -> u32 { values()[1] + numbers()[1] + boxed()[1] }
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "f04-index.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-index.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn temporary_collection_index_preserves_order_and_move_rules() {
    let f = Fixture::new("memobits-f04-index-rules");
    f.write(
        "project.toml",
        "[package]\nname='f04-index-rules'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::List;
fn values(calls: share u32) -> List<u32> { calls += 1; [10, 20] }
fn index(calls: share u32) -> u32 { calls += 1; 1 }
fn main() -> u32 { var calls: u32 = 0; let value := values(calls.share())[index(calls.share())]; value + calls }
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(22)\n");
    let build = f.run(&["build", "--core", "--output", "f04-index-rules.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-index-rules.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(22)\n");

    for (body, code) in [
        ("let r := texts()[0].borrow();", "TE017"),
        ("texts()[0] = \"x\";", "TE006"),
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"
use alloc::List;
fn texts() -> List<string> {{ ["hello"] }}
fn main() {{ {body} }}
"#
            ),
        );
        let result = f.run(&["check"]);
        assert!(!result.status.success(), "accepted {body}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains(code), "{body}: {stderr}");
    }
}

#[test]
fn temporary_lists_support_owned_mutation_results() {
    let f = Fixture::new("memobits-f04-list-mutation");
    f.write(
        "project.toml",
        "[package]\nname='f04-list-mutation'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::Box;
use alloc::List;
fn values() -> List<u32> { [20, 22] }
fn words() -> Box<List<string>> { let word := "x".concat("y"); let words: List<string> = [word]; Box(words) }
type Holder { values: List<u32> }
fn holder() -> Holder { Holder { values: [42] } }
fn main() -> u32 {
    let first := values().remove(0);
    let last := match values().pop() { Some(n) => n, None => 0u32 };
    let word := match words().pop() { Some(s) => s, None => "" };
    values().push(3);
    let field := holder().values.remove(0);
    first + last + word.len() + field - 42
}
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(44)\n");
    let build = f.run(&["build", "--core", "--output", "f04-list-mutation.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "f04-list-mutation.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(44)\n");
}

#[test]
fn literal_temporary_projections_run_in_source_and_wasm() {
    let f = Fixture::new("memobits-f04-literal");
    f.write(
        "project.toml",
        "[package]\nname='f04-literal'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
use alloc::List;
type Item { text: string, values: List<u32>, n: u32 }
fn text() -> string { let s := "a".concat("b"); s }
fn main() -> u32 {
    (Item { text: text(), values: [1, 2], n: 30 }).n
        + (Item { text: text(), values: [1, 2], n: 0 }).text.len()
        + (Item { text: text(), values: [1, 2], n: 0 }).values.len()
        + (8u32, true).0
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "literal.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "literal.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn index_temporary_array_literals_and_repetitions() {
    let f = Fixture::new("memobits-f04-literal-index");
    f.write(
        "project.toml",
        "[package]\nname='f04-literal-index'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
fn text() -> string { let value := "a".concat("b"); value }
fn main() -> u32 { [text(), text()][0].len() + [20u32, 22u32][0] + [20u32; 2][1] }
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "literal-index.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "literal-index.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
    f.write(
        "src/main.mb",
        r#"fn main() { let value := ["a", "b"][0]; }"#,
    );
    let error = f.run(&["check"]);
    assert!(!error.status.success());
    assert!(String::from_utf8_lossy(&error.stderr).contains("TE022"));
}

#[test]
fn project_conditional_and_block_temporary_owners() {
    let f = Fixture::new("memobits-f04-conditional");
    f.write(
        "project.toml",
        "[package]\nname='f04-conditional'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
type Item { text: string, value: u32 }
fn make(n: u32) -> Item { let text := "heap".concat("!"); Item { text: text, value: n } }
fn main() -> u32 {
    (if true { make(20) } else { make(1) }).value
        + (match false { true => make(1), false => make(20) }).value
        + ({ make(2) }).value
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "conditional.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "conditional.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn move_fields_from_temporary_structs_and_tuples() {
    let f = Fixture::new("memobits-f04-temporary-move");
    f.write(
        "project.toml",
        "[package]\nname='f04-temporary-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
use alloc::List;
type Item { left: string, n: u32, right: string, values: List<u32> }
fn text(s: borrow string) -> string { let value := s.concat("!"); value }
fn item() -> Item { Item { left: text("a"), n: 2, right: text("bc"), values: [3, 4] } }
fn pair() -> (string, string) { (text("a"), text("b")) }
fn named() -> (first: string, second: string) { (first: text("a"), second: text("b")) }
fn field_return() -> string { item().right }
fn field_return_early() -> string { return item().left; }
fn main() -> u32 {
    let left := item().left;
    let right := (if true { item() } else { item() }).right;
    let values := item().values;
    let tuple := pair().1;
    let named_value := named().second;
    let returned := field_return();
    let returned_early := field_return_early();
    let literal := (Item { left: text("a"), n: 0, right: text("b"), values: [1, 2] }).right;
    left.len() + right.len() + values.len() + tuple.len() + named_value.len() + returned.len() + returned_early.len() + literal.len() + 24
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "move-field.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "move-field.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
    f.write("src/main.mb", r#"use alloc::Box; type Item { text: string } fn box_it() -> Box<Item> { Box(Item { text: "a" }) } fn main() { let holder := box_it(); let value := holder.text; }"#);
    let rejected = f.run(&["check"]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("TE022"));
}

#[test]
fn move_nested_fields_from_temporary_aggregate_chains() {
    let f = Fixture::new("memobits-f04-nested-move");
    f.write(
        "project.toml",
        "[package]\nname='f04-nested-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::List;
type Inner { text: string, others: List<string> }
type Outer { tag: string, inner: Inner }
fn heap(s: borrow string) -> string { let value := s.concat("!"); value }
fn make() -> Outer { Outer { tag: heap("tag"), inner: Inner { text: heap("ok"), others: [heap("a")] } } }
fn get() -> string { make().inner.text }
fn main() -> u32 { let text := get(); let list := make().inner.others; text.len() + list.len() + 38 }
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "nested-move.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "nested-move.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
    f.write("src/main.mb", r#"type Inner { text: string } type Outer { inner: Inner } fn main() { let value := Outer { inner: Inner { text: "x" } }; let text := value.inner.text; }"#);
    let rejected = f.run(&["check"]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("TE022"));
}

#[test]
fn move_field_out_of_temporary_box() {
    let f = Fixture::new("memobits-f04-box-move");
    f.write(
        "project.toml",
        "[package]\nname='f04-box-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::Box;
type Item { left: string, right: string }
fn make() -> Box<Item> { let a := "hello".concat("!"); let b := "ok".concat("!"); Box(Item { left: a, right: b }) }
fn main() -> u32 { let right := make().right; let left := (if true { make() } else { make() }).left; right.len() + left.len() + 33 }
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "box-move.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "box-move.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
}

#[test]
fn move_owned_elements_from_temporary_lists() {
    let f = Fixture::new("memobits-f04-list-move");
    f.write(
        "project.toml",
        "[package]\nname='f04-list-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
use alloc::List;
fn heap(s: borrow string) -> string { let text := s.concat("!"); text }
fn values() -> List<string> { [heap("a"), heap("bb"), heap("ccc")] }
fn returned() -> string { values()[1i64] }
fn main() -> u32 {
    let a := values()[0];
    let b := (if true { values() } else { values() })[2u32];
    let c := returned();
    a.len() + b.len() + c.len() + 33
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "list-move.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "list-move.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
    for index in ["-1i64", "4294967296u64"] {
        f.write("src/main.mb", format!(r#"use alloc::List; fn values() -> List<string> {{ ["x"] }} fn main() {{ let value := values()[{index}]; }}"#));
        let run = f.run(&["run"]);
        assert!(!run.status.success());
        assert!(String::from_utf8_lossy(&run.stderr).contains("RE007"));
    }
}

#[test]
fn borrow_fields_and_elements_of_temporary_owners_for_direct_calls() {
    let f = Fixture::new("memobits-f04-temporary-projection-borrow");
    f.write(
        "project.toml",
        "[package]\nname='f04-temp-projection-borrow'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::List;
type Item { text: string, values: List<string> }
fn heap(s: borrow string) -> string { let v := s.concat("!"); v }
fn make() -> Item { Item { text: heap("abc"), values: [heap("xy")] } }
fn width(s: borrow string) -> u32 { s.len() }
fn count(values: borrow List<string>) -> u32 { values.len() }
fn main() -> u32 { width(make().text.borrow()) + width(make().values[0].borrow()) + count(make().values.borrow()) + 34 }
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "borrow-projection.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "borrow-projection.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
    let statement = "let reference := make().text.borrow();";
    f.write("src/main.mb", format!(r#"use alloc::List; type Item {{ text: string, values: List<string> }} fn make() -> Item {{ Item {{ text: "x", values: ["y"] }} }} fn count(v: borrow List<string>) {{}} fn main() {{ {statement} }}"#));
    assert!(!f.run(&["check"]).status.success(), "{statement}");
}

#[test]
fn share_temporary_owners_and_projections_with_direct_calls() {
    let f = Fixture::new("memobits-f04-temporary-share");
    f.write(
        "project.toml",
        "[package]\nname='f04-temp-share'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", r#"
use alloc::List;
type Item { text: string, values: List<u32> }
fn make() -> Item { let text := "hello".concat("!"); Item { text: text, values: [1, 2] } }
fn values() -> List<u32> { [1, 2] }
fn edit(item: share Item) -> u32 { item.text = "new".concat("!"); 4 }
fn push(values: share List<u32>) -> u32 { values.push(3); values.len() }
fn count(item: borrow Item) -> u32 { item.text.len() }
fn main() -> u32 { edit(make().share()) + push(values().share()) + push(make().values.share()) + count(make().share()) + edit((Item { text: "literal", values: [1] }).share()) + push((if true { values() } else { values() }).share()) + 19 }
"#);
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "share-temporary.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "share-temporary.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
    for statement in [
        "let reference := make().share();",
        "let callback := edit; callback(make().share());",
    ] {
        f.write("src/main.mb", format!(r#"type Item {{ text: string }} fn make() -> Item {{ Item {{ text: "x" }} }} fn edit(item: share Item) -> u32 {{ 1 }} fn main() {{ {statement} }}"#));
        assert!(!f.run(&["check"]).status.success(), "{statement}");
    }
    f.write("src/main.mb", r#"fn make() -> string { let s := "abc".concat(""); s } fn view(s: share string) -> (borrow string)? from s { s.view(0, 1) } fn main() { let result := view(make().share()); match result { None => {}, Some(text) => { text.len(); } } }"#);
    let error = f.run(&["check"]);
    assert!(!error.status.success());
    assert!(String::from_utf8_lossy(&error.stderr).contains("BE005"));
}

#[test]
fn string_fields_share_through_owned_and_forwarded_paths_without_aliasing() {
    let f = Fixture::new("memobits-f04-string-field-share");
    f.write(
        "project.toml",
        "[package]\nname='f04-string-field-share'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
type Inner { text: string }
type Item { inner: Inner }
fn edit(text: share string) { text = "new".concat("!"); }
fn forward(item: share Item) { edit(item.inner.text.share()); }
fn make() -> Item { Item { inner: Inner { text: "old" } } }
fn main() -> u32 {
    var item := make();
    forward(item.share());
    edit(make().inner.text.share());
    item.inner.text.len() + 38
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "share-string-field.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "share-string-field.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(42)\n");
    f.write("src/main.mb", r#"type Item { text: string } fn two(a: share string, b: share string) {} fn main() { var item := Item { text: "x" }; two(item.text.share(), item.text.share()); }"#);
    let rejected = f.run(&["check"]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("BE005"));
}

const CHAIN_DECLS: &str = r#"
fn text(s: borrow string) -> string { let t := s.concat("!"); t }
type Item { name: string, n: u32 }
type Outer { inner: Box<Item>, tag: string }
type Bag { items: List<Item>, label: string }
type Mid { item: Item, extra: string }
type Deep { mid: Box<Mid>, other: string }
fn list_items() -> List<Item> { [Item { name: text("a"), n: 1 }, Item { name: text("bb"), n: 2 }] }
fn outer() -> Outer { Outer { inner: Box(Item { name: text("inner"), n: 4 }), tag: text("t") } }
fn boxed_outer() -> Box<Outer> { Box(outer()) }
fn bag() -> Bag { Bag { items: list_items(), label: text("l") } }
fn boxes() -> List<Box<Item>> { [Box(Item { name: text("box0"), n: 1 }), Box(Item { name: text("box1x"), n: 2 })] }
fn deep() -> Box<Deep> { Box(Deep { mid: Box(Mid { item: Item { name: text("deepest"), n: 5 }, extra: text("e") }), other: text("o") }) }
"#;

#[test]
fn move_fields_through_temporary_list_indices_and_box_chains() {
    let f = Fixture::new("memobits-f04-chains");
    f.write(
        "project.toml",
        "[package]\nname='f04-chains'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        format!(
            r#"{CHAIN_DECLS}
fn early() -> u32 {{ let s := list_items()[{{ return 7; 0 }}].name; s.len() }}
fn main() -> u32 {{
    let i: u64 = 1;
    let a := list_items()[1].name;
    let b := bag().items[0].name;
    let c := boxes()[i].name;
    let d := outer().inner.name;
    let e := (if i == 1 {{ boxed_outer() }} else {{ boxed_outer() }}).inner.name;
    let g := deep().mid.item.name;
    a.len() + b.len() + c.len() + d.len() + e.len() + g.len() + early()
}}
"#
        ),
    );
    // 3 + 2 + 6 + 6 + 6 + 8 + 7
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(38)\n");
    let build = f.run(&["build", "--core", "--output", "chains.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "chains.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, b"Result: i32(38)\n");

    f.write(
        "src/main.mb",
        format!("{CHAIN_DECLS}fn main() -> u32 {{ let s := list_items()[5].name; s.len() }}"),
    );
    let trap = f.run(&["run"]);
    assert!(!trap.status.success());
    assert!(String::from_utf8_lossy(&trap.stderr).contains("RE007"));

    for (body, code) in [
        ("let o := outer(); let s := o.inner.name;", "TE022"),
        ("let b := boxed_outer(); let s := b.inner.name;", "TE022"),
        ("let xs := list_items(); let s := xs[0].name;", "TE022"),
        ("let b := bag(); let s := b.items[0].name;", "TE022"),
        (
            "let a: array<Item, 1> = [Item { name: text(\"x\"), n: 1 }]; let s := a[0].name;",
            "TE022",
        ),
        ("let r := outer().inner.name.borrow();", "TE017"),
        ("let r := bag().items[0].name.borrow();", "TE017"),
        ("outer().inner.name = text(\"x\");", "TE006"),
        (
            "let o := boxed_outer(); let s := (if true { o } else { boxed_outer() }).inner.name; let t := o.tag.len();",
            "BE001",
        ),
    ] {
        f.write("src/main.mb", format!("{CHAIN_DECLS}fn main() {{ {body} }}"));
        let output = f.run(&["check"]);
        assert!(!output.status.success(), "accepted {body}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(code), "{body}: {stderr}");
    }
}

#[test]
fn consuming_a_temporary_box_receiver_requires_one_box_level() {
    let f = Fixture::new("memobits-f04-nested-box");
    f.write(
        "project.toml",
        "[package]\nname='nested-box'\n[host.cli]\nentry='main::main'\n",
    );
    let declarations = "type Point { x: i32 } extend { fn eat(self) -> i32 { self.x } }
fn make() -> Box<Box<Point>> { Box(Box(Point { x: 42 })) }";
    f.write(
        "src/main.mb",
        format!("{declarations} fn main() -> i32 {{ make().eat() }}"),
    );
    let rejected = f.run(&["check"]);
    let stderr = String::from_utf8_lossy(&rejected.stderr);
    assert!(
        stderr.contains("TE017") && stderr.contains("consumes one Box level"),
        "{stderr}"
    );
    f.write(
        "src/main.mb",
        format!("{declarations} fn main() -> i32 {{ unbox(make()).eat() }}"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "nested-box.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "nested-box.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}
