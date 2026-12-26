//! Receiver resolution and lifetime checks for temporary and projected owners.
mod common;
use common::Fixture;

fn fixture() -> Fixture {
    let f = Fixture::new("temporary-receivers");
    f.write(
        "project.toml",
        "[package]\nname='receivers'\n[host.cli]\nentry='main::main'\nallocator='fixed'\n",
    );
    f
}

fn verify(f: &Fixture, expected: u32) {
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(
        source.stdout,
        format!("Result: i32({expected})\n").as_bytes()
    );
    let core = f.run(&["build", "--core", "--output", "core.wasm"]);
    assert!(core.status.success(), "{core:?}");
    for engine in ["wasmi", "wasmtime"] {
        if engine == "wasmtime" && !cfg!(feature = "wasmtime") {
            continue;
        }
        let run = f.run(&["run", "--engine", engine, "core.wasm"]);
        assert!(run.status.success(), "{engine}: {run:?}");
        assert_eq!(run.stdout, format!("Result: i32({expected})\n").as_bytes());
    }
    #[cfg(feature = "wasmtime")]
    {
        let component = f.run(&["build", "--output", "component.wasm"]);
        assert!(component.status.success(), "{component:?}");
        let run = f.run(&["run", "component.wasm"]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, format!("Result: i32({expected})\n").as_bytes());
    }
}

#[test]
fn core_and_user_methods_resolve_on_temporary_and_loaned_projections() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type Custom { value: u32 } extend {
    fn len(borrow self) -> u32 { self.value }
    fn change(share self) -> u32 { self.value += 1; self.value }
    fn take(self) -> u32 { self.value }
}
type Inner { map: IntMap<i32>, custom: Custom }
type Outer { inner: Inner }
fn make_map() -> IntMap<i32> { IntMap::new() }
fn make() -> Outer {
    var map: IntMap<i32> = IntMap::new();
    map.put(1, 42);
    Outer { inner: Inner { map: map, custom: Custom { value: 41 } } }
}
fn main() -> i32 {
    var h := make();
    assert(make_map().len() == 0);
    assert(make().inner.map.len() == 1);
    assert(h.borrow().inner.map.len() == 1);
    assert(h.borrow().inner.map.get_or(1, 0) == 42);
    assert(h.share().inner.map.len() == 1);
    assert(make().inner.custom.len() == 41);
    assert(h.borrow().inner.custom.len() == 41);
    assert(make().inner.custom.change() == 42);
    assert(make().inner.custom.take() == 41);
    assert(h.inner.custom.len() == 41);
    42
}
"#,
    );
    verify(&f, 42);
}

#[test]
fn invalid_projection_access_remains_rejected() {
    let f = fixture();
    for (body, diagnostic) in [
        ("make().inner.custom.value = 2;", "error[TE006]: assignment through"),
        ("let r := make().inner.custom.borrow();", "error[TE017]: borrow/share conversion requires"),
        ("let r := make().inner.custom.share();", "error[TE017]: borrow/share conversion requires"),
        ("let h := make(); h.borrow().inner.custom.change();", "error[TE017]: cannot call a share method through a borrow reference"),
        ("let h := make(); h.borrow().inner.custom.take();", "error[TE022]: a struct or array field cannot be moved out"),
        ("let h := make(); h.borrow().inner.map.put(1, 2);", "error[TE017]: cannot call a share method through a borrow reference"),
        ("var h := make(); let a := h.inner.map.borrow(); let b := h.inner.map.share(); assert(a.len() == b.len());", "error[BE005]: cannot share"),
        ("var h := make(); h.borrow().inner.map.try_reserve(1);", "error[TE017]: cannot call a share method through a borrow reference"),
        ("let h := make(); h.borrow().inner.list.push(1);", "error[TE017]: push() requires a mutable List local"),
        ("var h := make(); mutate(h.borrow().inner.map.share());", "error[TE017]:"),
        ("var h := make(); let old := replace(h.borrow().inner.text, \"z\");", "error[TE006]: replace() requires a place rooted at a named local"),
        ("var h := make(); let old := h.borrow().inner.text;", "error[TE022]: a struct or array field cannot be moved out"),
        ("var h := make(); h.share().inner.custom.combine(inspect(h.borrow()));", "error[BE005]: cannot borrow"),
        ("var h := make(); h.share().inner.custom.combine(h.inner.custom.value);", "error[BE005]: cannot read"),
        ("var h := make(); h.share().inner.map.put(1, h.inner.map.get_or(1, 0));", "error[BE005]: cannot borrow"),
        ("var h := make(); h.inner.custom.combine(h.inner.custom.value);", "error[BE005]: cannot read"),
        ("var h := make(); h.inner.map.put(1, h.inner.map.get_or(1, 0));", "error[BE005]: cannot borrow"),
    ] {
        f.write("src/main.mb", format!(r#"
use alloc::List;
type Custom {{ value: u32 }} extend {{
    fn change(share self) {{ self.value += 1; }}
    fn combine(share self, n: u32) {{ self.value += n; }}
    fn take(self) -> u32 {{ self.value }}
}}
type Inner {{ map: IntMap<i32>, custom: Custom, list: List<u32>, text: string }}
type Outer {{ inner: Inner }}
fn make() -> Outer {{ Outer {{ inner: Inner {{ map: IntMap::new(), custom: Custom {{ value: 1 }}, list: [], text: "xy".concat("") }} }} }}
fn mutate(x: share IntMap<i32>) {{ x.put(1, 2); }}
fn inspect(x: borrow Outer) -> u32 {{ x.inner.map.len() }}
fn main() {{ {body} }}
"#));
        let result = f.run(&["check"]);
        assert!(!result.status.success(), "accepted {body}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains(diagnostic), "{body}: {stderr}");
    }
}

#[test]
fn temporary_owners_are_released_after_calls_and_early_returns() {
    let f = fixture();
    let source = r#"
type Item { text: string, n: u32 } extend {
    fn read(borrow self) -> u32 { if self.n == 1 { return self.text.len(); } 0 }
}
type Outer { item: Item }
fn make() -> Outer {
    let text := "HEAP_TEXT".concat("");
    Outer { item: Item { text: text, n: 1 } }
}
fn main() -> i32 {
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < 2048 {
        total = make().item.read();
        i += 1;
    }
    total as i32
}
"#;
    f.write(
        "src/main.mb",
        source.replace("HEAP_TEXT", &"x".repeat(4096)),
    );
    verify(&f, 4096);
}

#[test]
fn receiver_and_arguments_are_evaluated_once_in_order() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type Item { n: u32 } extend {
    fn combine(borrow self, value: u32) -> u32 { self.n + value }
}
fn make(count: share u32) -> Item {
    count += 1;
    Item { n: count }
}
fn argument(count: share u32) -> u32 {
    count += 10;
    count
}
fn main() -> i32 {
    var count: u32 = 0;
    let result := make(count.share()).combine(argument(count.share()));
    assert(count == 11);
    assert(result == 12);
    42
}
"#,
    );
    verify(&f, 42);
}

#[test]
fn collection_operations_and_user_signatures_follow_receiver_type() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type Custom { value: u32 } extend {
    fn capacity(borrow self, extra: u32) -> u32 { self.value + extra }
    fn get(borrow self) -> u32 { self.value }
    fn contains(borrow self) -> bool { self.value == 41 }
    fn remove(share self, amount: u32) -> u32 { self.value -= amount; self.value }
}
type Inner { map: IntMap<i32>, set: IntSet, custom: Custom }
type Outer { inner: Inner }
fn make_map() -> IntMap<i32> { IntMap::new() }
fn make() -> Outer {
    var map: IntMap<i32> = IntMap::new();
    map.put(1, 42);
    var set := IntSet::new();
    set.insert(1);
    Outer { inner: Inner { map: map, set: set, custom: Custom { value: 41 } } }
}
fn main() -> i32 {
    var h := make();
    assert(make_map().try_reserve(1));
    assert(make().inner.map.capacity() > 0);
    assert(make().inner.map.try_reserve(1));
    assert(make().inner.map.remove(1));
    assert(make().inner.set.contains(1));
    assert(h.borrow().inner.set.contains(1));
    assert(h.borrow().inner.map.get_or(1, 0) == 42);
    assert(h.share().inner.map.try_reserve(100));
    assert(h.inner.map.capacity() >= 100);
    assert(h.inner.map.get_or(1, 0) == 42);
    assert(make().inner.custom.capacity(1) == 42);
    assert(h.borrow().inner.custom.get() == 41);
    assert(make().inner.custom.contains());
    assert(make().inner.custom.remove(1) == 40);
    42
}
"#,
    );
    verify(&f, 42);
}

#[test]
fn later_argument_return_releases_temporary_receiver() {
    let f = fixture();
    let source = r#"
type Item { text: string } extend {
    fn combine(borrow self, value: u32) -> u32 { self.text.len() + value }
}
fn make() -> Item { Item { text: "HEAP_TEXT".concat("") } }
fn run() -> u32 {
    make().combine(if true { return 42; } else { 0 })
}
fn main() -> i32 {
    var i: u32 = 0;
    var result: u32 = 0;
    loop if i < 2048 {
        result = run();
        i += 1;
    }
    result as i32
}
"#;
    f.write(
        "src/main.mb",
        source.replace("HEAP_TEXT", &"x".repeat(4096)),
    );
    verify(&f, 42);
}

#[test]
fn unrelated_methods_do_not_enable_boxed_block_receivers() {
    let f = fixture();
    for extension in [
        "",
        "type X { n: i32 } extend X { fn len(borrow self) -> u32 { 0 } }",
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"
use alloc::Box;
use alloc::List;
{extension}
fn make() -> Box<List<i32>> {{ Box(List::with_capacity(2)) }}
fn main() -> i32 ! Error {{ let n := {{ make() }}.len(); Ok(n as i32) }}
"#
            ),
        );
        let output = f.run(&["check"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "accepted extension {extension}");
        assert!(
            stderr.contains("error[TE017]: a method through a Box needs the box in a named local, field or element"),
            "{extension}: {stderr}"
        );
    }
}

#[test]
fn borrowed_nested_string_cannot_be_moved() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type Inner { text: string }
type Outer { inner: Inner }
fn extract(value: borrow Outer) -> string { value.inner.text }
fn main() -> i32 { 42 }
"#,
    );
    let output = f.run(&["check"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "accepted move through borrow");
    assert!(
        stderr.contains("error[TE022]: a struct or array field cannot be moved out"),
        "{stderr}"
    );
}

#[test]
fn disjoint_fields_can_be_used_during_a_share_method_call() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type Item { value: u32 } extend {
    fn combine(share self, n: u32) { self.value += n; }
}
type Outer { item: Item, other: u32 }
fn main() -> i32 {
    var h := Outer { item: Item { value: 38 }, other: 2 };
    h.item.combine(h.other);
    h.share().item.combine(h.other);
    assert(h.item.value == 42);
    42
}
"#,
    );
    verify(&f, 42);
}

#[test]
fn fresh_custom_share_receivers_can_be_updated() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type Counter { value: u32 } extend {
    fn increment(share self) -> u32 { self.value += 1; self.value }
}
type Outer { inner: Counter }
fn counter() -> Counter { Counter { value: 41 } }
fn make() -> Outer { Outer { inner: counter() } }
fn main() -> i32 {
    assert(counter().increment() == 42);
    assert(make().inner.increment() == 42);
    42
}
"#,
    );
    verify(&f, 42);
}

#[test]
fn immutable_named_custom_receiver_cannot_be_shared() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type Counter { value: u32 } extend {
    fn increment(share self) -> u32 { self.value += 1; self.value }
}
fn counter() -> Counter { Counter { value: 41 } }
fn main() -> i32 {
    let c := counter();
    c.increment() as i32
}
"#,
    );
    let output = f.run(&["check"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "accepted immutable share");
    assert!(
        stderr.contains("error[BE005]: cannot create Share access to an immutable owner"),
        "{stderr}"
    );
}

#[test]
fn unrelated_concat_does_not_enable_boxed_string_temporary() {
    let f = fixture();
    for extension in [
        "",
        "type X { n: u32 } extend X { fn concat(borrow self, other: u32) -> u32 { self.n + other } }",
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"
use alloc::Box;
{extension}
fn make_boxed_string() -> Box<string> {{ let text := "hello".concat(""); Box(text) }}
fn main() -> i32 {{ let value := make_boxed_string().concat("!"); value.len() as i32 }}
"#
            ),
        );
        let output = f.run(&["check"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "accepted extension {extension}");
        assert!(stderr.contains("error[TE017]: a method through a Box needs the box"), "{stderr}");
    }
}

#[test]
fn numeric_and_option_builtins_survive_unrelated_inherent_methods() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"
type X { n: u32 } extend {
    fn checked_add(borrow self, n: u32) -> u32 { self.n + n }
    fn is_some(borrow self) -> bool { self.n == 40 }
}
type Outer { n: u32, optional: u32? }
fn number() -> u32 { 40 }
fn optional() -> u32? { Some(42) }
fn main() -> i32 {
    let x := X { n: 40 };
    assert(x.checked_add(2) == 42);
    assert(x.is_some());
    let n := number();
    assert(n.checked_add(2).is_some());
    assert(number().checked_add(2).is_some());
    let v := optional();
    assert(v.is_some());
    assert(optional().is_some());
    let h := Outer { n: 40, optional: Some(42) };
    assert(h.borrow().n.checked_add(2).is_some());
    assert(h.borrow().optional.is_some());
    42
}
"#,
    );
    verify(&f, 42);
}
