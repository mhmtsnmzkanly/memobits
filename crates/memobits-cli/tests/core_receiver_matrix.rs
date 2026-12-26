//! Receiver placement and loan regression coverage for Core collections and byte ranges.
#[path = "common/app.rs"]
mod app_support;
mod common;

const KEYS: &str = r#"
type Key { id: u32 }
extend Key of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}
extend Key of KeyEquality {
    type Other = Self;
    fn key_eq(borrow self, other: borrow Key) -> bool { self.id == other.id }
}
"#;

struct Case {
    ty: &'static str,
    init: &'static str,
    calls: Vec<String>,
}

fn cases() -> Vec<Case> {
    let mut cases = vec![
        Case {
            ty: "Queue<i32>",
            init: "Queue::new()",
            calls: vec![
                "enqueue(1)",
                "try_enqueue(1)",
                "dequeue()",
                "visit(fn(x) => true)",
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        },
        Case {
            ty: "IntSet",
            init: "IntSet::new()",
            calls: vec![
                "insert(1)",
                "try_insert(1)",
                "contains(1)",
                "remove(1)",
                "visit(fn(x) => true)",
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        },
        Case {
            ty: "IntMap<i32>",
            init: "IntMap::new()",
            calls: vec![
                "put(1, 2)",
                "try_put(1, 2)",
                "remove(1)",
                "get_or(1, 0)",
                "read(1, fn(x) => x.copy())",
                "update(1, fn(x) => { x = 3; 1 })",
                "visit(fn(k, v) => true)",
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        },
        Case {
            ty: "IntMap<string>",
            init: "IntMap::new()",
            calls: vec![
                "put(1, \"a\")",
                "try_put(1, \"a\")",
                "remove(1)",
                "read(1, fn(x) => x.len())",
                "update(1, fn(x) => x.len())",
                "visit(fn(k, v) => true)",
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        },
        Case {
            ty: "ByteView<8>",
            init: "ByteView::all()",
            calls: vec![
                "len()",
                "is_empty()",
                "slice(1, 3)",
                "find(data.borrow(), 0)",
                "get(data.borrow(), 0)",
                "visit(data.borrow(), fn(x) => true)",
                "cursor()",
            ]
            .into_iter()
            .map(str::to_owned)
            .collect(),
        },
        Case {
            ty: "ByteCursor<8>",
            init: "make_cursor()",
            calls: vec!["remaining()"].into_iter().map(str::to_owned).collect(),
        },
    ];

    for (ty, init, query, value) in [
        ("Set<i32>", "Set::new_i32()", "1", "1"),
        ("Set<string>", "Set::new()", "q.borrow()", "q"),
        ("KeySet<Key>", "KeySet::new()", "q.borrow()", "q"),
        ("EqSet<Key>", "EqSet::new()", "q.borrow()", "q"),
    ] {
        let calls = vec![
            format!("insert({value})"),
            format!("try_insert({value})"),
            format!("contains({query})"),
            format!("remove({query})"),
            "visit(fn(x) => true)".into(),
        ];
        cases.push(Case { ty, init, calls });
    }
    for (ty, init, query, custom) in [
        ("Map<i32, i32>", "Map::new_i32()", "1", false),
        ("Map<string, i32>", "Map::new()", "q.borrow()", false),
        ("KeyMap<Key, i32>", "KeyMap::new()", "q.borrow()", true),
        ("EqMap<Key, i32>", "EqMap::new()", "q.borrow()", true),
    ] {
        let key = if ty.contains("Key") {
            "Key { id: 1 }"
        } else if ty.contains("string") {
            "\"a\""
        } else {
            "1"
        };
        let mut calls = vec![
            format!("put({key}, 2)"),
            format!("try_put({key}, 2)"),
            format!("contains({query})"),
            format!("remove({query})"),
            "visit(fn(k, v) => true)".into(),
        ];
        if custom {
            calls.extend([
                format!("try_insert_entry(Some(({key}, 2)))"),
                format!("take({query})"),
                format!("read({query}, fn(x) => x.copy())"),
                format!("update({query}, fn(x) => {{ x = 3; 1 }})"),
            ]);
        } else {
            calls.push(format!("get_or({query}, 0)"));
        }
        cases.push(Case { ty, init, calls });
    }
    cases
}

fn query(ty: &str) -> &'static str {
    if ty.contains("Key") || ty.contains("Eq") {
        "let q := Key { id: 1 };"
    } else if ty.contains("string") {
        "let q := \"a\";"
    } else {
        ""
    }
}

fn source(case: &Case) -> String {
    let ty = case.ty;
    let mut text = format!(
        "{KEYS}
type Holder {{ value: {ty} }}
type Outer {{ holder: Holder }}
fn make_cursor() -> ByteCursor<8> {{
    let v: ByteView<8> = ByteView::all();
    v.cursor()
}}
fn main() -> i32 {{\n"
    );
    let mut calls: Vec<String> = case.calls.clone();
    if !ty.starts_with("Byte") {
        calls.extend(["len()", "capacity()", "try_reserve(1)", "shrink()"].map(str::to_owned));
    }
    if ty.starts_with("ByteCursor") {
        for width in [
            "u8", "u16_le", "u16_be", "u32_le", "u32_be", "u64_le", "u64_be",
        ] {
            calls.push(format!("read_{width}(data.borrow())"));
            calls.push(format!("write_{width}(data.share(), 1)"));
        }
    }
    let seed = if ty.starts_with("Queue") {
        Some("enqueue(42)".to_owned())
    } else if ty.contains("Map") {
        let key = if ty.contains("Key") || ty.contains("Eq") {
            "Key { id: 1 }"
        } else if ty.contains("string") && !ty.contains("IntMap") {
            "\"a\""
        } else {
            "1"
        };
        let value = if ty.contains("IntMap<string>") {
            "\"a\""
        } else {
            "42"
        };
        Some(format!("put({key}, {value})"))
    } else if ty.contains("Set") {
        let value = if ty.contains("Key") || ty.contains("Eq") {
            "Key { id: 1 }"
        } else if ty.contains("string") {
            "\"a\""
        } else {
            "1"
        };
        Some(format!("insert({value})"))
    } else {
        None
    };
    for (index, call) in calls.into_iter().enumerate() {
        let method = call.split('(').next().unwrap();
        let share = matches!(
            method,
            "enqueue"
                | "try_enqueue"
                | "dequeue"
                | "insert"
                | "try_insert"
                | "remove"
                | "put"
                | "try_put"
                | "take"
                | "try_insert_entry"
                | "update"
                | "try_reserve"
                | "shrink"
        ) || method.starts_with("read_")
            || method.starts_with("write_");
        let check = |receiver: &str| {
            let expr = format!("{receiver}.{call}");
            let expected = match method {
                "len" if ty.starts_with("Byte") => "8",
                "len" => "1",
                "capacity" => "",
                "contains" | "visit" | "remove" | "try_reserve" => "true",
                "insert" => "false",
                "get_or" => "42",
                "remaining" => "8",
                _ => "",
            };
            let action = match method {
                "is_empty" => format!("assert(!{expr});"),
                "slice" => format!("assert({expr}.is_some());"),
                "find" => format!("assert(({expr} ?? 9) == 0);"),
                "capacity" => format!("assert({expr} >= 1);"),
                "get" => format!("assert(({expr} ?? 9) == 0);"),
                "dequeue" => format!("assert(({expr} ?? 0) == 42);"),
                "cursor" => format!("let c := {expr}; assert(c.remaining() == 8);"),
                "read" if ty.contains("string") => format!("assert(({expr} ?? 0) == 1);"),
                "read" => format!("assert(({expr} ?? 0) == 42);"),
                "update" => format!("assert(({expr} ?? 0) == 1);"),
                "try_put" => format!("assert({expr}.is_none());"),
                "try_enqueue" => format!("assert({expr}.is_none());"),
                "try_insert_entry" => format!("assert({expr}.is_some());"),
                "try_insert" if ty == "IntSet" || ty == "Set<i32>" => {
                    format!("assert(!({expr} ?? true));")
                }
                "try_insert" => format!("let r := {expr}; assert(!r.0);"),
                "take" => format!("assert({expr}.is_some());"),
                _ if method.starts_with("read_") => format!("assert(({expr} ?? 9) == 0);"),
                _ if method.starts_with("write_") => format!("assert({expr});"),
                _ if !expected.is_empty() && matches!(expected, "true" | "false") => {
                    if expected == "true" {
                        format!("assert({expr});")
                    } else {
                        format!("assert(!{expr});")
                    }
                }
                _ if !expected.is_empty() => format!("assert({expr} == {expected});"),
                _ => format!("{expr};"),
            };
            let after = match method {
                "enqueue" | "try_enqueue" => format!("assert({receiver}.len() == 2);"),
                "dequeue" | "remove" | "take" => format!("assert({receiver}.len() == 0);"),
                "insert" | "try_insert" | "put" | "try_put" | "update" | "shrink" => {
                    format!("assert({receiver}.len() == 1);")
                }
                _ => String::new(),
            };
            if method.starts_with("write_") {
                let width = match method.split('_').nth(1).unwrap() {
                    "u8" => 1,
                    "u16" => 2,
                    "u32" => 4,
                    _ => 8,
                };
                let index = if method.ends_with("_be") {
                    width - 1
                } else {
                    0
                };
                return format!(
                    "{action} assert(data[{index}] == 1); assert({receiver}.remaining() == {});",
                    8 - width
                );
            }
            if method.starts_with("read_") {
                return format!("{action} assert({receiver}.remaining() < 8);");
            }
            format!("{action} {after}")
        };
        for place in ["local", "field", "nested"] {
            let (setup, receiver) = match place {
                "local" => (format!("var x: {ty} = {}; ", case.init), "x"),
                "field" => (
                    format!("var x := Holder {{ value: {} }}; ", case.init),
                    "x.value",
                ),
                _ => (
                    format!(
                        "var x := Outer {{ holder: Holder {{ value: {} }} }}; ",
                        case.init
                    ),
                    "x.holder.value",
                ),
            };
            let seed = seed
                .as_ref()
                .map(|s| format!("{receiver}.{s};"))
                .unwrap_or_default();
            text.push_str(&format!(
                "{{ {setup} {} var data: array<u8, 8> = [0; 8]; {seed} {} }}\n",
                query(ty),
                check(receiver)
            ));
        }
        let access = if share { "share" } else { "borrow" };
        let function = format!(
            "fn arm_{index}(x: {access} Outer) {{ {} var data: array<u8, 8> = [0; 8]; {} }}\n",
            query(ty),
            check("x.holder.value")
        );
        text.insert_str(0, &function);
        let seed_owner = seed
            .as_ref()
            .map(|s| format!("x.holder.value.{s};"))
            .unwrap_or_default();
        text.push_str(&format!("{{ var x := Outer {{ holder: Holder {{ value: {} }} }}; {seed_owner} arm_{index}(x.{access}()); }}\n", case.init));
    }
    text.push_str("42 }");
    text
}

#[test]
fn core_methods_on_local_and_projected_receivers() {
    for case in cases() {
        let f = app_support::app_fixture("core-receiver", "receivers");
        f.write(
            "project.toml",
            "[package]\nname='receivers'\n[host.cli]\nentry='app::main'\nstack_size=65536\n",
        );
        let source = source(&case);
        f.write("src/app.mb", &source);
        let result = f.run(&["run"]);
        assert!(
            result.status.success(),
            "{}: {}\n{source}",
            case.ty,
            String::from_utf8_lossy(&result.stderr)
        );
        assert_eq!(result.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn projected_loans_and_user_methods_keep_their_types() {
    let f = app_support::app_fixture("core-receiver-loans", "loans");
    assert_eq!(
        f.result(
            r#"
type H { map: IntMap<i32> }
type O { h: H }
type Custom { value: u32 } extend {
    fn len(borrow self) -> u32 { self.value }
    fn try_reserve(share self, n: u32) -> bool { self.value += n; true }
}
type Mixed { custom: Custom, list: List<i32>, text: string }
fn read_map(x: borrow IntMap<i32>) -> u32 { x.len() }
fn reserve_map(x: share IntMap<i32>) -> bool { assert(x.len() == 1); x.try_reserve(1) }
fn main() -> i32 {
    var h := O { h: H { map: IntMap::new() } };
    h.h.map.put(1, 42);
    assert(h.h.map.borrow().len() == 1);
    assert(h.h.map.share().try_reserve(1));
    assert(h.h.map.borrow().get_or(1, 0) == 42);
    let b := h.h.map.borrow();
    assert(b.len() == 1);
    assert(read_map(b) == 1);
    assert(b.get_or(1, 0) == 42);
    assert(reserve_map(h.h.map.share()));
    var m := Mixed { custom: Custom { value: 40 }, list: [], text: "ab" };
    m.list.push(1);
    assert(m.list.len() == 1);
    assert(m.text.len() == 2);
    assert(m.custom.len() == 40);
    assert(m.custom.try_reserve(2));
    assert(m.custom.len() == 42);
    h.h.map.get_or(1, 0)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn invalid_collection_loans_are_rejected() {
    let f = app_support::app_fixture("core-receiver-errors", "loans");
    let pre = r#"
type H { map: IntMap<i32> }
fn both(a: borrow IntMap<i32>, b: share IntMap<i32>) -> u32 { a.len() }
fn main() -> i32 {
"#;
    for (body, code, detail) in [
        ("let h := H { map: IntMap::new() }; h.map.try_reserve(1); 42", "BE005", "immutable owner"),
        ("var h := H { map: IntMap::new() }; let b := h.map.borrow(); h.map.put(1, 42); b.len() as i32", "BE005", "while it is borrowed"),
        ("var h := H { map: IntMap::new() }; both(h.map.borrow(), h.map.share()) as i32", "BE005", "another argument"),
        ("var h := H { map: IntMap::new() }; let b := h.map.borrow(); b.try_reserve(1); 42", "TE017", "share method through a borrow"),
        ("var x: IntMap<i32> = IntMap::new(); let y := x; x.len() as i32", "BE001", "after a move"),
    ] {
        f.rejects(&format!("{pre}{body} }}"), code, detail);
    }
}

#[test]
fn generic_interface_dispatch_preserves_projected_collection_loans() {
    let f = app_support::app_fixture("core-receiver-generic", "generic");
    assert_eq!(
        f.result(
            r#"
interface Count { fn count(borrow self) -> u32; }
interface Add { fn add(share self, value: i32); }
type H { map: IntMap<i32> }
type Outer { h: H }
extend H of Count {
    fn count(borrow self) -> u32 { self.map.len() }
}
extend H of Add {
    fn add(share self, value: i32) { self.map.put(1, value); }
}
fn count<T>(x: borrow T) -> u32 where T: Count { x.Count::count() }
fn add<T>(x: share T, value: i32) where T: Add { x.Add::add(value); }
fn main() -> i32 {
    var o := Outer { h: H { map: IntMap::new() } };
    assert(count(o.h.borrow()) == 0);
    add(o.h.share(), 42);
    assert(count(o.h.borrow()) == 1);
    o.h.map.get_or(1, 0)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn projected_len_and_reserve_agree_across_artifacts() {
    let f = app_support::app_fixture("core-receiver-parity", "parity");
    f.write(
        "src/app.mb",
        r#"
type H { map: IntMap<i32> }
type O { h: H }
fn main() -> i32 {
    var local: IntMap<i32> = IntMap::new();
    var nested := O { h: H { map: IntMap::new() } };
    assert(local.try_reserve(1));
    assert(nested.h.map.try_reserve(1));
    local.put(1, 42);
    nested.h.map.put(1, 42);
    assert(local.len() == nested.h.map.len());
    assert(nested.h.map.len() == 1);
    assert(local.get_or(1, 0) == nested.h.map.get_or(1, 0));
    nested.h.map.get_or(1, 0)
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{:?}", source);
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "core.wasm"]);
    assert!(build.status.success(), "{:?}", build);
    for engine in ["wasmi", "wasmtime"] {
        if engine == "wasmtime" && !cfg!(feature = "wasmtime") {
            continue;
        }
        let run = f.run(&["run", "--engine", engine, "core.wasm"]);
        assert!(run.status.success(), "{:?}", run);
        assert_eq!(run.stdout, source.stdout);
    }
    #[cfg(feature = "wasmtime")]
    {
        let build = f.run(&["build", "--output", "component.wasm"]);
        assert!(build.status.success(), "{:?}", build);
        let run = f.run(&["run", "--engine", "wasmtime", "component.wasm"]);
        assert!(run.status.success(), "{:?}", run);
        assert_eq!(run.stdout, source.stdout);
    }
}

#[test]
fn consuming_heap_receivers_require_ownership() {
    let f = app_support::app_fixture("core-receiver-consume", "consume");
    let pre = r#"
type Owned { text: string } extend {
    fn finish(self) -> u32 { self.text.len() }
}
type Scalar { value: u32 } extend {
    fn finish(self) -> u32 { self.value }
}
"#;
    for access in ["borrow", "share"] {
        f.rejects(
            &format!(
                "{pre} fn bad(x: {access} Owned) -> u32 {{ x.finish() }} fn main() -> i32 {{ 42 }}"
            ),
            "TE017",
            "cannot consume a receiver through a reference",
        );
    }
    assert_eq!(
        f.result(&format!(
            "{pre} fn main() -> i32 {{ let x := Scalar {{ value: 42 }}; x.finish() as i32 }}"
        )),
        "Result: i32(42)"
    );
}

#[test]
fn indexed_boxed_and_labeled_receivers_preserve_access() {
    let f = app_support::app_fixture("core-receiver-projections", "projections");
    assert_eq!(
        f.result(
            r#"
type H { map: IntMap<i32> }
fn main() -> i32 {
    var rows: List<H> = [H { map: IntMap::new() }];
    rows[0].map.put(1, 42);
    assert(rows[0].map.len() == 1);
    var boxed := Box(H { map: IntMap::new() });
    assert(boxed.map.try_reserve(1));
    boxed.map.put(1, 42);
    var pair: (map: IntMap<i32>, flag: bool) = (IntMap::new(), true);
    pair.map.put(1, 42);
    assert(pair.map.len() == 1);
    assert(boxed.map.get_or(1, 0) == rows[0].map.get_or(1, 0));
    pair.map.get_or(1, 0)
}
"#
        ),
        "Result: i32(42)"
    );
    for (body, code, detail) in [
        (
            "var h := H { map: IntMap::new() }; h.map.borrow().try_reserve(1); 42",
            "TE017",
            "share method through a borrow",
        ),
        (
            "let h := H { map: IntMap::new() }; h.map.share(); 42",
            "TE017",
            "share conversion requires a mutable local owner",
        ),
    ] {
        f.rejects(
            &format!("type H {{ map: IntMap<i32> }} fn main() -> i32 {{ {body} }}"),
            code,
            detail,
        );
    }
}
