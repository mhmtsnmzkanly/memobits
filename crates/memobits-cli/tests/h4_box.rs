//! H4: `Box<T>`.
//!
//! `use alloc::Box;`, `Box(value)`, `unbox(b)`, auto-deref for fields,
//! methods, indexing and `match`, recursive types through a box, boxes inside
//! every container, exact release under capped memory and the diagnostics.
//! Every positive program runs from source and as a standalone Wasm artifact.

mod common;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;
use std::{fs, process::Output};

fn make_fixture(source: &str) -> Fixture {
    fixture_using(&[("main", source)], "")
}

fn fixture_using(modules: &[(&str, &str)], extra_manifest: &str) -> Fixture {
    project_fixture(
        "memobits-h4",
        &format!("[package]\nname='h4'\nentry='main::main'\n{extra_manifest}"),
        modules,
    )
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn rejects_with(f: &Fixture, code: &str, needle: &str) {
    let output = f.run(&["check", "--tests"]);
    let stderr = text(&output.stderr);
    assert!(!output.status.success(), "accepted");
    assert!(
        stderr.contains(code) && stderr.contains(needle),
        "expected {code} `{needle}`:\n{stderr}"
    );
}

/// Compile `source` and return stderr; `check` must fail with `code` and the
/// message must contain `needle`.
fn rejects(source: &str, code: &str, needle: &str) {
    rejects_with(&make_fixture(source), code, needle);
}

/// `check`, `test` (expected count when nonzero), source `run` and standalone
/// Wasm `run`, each with empty stderr and the same `Result: i32(expected)`.
fn verify(f: &Fixture, tests: usize, expected: i64, label: &str) {
    let checked = f.run(&["check"]);
    assert!(
        checked.status.success(),
        "{label}: {}",
        text(&checked.stderr)
    );
    if tests > 0 {
        let report = f.run(&["test"]);
        let stdout = text(&report.stdout);
        assert!(
            report.status.success()
                && stdout.contains(&format!("test result: ok. {tests} passed; 0 failed")),
            "{label}: {stdout}{}",
            text(&report.stderr)
        );
    }
    let want = format!("Result: i32({expected})\n");
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "{label} source run: {}",
        text(&source_run.stderr)
    );
    assert_eq!(text(&source_run.stdout), want, "{label} (source)");
    let build = f.run(&["build", "--output", "h4.wasm"]);
    assert!(build.status.success(), "{label}: {}", text(&build.stderr));
    let wasm = f.run(&["run", "h4.wasm"]);
    assert!(
        wasm.status.success() && wasm.stderr.is_empty(),
        "{label} wasm run: {}",
        text(&wasm.stderr)
    );
    assert_eq!(text(&wasm.stdout), want, "{label} (wasm)");
}

fn single(source: &str, tests: usize, expected: i64, label: &str) {
    verify(&make_fixture(source), tests, expected, label);
}

// ---------------------------------------------------------------------------
// Construction, ownership and auto-deref

#[test]
fn box_construction_fields_and_assignment_through_the_box() {
    single(
        include_str!("fixtures/h4_box/construction.mb"),
        0,
        50,
        "construction",
    );
}

#[test]
fn methods_indexing_replace_and_swap_see_through_the_box() {
    single(
        include_str!("fixtures/h4_box/methods_and_indexing.mb"),
        0,
        // 3 + 2 + 7 + 9 + 6 + (2 + 1)
        30,
        "methods",
    );
}

#[test]
fn boxes_hold_strings_lists_functions_enums_and_nest() {
    single(
        include_str!("fixtures/h4_box/nested_values.mb"),
        0,
        // 11 + 3 + 2 + 12 + 5 + 7
        40,
        "contents",
    );
}

#[test]
fn boxes_inside_containers_options_results_and_tuples() {
    single(
        include_str!("fixtures/h4_box/containers.mb"),
        0,
        // 15 + 2 + 11 + 4 + 8
        40,
        "containers",
    );
}

// ---------------------------------------------------------------------------
// Recursive types: list and tree

const TREE: &str = include_str!("fixtures/h4_box/tree.mb");

#[test]
fn binary_tree_insert_sum_depth_and_nested_patterns() {
    let source = format!(
        r#"{TREE}
test fn tree_shape() {{
    let t0 := insert(Tree::Leaf, 8);
    let t1 := insert(t0, 4);
    let t2 := insert(t1, 12);
    let t3 := insert(t2, 2);
    let t4 := insert(t3, 6);
    assert(sum(t4.borrow()) == 32);
    assert(depth(t4.borrow()) == 3);
    assert(leftmost(t4.borrow()) == 4 + 2);
}}
fn main() -> i32 {{
    let t0 := insert(Tree::Leaf, 8);
    let t1 := insert(t0, 4);
    let t2 := insert(t1, 12);
    let t3 := insert(t2, 2);
    let t4 := insert(t3, 6);
    sum(t4.borrow()) * 10 + depth(t4.borrow())
}}
"#
    );
    single(&source, 1, 323, "tree");
}

#[test]
fn linked_list_and_owned_match_consume_the_box() {
    single(
        include_str!("fixtures/h4_box/linked_list.mb"),
        0,
        // 200 * 1000 + 20100 + 55
        220155,
        "list",
    );
}

#[test]
fn deep_recursion_stays_within_the_stack() {
    single(
        include_str!("fixtures/h4_box/deep_recursion.mb"),
        0,
        400,
        "deep",
    );
}

// ---------------------------------------------------------------------------
// Capped memory: build and drop trees repeatedly

const ITERATIONS: u32 = 4_096;

fn read_uleb(bytes: &[u8], cursor: &mut usize) -> u32 {
    let mut value = 0;
    let mut shift = 0;
    loop {
        let byte = bytes[*cursor];
        *cursor += 1;
        value |= u32::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return value;
        }
        shift += 7;
        assert!(shift < 35, "invalid Wasm LEB128");
    }
}

fn write_uleb(mut value: u32, output: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        output.push(byte);
        if value == 0 {
            break;
        }
    }
}

/// Lower the memory maximum to the initial size plus one page, so repeated
/// iterations must reuse released blocks.
fn cap_memory(bytes: &[u8]) -> (Vec<u8>, u32, u32) {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0");
    let mut module = bytes[..8].to_vec();
    let mut section_start = 8;
    let mut result = None;
    while section_start < bytes.len() {
        let id = bytes[section_start];
        let mut header_cursor = section_start + 1;
        let payload_len = read_uleb(bytes, &mut header_cursor) as usize;
        let payload_start = header_cursor;
        let section_end = payload_start + payload_len;
        if id != 5 {
            module.extend_from_slice(&bytes[section_start..section_end]);
        } else {
            let mut cursor = payload_start;
            assert_eq!(read_uleb(bytes, &mut cursor), 1, "expected one memory");
            let limits = read_uleb(bytes, &mut cursor);
            assert_ne!(limits & 1, 0, "expected a declared maximum");
            let initial = read_uleb(bytes, &mut cursor);
            let maximum_start = cursor;
            let old_maximum = read_uleb(bytes, &mut cursor);
            let new_maximum = initial + 1;
            assert!(new_maximum <= old_maximum);
            let mut payload = bytes[payload_start..maximum_start].to_vec();
            write_uleb(new_maximum, &mut payload);
            payload.extend_from_slice(&bytes[cursor..section_end]);
            module.push(id);
            write_uleb(payload.len() as u32, &mut module);
            module.extend_from_slice(&payload);
            result = Some((initial, new_maximum));
        }
        section_start = section_end;
    }
    let (initial, maximum) = result.expect("Wasm memory section");
    (module, initial, maximum)
}

fn stress_program(keep_declaration: &str, keep_statement: &str) -> String {
    format!(
        r#"{TREE}
use alloc::List;
fn grow(seed: i32) -> Tree {{
    let t0 := insert(Tree::Leaf, 8 + seed % 3);
    let t1 := insert(t0, 4);
    let t2 := insert(t1, 12);
    let t3 := insert(t2, 2);
    let t4 := insert(t3, 6);
    let t5 := insert(t4, 10);
    let t6 := insert(t5, 14);
    insert(t6, 1)
}}
fn main() -> i32 {{
    var iteration: i32 = 0;
    var total: i32 = 0;
    {keep_declaration}
    loop {{
        if iteration == {ITERATIONS} {{ break; }}
        let t := grow(iteration);
        total += sum(t.borrow()) + depth(t.borrow());
        {keep_statement}
        iteration += 1;
    }}
    total
}}
"#
    )
}

fn stress_expected() -> i64 {
    // The tree holds 8 + seed % 3, 4, 12, 2, 6, 10, 14 and 1; its depth is 4
    // for seed % 3 == 0, 4 for 1 and 4 for 2 (8, 9, 10 stay on the same shape).
    let mut total = 0i64;
    for seed in 0..i64::from(ITERATIONS) {
        let root = 8 + seed % 3;
        let sum = root + 4 + 12 + 2 + 6 + 10 + 14 + 1;
        // Insert order: root, 4, 12, 2, 6, 10, 14, 1. For root 10 the value 10
        // goes right of 4's sibling differently, so compute the depth by
        // simulation.
        let mut nodes: Vec<(i64, Option<usize>, Option<usize>)> = vec![(root, None, None)];
        for value in [4, 12, 2, 6, 10, 14, 1] {
            let mut at = 0usize;
            loop {
                let go_left = value < nodes[at].0;
                let next = if go_left { nodes[at].1 } else { nodes[at].2 };
                match next {
                    Some(child) => at = child,
                    None => {
                        nodes.push((value, None, None));
                        let index = nodes.len() - 1;
                        if go_left {
                            nodes[at].1 = Some(index);
                        } else {
                            nodes[at].2 = Some(index);
                        }
                        break;
                    }
                }
            }
        }
        fn height(nodes: &[(i64, Option<usize>, Option<usize>)], at: Option<usize>) -> i64 {
            match at {
                None => 0,
                Some(index) => 1 + height(nodes, nodes[index].1).max(height(nodes, nodes[index].2)),
            }
        }
        total += sum + height(&nodes, Some(0));
    }
    total
}

fn run_capped(source: &str) -> (Fixture, Output, Option<(u32, u32)>) {
    let f = make_fixture(source);
    let build = f.run(&["build", "--output", "stress.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let path = f.0.join("stress.wasm");
    let (capped, initial, maximum) = cap_memory(&fs::read(&path).unwrap());
    fs::write(&path, capped).unwrap();
    let output = f.run(&["run", "stress.wasm"]);
    (f, output, Some((initial, maximum)))
}

#[test]
fn building_and_dropping_trees_releases_exactly_under_the_cap() {
    let source = stress_program("", "");
    let f = make_fixture(&source);
    let expected = stress_expected();
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "source run: {}",
        text(&source_run.stderr)
    );
    assert_eq!(
        text(&source_run.stdout),
        format!("Result: i32({expected})\n")
    );
    let (_f, output, limits) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        text(&output.stderr)
    );
    assert_eq!(text(&output.stdout), format!("Result: i32({expected})\n"));
    let (initial, maximum) = limits.unwrap();
    assert_eq!(maximum, initial + 1);
}

#[test]
fn mutation_check_keeping_trees_exhausts_the_capped_memory() {
    // The same program, but every round keeps its tree in a List that is never
    // emptied (a release removed from the clean program): the cap must trap.
    let source = stress_program("var kept: List<Tree> = [];", "kept.push(t);");
    let (_f, output, _) = run_capped(&source);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        text(&output.stderr).contains("guest heap allocation failed"),
        "{}",
        text(&output.stderr)
    );
}

#[test]
fn box_contents_and_owned_matches_release_exactly_under_the_cap() {
    let source = format!(
        r#"use alloc::Box;
use alloc::List;
type Item {{ text: string, n: i32 }}
type Wrap [Empty, Full(Box<Item>, Box<List<i32>>)]
fn take(w: Wrap) -> i32 {{
    match w {{
        Empty => 0,
        Full(item, list) => {{
            let inner := unbox(item);
            let numbers := unbox(list);
            (inner.text.len() + numbers.len()) as i32 + inner.n
        }}
    }}
}}
fn peek(w: borrow Wrap) -> i32 {{
    match w {{
        Empty => 0,
        Full(item, _) => item.n,
    }}
}}
fn mk(seed: i32) -> Wrap {{
    let text := "{text}".concat("");
    var numbers: List<i32> = [];
    numbers.push(seed);
    numbers.push(2);
    Wrap::Full(Box(Item {{ text: text, n: 3 }}), Box(numbers))
}}
fn spare() -> i32 {{
    let text := "{text}".concat("");
    let dropped := Box(Item {{ text: text, n: 9 }});
    dropped.n
}}
fn round(seed: i32) -> i32 {{
    let w := mk(seed);
    let p := peek(w.borrow());
    let w2 := mk(seed + 1);
    let nested := Box(Box(Item {{ text: "static", n: 1 }}));
    p + take(w) + take(w2) + spare() + nested.n
}}
fn main() -> i32 {{
    var i: i32 = 0;
    var total: i32 = 0;
    loop {{
        if i == {ITERATIONS} {{ break; }}
        total += round(i % 7);
        i += 1;
    }}
    total
}}
"#,
        text = "x".repeat(512)
    );
    // peek 3, take(w) 512 + 2 + 3, take(w2) 512 + 2 + 3, spare 9, nested 1
    let per_round = 3 + 517 + 517 + 9 + 1;
    let f = make_fixture(&source);
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "source run: {}",
        text(&source_run.stderr)
    );
    let expected = i64::from(ITERATIONS) * per_round;
    assert_eq!(
        text(&source_run.stdout),
        format!("Result: i32({expected})\n")
    );
    let (_f, output, _) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        text(&output.stderr)
    );
    assert_eq!(text(&output.stdout), format!("Result: i32({expected})\n"));
}

// ---------------------------------------------------------------------------
// Diagnostics

#[test]
fn box_needs_its_import() {
    rejects(
        "type P { x: i32 }\nfn make() -> Box<P> => Box(P { x: 1 })\nfn main() {}\n",
        "NE003",
        "unknown type 'Box'",
    );
    rejects(
        "type P { x: i32 }\nfn make() -> Box<P> => Box(P { x: 1 })\nfn main() {}\n",
        "NE003",
        "add `use alloc::Box;` to use Box",
    );
    rejects(
        "type P { x: i32 }\nfn main() { let b := Box(P { x: 1 }); }\n",
        "NE001",
        "add `use alloc::Box;` to construct a Box",
    );
}

#[test]
fn box_is_unavailable_without_the_alloc_layer() {
    let f = fixture_using(
        &[("main", "use alloc::Box;\nfn main() -> i32 { 1 }\n")],
        "[build]\nalloc = false\n",
    );
    rejects_with(&f, "ME012", "the project sets `[build] alloc = false`");
}

#[test]
fn a_user_type_named_box_still_works_without_the_import() {
    single(
        "type Box<T> { value: T }\nfn main() -> i32 {\n    let b := Box<i32> { value: 41 };\n    b.value + 1\n}\n",
        0,
        42,
        "user Box",
    );
}

#[test]
fn recursion_is_rejected_unless_it_goes_through_a_box() {
    rejects(
        "type A { a: A }\nfn main() {}\n",
        "TE026",
        "recursive struct: 'A' contains 'A' by value",
    );
    rejects(
        "type L [Nil, Cons(i32, L)]\nfn main() {}\n",
        "TE026",
        "contains 'L' by value",
    );
    rejects(
        "type A { b: B }\ntype B { a: A }\nfn main() {}\n",
        "TE026",
        "by value",
    );
    // Through a box, an Option of a box or a List of boxes it is fine.
    single(
        include_str!("fixtures/h4_box/recursive_containers.mb"),
        0,
        2,
        "recursion",
    );
}

#[test]
fn ownership_errors_through_boxes() {
    rejects(
        "use alloc::Box;\ntype P { x: i32 }\nfn main() -> i32 {\n    let b := Box(P { x: 1 });\n    let c := b;\n    b.x\n}\n",
        "BE001",
        "'b' is unavailable after a move",
    );
    rejects(
        "use alloc::Box;\ntype T { l: Box<i32>, k: i32 }\nfn main() -> i32 {\n    let t := T { l: Box(1), k: 2 };\n    let x := t.l;\n    t.k\n}\n",
        "TE022",
        "cannot be moved out by field access",
    );
    rejects(
        "use alloc::Box;\ntype T { s: string }\nfn main() -> i32 {\n    let b := Box(T { s: \"a\" });\n    let s := b.s;\n    1\n}\n",
        "TE022",
        "cannot be moved out by field access",
    );
    rejects(
        "use alloc::Box;\ntype P { x: i32 }\nfn main() -> i32 {\n    let b := Box(P { x: 1 });\n    b.x = 5;\n    b.x\n}\n",
        "TE004",
        "cannot assign to a value inside an immutable Box binding 'b'",
    );
    rejects(
        "use alloc::Box;\nfn main() -> i32 {\n    let n := 5;\n    unbox(n)\n}\n",
        "TE007",
        "unbox() requires an owned Box",
    );
    rejects(
        "use alloc::Box;\ntype P { x: i32 }\nfn main() -> i32 {\n    let p := P { x: 1 };\n    let b := Box(p.borrow());\n    1\n}\n",
        "TE017",
        "Box contents cannot be references",
    );
    rejects(
        "use alloc::Box;\ntype P { x: i32 }\nextend P { fn eat(self) -> i32 { self.x } }\nfn main() -> i32 {\n    let b := Box(Box(P { x: 1 }));\n    b.eat()\n}\n",
        "TE017",
        "consumes one Box level",
    );
}

#[test]
fn consuming_nested_patterns_through_boxes_move_and_release_the_payload() {
    single(
        include_str!("fixtures/h4_box/in_place_pattern.mb"),
        1,
        14,
        "consuming nested Box pattern",
    );
}

#[test]
fn consuming_nested_box_patterns_release_all_parts_under_the_memory_cap() {
    let iterations = ITERATIONS;
    let source = format!(
        r#"use alloc::Box;
type Tree [Leaf(string), Node(Box<Tree>, string, i32)]
fn consume(t: Tree) -> i32 {{
    match t {{
        Node(Leaf(label), _, value) if value > 0 => label.len() as i32 + value,
        Node(_, _, value) => value,
        Leaf(_) => 0,
    }}
}}
fn make(value: i32) -> Tree {{
    let label := "{text}".concat("");
    let outer := "{text}".concat("");
    Node(Box(Leaf(label)), outer, value)
}}
fn main() -> i32 {{
    var i: i32 = 0;
    var total: i32 = 0;
    loop {{
        if i == {iterations} {{ break; }}
        let tree := make(i % 2);
        total += consume(tree);
        i += 1;
    }}
    total
}}"#,
        text = "x".repeat(512),
        iterations = iterations
    );
    let (_f, output, limits) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        text(&output.stderr)
    );
    let expected = i64::from(iterations / 2) * 513;
    assert_eq!(text(&output.stdout), format!("Result: i32({expected})\n"));
    let (initial, maximum) = limits.unwrap();
    assert_eq!(maximum, initial + 1);
}

#[test]
fn reassignment_drop_and_early_return_release_exactly_under_the_cap() {
    let source = format!(
        r#"use alloc::Box;
use alloc::List;
type S {{ a: Box<string>, n: i32 }}
fn early(flag: bool) -> i32 {{
    let b := Box(5);
    let c := Box(6);
    if flag {{ return unbox(b); }}
    unbox(c)
}}
fn round() -> i32 {{
    var b := Box(1);
    b = Box(2);
    let one := unbox(b);
    let text := "{text}".concat("");
    var s := S {{ a: Box(text), n: 1 }};
    s.a = Box("z");
    var l: List<Box<i32>> = [];
    l.push(Box(3));
    l[0] = Box(4);
    let d := Box(9);
    drop(d);
    let e := early(true) + early(false);
    one + s.n + l.len() as i32 + e
}}
fn main() -> i32 {{
    var i: i32 = 0;
    var total: i32 = 0;
    loop {{
        if i == {ITERATIONS} {{ break; }}
        total += round();
        i += 1;
    }}
    total
}}
"#,
        text = "x".repeat(512)
    );
    let expected = i64::from(ITERATIONS) * 15;
    let f = make_fixture(&source);
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "source run: {}",
        text(&source_run.stderr)
    );
    assert_eq!(
        text(&source_run.stdout),
        format!("Result: i32({expected})\n")
    );
    let (_f, output, _) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        text(&output.stderr)
    );
    assert_eq!(text(&output.stdout), format!("Result: i32({expected})\n"));
}

#[test]
fn live_loans_block_moving_or_writing_a_box() {
    rejects(
        "use alloc::Box;\ntype P { x: i32 }\nfn main() -> i32 {\n    let b := Box(P { x: 1 });\n    let r := b.borrow();\n    let p := unbox(b);\n    r.x + p.x\n}\n",
        "BE005",
        "cannot move `b` while it is borrowed",
    );
    rejects(
        "use alloc::Box;\ntype P { x: i32 }\nfn main() -> i32 {\n    var b := Box(P { x: 1 });\n    let r := b.borrow();\n    b.x = 4;\n    r.x\n}\n",
        "BE005",
        "cannot write this value while it is borrowed",
    );
}

// ---------------------------------------------------------------------------
// H4b: release of recursive owners does not recurse per node

const GROW_LIST: &str = include_str!("fixtures/h4_box/grow_list.mb");

#[test]
fn dropping_a_million_node_list_neither_traps_nor_recurses() {
    single(
        &format!(
            r#"{GROW_LIST}
fn round() -> i32 {{
    var h := Holder {{ head: Cell::Nil }};
    grow(h.share(), 1000000);
    match h.head {{
        Nil => 0,
        Cons(v, _) => v,
    }}
}}
fn main() -> i32 {{
    // Two rounds: the second reuses the million blocks the first released.
    round() - 999999 + round() - 999999 + 42
}}
"#
        ),
        0,
        42,
        "million list",
    );
}

const SHAPES: &str = include_str!("fixtures/h4_box/shapes.mb");

// Each shape runs in its own program: the allocator reuses released blocks
// first-fit, so mixing block sizes in one run would only measure its scan.
#[test]
fn dropping_degenerate_trees_and_other_recursive_shapes_is_iterative() {
    for (call, expected, label) in [
        ("left(100000)", 100_000, "left spine"),
        ("right(100000)", 100_000, "right spine"),
        ("kids(200000)", 200_000, "list of children"),
        ("mutual(100000)", 100_000, "mutual recursion"),
    ] {
        single(
            &format!("{SHAPES}fn main() -> i32 {{\n    {call}\n}}\n"),
            0,
            expected,
            label,
        );
    }
}

#[test]
fn a_balanced_tree_drops_after_a_deep_walk() {
    single(
        &format!(
            r#"{TREE}
fn full(depth: i32, base: i32) -> Tree {{
    if depth == 0 {{ Tree::Leaf }} else {{
        Tree::Node(Box(full(depth - 1, base * 2)), base, Box(full(depth - 1, base * 2 + 1)))
    }}
}}
fn count(t: borrow Tree) -> i32 {{
    match t {{
        Leaf => 0,
        Node(l, _, r) => 1 + count(l.borrow()) + count(r.borrow()),
    }}
}}
fn main() -> i32 {{
    let t := full(16, 1);
    count(t.borrow()) - 65535 + 5
}}
"#
        ),
        0,
        5,
        "balanced",
    );
}

fn long_list_program(keep_declaration: &str, keep_statement: &str) -> String {
    format!(
        r#"{GROW_LIST}
use alloc::List;
fn main() -> i32 {{
    var total: i32 = 0;
    var round: i32 = 0;
    {keep_declaration}
    loop {{
        if round == 300 {{ break; }}
        var h := Holder {{ head: Cell::Nil }};
        grow(h.share(), 1500);
        total += match h.head {{
            Nil => 0,
            Cons(v, _) => v,
        }};
        {keep_statement}
        round += 1;
    }}
    total
}}
"#
    )
}

#[test]
fn long_lists_build_and_drop_repeatedly_under_the_cap() {
    let source = long_list_program("", "");
    let (_f, output, limits) = run_capped(&source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped run failed: {}",
        text(&output.stderr)
    );
    assert_eq!(text(&output.stdout), "Result: i32(449700)\n");
    let (initial, maximum) = limits.unwrap();
    assert_eq!(maximum, initial + 1);
}

#[test]
fn mutation_check_keeping_long_lists_exhausts_the_capped_memory() {
    // The released lists are kept instead (a drop removed): the cap must trap.
    let source = long_list_program("var kept: List<Holder> = [];", "kept.push(h);");
    let (_f, output, _) = run_capped(&source);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        text(&output.stderr).contains("guest heap allocation failed"),
        "{}",
        text(&output.stderr)
    );
}

// ---------------------------------------------------------------------------
// H4b: built-in String and List methods see through a box

#[test]
fn builtin_string_and_list_methods_auto_deref_through_boxes() {
    single(
        include_str!("fixtures/h4_box/builtin_methods.mb"),
        0,
        // n 4, sl 6 ("héllo"), g 2, p 100, k 3, sum 10, at 2, kept 0
        24733,
        "builtin methods through a box",
    );
}

#[test]
fn builtin_methods_through_a_box_keep_the_write_rules() {
    rejects(
        include_str!("fixtures/h4_box/immutable_list.mb"),
        "TE017",
        "push() requires a mutable List local",
    );
    let temporary = make_fixture(include_str!("fixtures/h4_box/temporary_list.mb"));
    let result = temporary.run(&["check"]);
    assert!(result.status.success(), "{}", text(&result.stderr));
}

// ---------------------------------------------------------------------------
// F25 & F26: borrowed and consuming matches on enums with List<Box<Expr>> payloads

#[test]
fn borrowed_match_on_recursive_and_nonrecursive_list_payloads_runs_on_all_engines() {
    let source = r#"use alloc::Box;
use alloc::List;

type Expr [Int(i32), Call(u32, List<Box<Expr>>)]

fn eval(e: borrow Expr) -> i32 {
    match e {
        Expr::Int(v) => v,
        Expr::Call(op, args) => {
            var sum: i32 = op as i32;
            var i: u32 = 0;
            loop {
                if i == args.len() { break; }
                sum += eval(args[i].borrow());
                i += 1;
            }
            sum
        }
    }
}

type Bag [Empty, Items(List<i32>)]
type Holder { bag: Bag, bias: i32 }

fn inspect_holder(h: borrow Holder) -> i32 {
    match h.bag {
        Bag::Empty => 0,
        Bag::Items(items) => items[0] + items[1] + items.len() as i32 + h.bias,
    }
}

fn main() -> i32 {
    var inner_args: List<Box<Expr>> = [];
    inner_args.push(Box(Expr::Int(3)));
    inner_args.push(Box(Expr::Int(4)));
    var outer_args: List<Box<Expr>> = [];
    outer_args.push(Box(Expr::Call(10, inner_args)));
    outer_args.push(Box(Expr::Int(5)));
    let expr := Expr::Call(1, outer_args);

    let xs: List<i32> = [6, 7];
    let holder := Holder { bag: Bag::Items(xs), bias: 4 };
    // eval = 1 + (10 + 3 + 4) + 5 = 23
    // inspect_holder = 6 + 7 + 2 + 4 = 19
    eval(expr.borrow()) + inspect_holder(holder.borrow())
}
"#;
    let f = make_fixture(source);
    verify(&f, 0, 42, "borrowed list payload match");
    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["exec", "h4.wasm"]);
        assert!(
            exec.status.success() && exec.stderr.is_empty(),
            "wasmtime exec failed: {}",
            text(&exec.stderr)
        );
        assert_eq!(text(&exec.stdout), "Result: i32(42)\n");
    }
}

#[test]
fn consuming_match_on_recursive_enum_with_list_payload_runs_and_releases_under_cap() {
    let source = r#"use alloc::Box;
use alloc::List;

type Expr [Int(i32), Call(u32, List<Box<Expr>>)]

fn make_call(seed: i32) -> Expr {
    var inner: List<Box<Expr>> = [];
    inner.push(Box(Expr::Int(seed)));
    inner.push(Box(Expr::Int(seed + 1)));
    var outer: List<Box<Expr>> = [];
    outer.push(Box(Expr::Call(2, inner)));
    outer.push(Box(Expr::Int(3)));
    Expr::Call(4, outer)
}

fn consume_bound(e: Expr) -> i32 {
    match e {
        Expr::Int(v) => v,
        Expr::Call(op, args) => {
            var total: i32 = op as i32;
            var i: u32 = 0;
            loop {
                if i == args.len() { break; }
                total += match args[i] {
                    Expr::Int(v) => v,
                    Expr::Call(inner_op, inner_args) => {
                        inner_op as i32 + inner_args.len() as i32
                    }
                };
                i += 1;
            }
            total
        }
    }
}

fn consume_discarded(e: Expr) -> i32 {
    match e {
        Expr::Int(v) => v,
        Expr::Call(_, _) => 9,
    }
}

fn main() -> i32 {
    var i: i32 = 0;
    var total: i32 = 0;
    loop {
        if i == 1024 { break; }
        // bound: 4 + (2 + 2) + 3 = 11; discarded: 9 -> 20 per round
        total += consume_bound(make_call(i % 5)) + consume_discarded(make_call(i % 7));
        i += 1;
    }
    total
}
"#;
    let expected = 1024 * 20;
    let want = format!("Result: i32({expected})\n");
    let f = make_fixture(source);
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "source run failed: {}",
        text(&source_run.stderr)
    );
    assert_eq!(text(&source_run.stdout), want);

    let (capped_fixture, output, limits) = run_capped(source);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "capped Wasmi run failed: {}",
        text(&output.stderr)
    );
    assert_eq!(text(&output.stdout), want);
    let (initial, maximum) = limits.unwrap();
    assert_eq!(maximum, initial + 1);

    #[cfg(feature = "wasmtime")]
    {
        let exec = capped_fixture.run(&["exec", "stress.wasm"]);
        assert!(
            exec.status.success() && exec.stderr.is_empty(),
            "capped Wasmtime run failed: {}",
            text(&exec.stderr)
        );
        assert_eq!(text(&exec.stdout), want);
    }
}
