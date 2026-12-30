//! Internal transport, allocation and lifetime tests. The only entry result
//! is a scalar, so none of these cases relies on a new host ABI.
mod common;
use common::Fixture;

fn app(fixed: bool) -> Fixture {
    let f = Fixture::new("memobits-owner-composition");
    let policy = if fixed {
        "allocator='fixed'\nfixed_heap_pages=1"
    } else {
        "allocator='growable'"
    };
    f.write(
        "project.toml",
        format!("[package]\nname='dispatch'\n[host.cli]\nentry='main::main'\n{policy}\n"),
    );
    f
}

fn run(f: &Fixture, args: &[&str]) -> Vec<u8> {
    let output = f.run(args);
    assert!(output.status.success(), "{args:?}: {output:?}");
    output.stdout
}

fn compare(source: &str, fixed: bool) {
    let f = app(fixed);
    f.write("src/main.mb", source);
    let expected = b"Result: i32(42)\n";
    assert_eq!(run(&f, &["run"]), expected);
    run(&f, &["build", "--core", "--output", "app.wasm"]);
    if fixed {
        let bytes = std::fs::read(f.0.join("app.wasm")).unwrap();
        let mut memories = 0;
        for payload in wasmparser::Parser::new(0).parse_all(&bytes) {
            if let wasmparser::Payload::MemorySection(section) = payload.unwrap() {
                for memory in section {
                    let memory = memory.unwrap();
                    assert_eq!(memory.maximum, Some(memory.initial));
                    memories += 1;
                }
            }
        }
        assert_eq!(memories, 1);
    }
    assert_eq!(run(&f, &["run", "app.wasm"]), expected);
    #[cfg(feature = "wasmtime")]
    {
        assert_eq!(
            run(&f, &["run", "--engine", "wasmtime", "app.wasm"]),
            expected
        );
        run(&f, &["build", "--output", "component.wasm"]);
        assert_eq!(run(&f, &["run", "component.wasm"]), expected);
    }
}

#[test]
fn generic_dispatch_round_trips_on_both_allocators() {
    for fixed in [true, false] {
        compare(
            include_str!("fixtures/owner_composition/dispatch.mb"),
            fixed,
        );
    }
}

#[test]
fn refused_growth_keeps_a_mixed_record_and_its_original_collection_live() {
    compare(include_str!("fixtures/owner_composition/refusal.mb"), true);
}

#[test]
fn mutable_owned_parameters_and_loaned_destinations_handle_replacement() {
    compare(
        include_str!("fixtures/owner_composition/reassignment.mb"),
        true,
    );
}

#[test]
fn propagated_payloads_and_method_results_transfer_into_owned_slots() {
    compare(include_str!("fixtures/owner_composition/payloads.mb"), true);
}

#[test]
fn partially_constructed_records_and_arrays_release_on_both_error_paths() {
    compare(include_str!("fixtures/owner_composition/exits.mb"), true);
}

#[test]
fn owned_task_drops_before_poll_while_pending_and_after_completion() {
    compare(include_str!("fixtures/owner_composition/task.mb"), true);
}

#[test]
fn owning_argument_temporaries_survive_evaluation_and_release_on_early_exit() {
    compare(
        include_str!("fixtures/owner_composition/arguments.mb"),
        true,
    );
}

// Each layer is applied independently to a freshly allocated String. The
// return, forwarded argument, read and drop all exercise the resulting type.
fn program(layers: [char; 3]) -> String {
    let mut defs = String::new();
    let mut ty = String::from("string");
    let mut expr = String::from(r#""x".concat("y")"#);
    let mut path = String::new();
    for (i, layer) in layers.into_iter().enumerate() {
        match layer {
            'R' => {
                defs += &format!("type R{i} {{ side: array<i32, 2>, data: {ty} }}\n");
                ty = format!("R{i}");
                expr = format!("R{i} {{ side: [0, 1], data: {expr} }}");
                path.insert_str(0, ".data");
            }
            'T' => {
                ty = format!("({ty}, string)");
                expr = format!(r#"({expr}, "foo".concat("bar"))"#);
                path.insert_str(0, ".0");
            }
            'B' => {
                ty = format!("Box<{ty}>");
                expr = format!("Box({expr})");
            }
            'A' | 'L' => {
                ty = if layer == 'L' {
                    format!("List<{ty}>")
                } else {
                    format!("array<{ty}, 1>")
                };
                expr = format!("[{expr}]");
                path.insert_str(0, "[0]");
            }
            _ => unreachable!(),
        }
    }
    format!(
        "{defs}fn make() -> {ty} {{ let v: {ty} = {expr}; v }}
fn take(v: {ty}) -> {ty} {{ v }}
fn main() -> i32 {{
    loop i in 0..768 {{
        let x := take(make());
        assert(x{path}.len() == 2);
    }}
    42
}}"
    )
}

#[test]
fn every_three_layer_composition_moves_reads_and_drops_in_one_heap_page() {
    let f = app(true);
    const LAYERS: [char; 5] = ['A', 'R', 'B', 'T', 'L'];
    for a in LAYERS {
        for b in LAYERS {
            for c in LAYERS {
                let source = program([a, b, c]);
                f.write("src/main.mb", &source);
                let output = f.run(&["run"]);
                assert!(output.status.success(), "{source}\n{output:?}");
                assert_eq!(output.stdout, b"Result: i32(42)\n", "{source}");
            }
        }
    }
}

#[test]
fn aggregate_transfer_never_authorizes_partial_moves_or_conflicting_loans() {
    let f = app(true);
    for (body, code) in [
        ("let y := x; x.n.len();", "BE001"),
        ("take(x.n);", "TE022"),
        ("take({ x.n });", "TE022"),
        ("take(if true { x.n } else { [] });", "TE022"),
        ("let first := x.pair.0;", "TE022"),
        ("let t := (x.pair.0, 1);", "TE022"),
        ("let t: (string, u32) = (x.pair.0, 1);", "TE022"),
        ("let (_, _) := x.pair;", "TE022"),
        ("let a := x.borrow(); take(a.n);", "TE022"),
        ("let a := x.borrow(); x.n.push(4); a.n.len();", "BE005"),
        (
            "let m := x.n[0].borrow(); x.n.push(7); assert(m == 1);",
            "BE005",
        ),
        ("let v := x.borrow(); v.n.push(5);", "TE017"),
        (
            "let a := x.share(); let b := x.share(); a.n.len(); b.n.len();",
            "BE005",
        ),
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"type State {{ n: List<u32>, head: array<u32, 2>, pair: (string, string) }}
fn take(items: List<u32>) {{}}
fn main() {{
    var x := State {{ n: [1], head: [0, 0], pair: ("a".concat("b"), "c") }};
    {body}
}}"#
            ),
        );
        let output = f.run(&["build", "--core", "--output", "denied.wasm"]);
        assert_eq!(output.status.code(), Some(1), "{body}: {output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(code),
            "{body}: {output:?}"
        );
        assert!(!f.0.join("denied.wasm").exists());
    }
}

#[test]
fn map_take_and_replacement_keep_distinct_nested_owners_after_failed_updates() {
    for fixed in [true, false] {
        compare(
            include_str!("fixtures/owner_composition/map_updates.mb"),
            fixed,
        );
    }
}
