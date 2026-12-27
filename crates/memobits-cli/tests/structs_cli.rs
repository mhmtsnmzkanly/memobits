//! End-to-end struct programs (package A2): source runs, built artifacts and
//! the diagnostics users see for ownership, loans, mutability and exports.

#[path = "common/basic_app.rs"]
mod basic_app_support;
mod common;

use basic_app_support::basic_app_fixture;
use common::Fixture;

fn make_fixture() -> Fixture {
    basic_app_fixture("memobits-structs-cli", "structs")
}

#[test]
fn a_share_parameter_mutates_the_caller_and_a_borrow_parameter_reads_it() {
    let f = make_fixture();
    assert_eq!(
        f.result(include_str!("fixtures/structs_cli/share_read.mb")),
        "Result: i32(92)"
    );
}

#[test]
fn owned_parameters_move_the_caller_value() {
    let f = make_fixture();
    assert_eq!(
        f.result(
            "type P { x: i32, y: i32 }\n\
             fn consume(var p: P) -> i32 { p.x = p.x + 100; p.x + p.y }\n\
             fn main() -> i32 { let p := P { x: 1, y: 2 }; consume(p) }"
        ),
        "Result: i32(103)"
    );
    let message = f.error(
        "type P { x: i32, y: i32 }\n\
         fn consume(p: P) -> i32 { p.x + 0 }\n\
         fn main() -> i32 { let p := P { x: 1, y: 2 }; let a := consume(p); a + p.y }",
        "BE001",
    );
    assert!(message.contains("app.mb:3:"), "{message}");
}

#[test]
fn a_constructor_function_feeds_a_borrow_taking_function() {
    let f = make_fixture();
    assert_eq!(
        f.result(include_str!("fixtures/structs_cli/rect_return.mb")),
        "Result: i32(107)"
    );
}

#[test]
fn struct_valued_if_and_recursion_accumulating_in_a_struct() {
    let f = make_fixture();
    assert_eq!(
        f.result(
            "type P { x: i32, y: i32 }\n\
             fn pick(c: bool) -> P { if c { P { x: 1, y: 2 } } else { P { x: 3, y: 4 } } }\n\
             fn main() -> i32 { let a := pick(true); let b := pick(false); a.x * 1000 + a.y * 100 + b.x * 10 + b.y }"
        ),
        "Result: i32(1234)"
    );
    assert_eq!(
        f.result(
            "type Acc { sum: i64, count: u32 }\n\
             fn walk(a: Acc, n: i64) -> Acc {\n\
                 if n == 0 { a } else { walk(Acc { sum: a.sum + n, count: a.count + 1 }, n - 1) }\n\
             }\n\
             fn main() -> i64 { let r := walk(Acc { sum: 0, count: 0 }, 100); r.sum }"
        ),
        "Result: i64(5050)"
    );
}

#[test]
fn mixed_width_fields_through_parameters_and_results() {
    let f = make_fixture();
    assert_eq!(
        f.result(
            "type M { a: u8, b: i64, c: f32, d: bool }\n\
             fn make() -> M { M { a: 200, b: -9, c: 2.5, d: true } }\n\
             fn flip(m: share M) { m.a = 100; m.b *= 3; m.c += 1.0; m.d = false; }\n\
             fn relay(m: M) -> M { m }\n\
             fn main() -> i64 { var m := relay(make()); flip(m.share()); if m.d { 0 } else { m.b } }"
        ),
        "Result: i64(-27)"
    );
}

#[test]
fn field_write_while_borrowed_is_be005_and_let_field_write_is_te004() {
    let f = make_fixture();
    f.error(
        "type P { x: i32 }\n\
         fn main() -> i32 { var p := P { x: 1 }; let r := p.borrow(); p.x = 2; r.x + 0 }",
        "BE005",
    );
    f.error(
        "type P { x: i32 }\n\
         fn two(a: share P, b: share P) {}\n\
         fn main() { var p := P { x: 1 }; two(p.share(), p.share()); }",
        "BE005",
    );
    let message = f.error(
        "type P { x: i32 }\n\
         fn main() -> i32 { let p := P { x: 1 }; p.x = 2; p.x + 0 }",
        "TE004",
    );
    assert!(message.contains("declare it with var"), "{message}");
    f.error(
        "type P { x: i32 }\n\
         fn f(p: borrow P) { p.x = 2; }\n\
         fn main() {}",
        "TE004",
    );
}

#[test]
fn a_right_hand_side_that_mutates_the_struct_runs_before_the_write() {
    let f = make_fixture();
    // `p.x = bump(p.share())`: the share ends with the call, then the store lands.
    assert_eq!(
        f.result(
            "type P { x: i32, y: i32 }\n\
             fn bump(p: share P) -> i32 { p.x += 10; p.y += 1; 5 }\n\
             fn main() -> i32 { var p := P { x: 1, y: 100 }; p.x = bump(p.share()); p.x * 1000 + p.y }"
        ),
        "Result: i32(5101)"
    );
}

#[test]
fn private_field_writes_are_rejected_across_modules() {
    let f = make_fixture();
    f.write(
        "src/geom.mb",
        "pub type Cell { pub open: i32, secret: i32 }\n\
         pub fn cell() -> Cell { Cell { open: 1, secret: 2 } }\n",
    );
    let message = f.error(
        "use geom::cell;\n\
         fn main() -> i32 { var c := cell(); c.open = 3; c.secret = 4; c.open + 0 }",
        "TE025",
    );
    assert!(message.contains("'secret'"), "{message}");
    assert_eq!(
        f.result(
            "use geom::cell;\n\
             fn main() -> i32 { var c := cell(); c.open = 3; c.open + 0 }"
        ),
        "Result: i32(3)"
    );
}

#[test]
fn local_struct_entries_stay_gated_and_package_structs_are_exportable() {
    let f = make_fixture();
    for source in [
        "type P { x: i32 } fn main(p: P) -> i32 { 0 }",
        "type P { x: i32 } fn main(p: borrow P) -> i32 { 0 }",
        "type P { x: i32 } fn main(p: share P) -> i32 { 0 }",
        "type P { x: i32 } fn main() -> P { P { x: 1 } }",
    ] {
        let message = f.error(source, "LE900");
        assert!(message.contains("structs"), "{source}: {message}");
    }
    f.write(
        "project.toml",
        "[package]\nname='structs'\n[host.cli]\nentry='app::main'\n[exports]\nmake='app::make'\n",
    );
    f.write(
        "src/app.mb",
        "pub type P { x: i32 } pub fn make() -> P { P { x: 1 } } fn main() -> i32 { 0 }",
    );
    let output = f.run(&["build", "--core", "--lib"]);
    assert!(output.status.success(), "{output:?}");
}

#[test]
fn package_record_exports_reject_private_core_collections() {
    let f = make_fixture();
    f.write(
        "project.toml",
        "[package]\nname='structs'\n[exports]\nmake='app::make'\n",
    );
    for (ty, init) in [
        ("List<u32>", "[]"),
        ("IntMap<i32>", "IntMap::new()"),
        ("Queue<u32>", "Queue::new()"),
    ] {
        f.write(
            "src/app.mb",
            format!(
                "pub type Holder {{ pub items: {ty} }}\n\
                 pub fn make() -> Holder {{ Holder {{ items: {init} }} }}\n"
            ),
        );
        let output = f.run(&["build", "--lib", "--core"]);
        if ty == "List<u32>" {
            assert!(output.status.success(), "{ty}: {output:?}");
        } else {
            assert!(!output.status.success(), "{ty}: {output:?}");
            let message = String::from_utf8_lossy(&output.stderr);
            assert!(message.contains("LE900"), "{ty}: {message}");
            assert!(message.contains("Holder.items"), "{ty}: {message}");
            assert!(!message.contains("$core_collections"), "{ty}: {message}");
        }
    }
}

#[test]
fn still_gated_struct_forms_have_clear_diagnostics() {
    let f = make_fixture();
    for (source, code, text) in [
        (
            "type P { x: i32 } fn main() -> i32 { var p := P { x: 1 }; let r := p.x.share(); 0 }",
            "TE017",
            "struct field",
        ),
        (
            "type P { x: i32 } fn main() -> i32 { let p := P { x: 1 }; let q := p.copy(); 0 }",
            "TE017",
            "copy is currently available only for primitive values",
        ),
        (
            "type P { x: i32 } fn main() -> i32 { let a := [P { x: 1 }; 2]; let r := a[0].x.share(); 0 }",
            "TE017",
            "struct fields",
        ),
    ] {
        let message = f.error(source, code);
        assert!(message.contains(text), "{source}: {message}");
    }
}

#[test]
fn scalar_field_of_a_temporary_struct_runs_in_both_engines() {
    let f = make_fixture();
    assert_eq!(
        f.result("type P { x: i32 } fn make() -> P { P { x: 1 } } fn main() -> i32 { make().x }"),
        "Result: i32(1)"
    );
}

#[test]
fn core_row_lists_reject_private_fields_and_private_collections() {
    let f = make_fixture();
    f.write(
        "project.toml",
        "[package]\nname='structs'\n[exports]\nforward='app::forward'\n",
    );
    for (field, component) in [
        ("value: i32", false),
        ("pub values: Queue<u32>", false),
        ("value: i32", true),
    ] {
        f.write(
            "src/app.mb",
            format!(
                "pub type Row {{ {field} }}\n\
                 pub fn forward(rows: List<Row>) -> List<Row> {{ rows }}\n"
            ),
        );
        let output = if component {
            f.run(&["build", "--lib"])
        } else {
            f.run(&["build", "--lib", "--core"])
        };
        let message = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{field}: {output:?}");
        assert!(
            message.contains("List") || message.contains("list"),
            "{field}: {message}"
        );
    }
}

#[test]
fn opaque_session_owners_cannot_enter_package_graphs() {
    let f = make_fixture();
    f.write(
        "project.toml",
        include_str!("../../../benchmarks/port-session/project.toml"),
    );
    f.write(
        "src/main.mb",
        include_str!("../../../benchmarks/port-session/src/main.mb"),
    );
    for args in [
        &["build", "--session"][..],
        &["build", "--lib", "--session"],
        &["build", "--core", "--session"],
        &["build", "--lib", "--core"],
    ] {
        let out = f.run(args);
        assert!(!out.status.success(), "{args:?}: {out:?}");
    }
    let out = f.run(&[
        "build",
        "--lib",
        "--core",
        "--session",
        "--strip",
        "--output",
        "port.wasm",
    ]);
    assert!(out.status.success(), "{out:?}");
    let bytes = std::fs::read(f.0.join("port.wasm")).unwrap();
    assert!(memobits_package_abi::PackageInterface::from_wasm(&bytes).is_err());
    let mut found = false;
    for part in wasmparser::Parser::new(0).parse_all(&bytes) {
        if let wasmparser::Payload::CustomSection(section) = part.unwrap() {
            if section.name() == "memobits.session.interface" {
                let metadata = std::str::from_utf8(section.data()).unwrap();
                assert!(!metadata.contains("$core_collections"));
                assert!(!metadata.contains("fields"));
                assert!(metadata.contains("owner"));
                found = true;
            }
        }
    }
    assert!(found);
}
