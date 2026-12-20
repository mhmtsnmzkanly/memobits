//! D1: nested generic type arguments inside generic nominal method bodies and
//! signatures (`Pair<Wrap<T>>`, `Wrap<Pair<T>>`), and the specialization limit
//! for unbounded polymorphic recursion.

// This suite always uses the bounded runner instead of Fixture::run.
#[allow(dead_code)]
mod common;
#[path = "common/timeout.rs"]
mod timeout_support;

use common::Fixture;
use std::{process::Command, time::Duration};
use timeout_support::run_with_timeout;

struct Finished {
    success: bool,
    stdout: String,
    stderr: String,
}

fn make_fixture() -> Fixture {
    let fixture = Fixture::new("memobits-d1-nested");
    fixture.write(
        "project.toml",
        "[package]\nname='d1-nested'\n[host.cli]\nentry='main::main'\n",
    );
    fixture
}

fn run(fixture: &Fixture, args: &[&str]) -> Finished {
    let output = run_with_timeout(
        Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&fixture.0)
            .args(args),
        Duration::from_secs(60),
        Duration::from_millis(20),
        &format!("`mb {}` did not finish within 60 seconds", args.join(" ")),
    );
    Finished {
        success: output.status.success(),
        stdout: String::from_utf8(output.stdout).unwrap(),
        stderr: String::from_utf8(output.stderr).unwrap(),
    }
}

fn both(fixture: &Fixture, expected: &str) {
    let source = run(fixture, &["run"]);
    assert!(source.success, "source: {}", source.stderr);
    assert_eq!(source.stdout, expected);
    let build = run(fixture, &["build", "--core", "--output", "out.wasm"]);
    assert!(build.success, "build: {}", build.stderr);
    let wasm = run(fixture, &["run", "out.wasm"]);
    assert!(wasm.success, "wasm: {}", wasm.stderr);
    assert!(wasm.stderr.is_empty(), "wasm stderr: {}", wasm.stderr);
    assert_eq!(wasm.stdout, source.stdout);
}

const SHAPES: &str = include_str!("fixtures/d1_nested_generics/public_shapes.mb");

#[test]
fn bounded_nested_type_arguments_run_for_several_receivers_in_one_module() {
    let f = make_fixture();
    f.write(
        "src/main.mb",
        format!(
            "{SHAPES}
            fn main() -> i32 {{
                let a := Wrap<i32> {{ value: 20 }};
                let b := Wrap<u32> {{ value: 2 }};
                let t := a.twin();
                let q := b.pairup();
                let s1 := Slot<Packet<1>> {{ n: 5 }};
                let s3 := Slot<Packet<3>> {{ n: 7 }};
                let d1 := s1.duo();
                let d3 := s3.duo();
                let n1 := s1.nested();
                let n3 := s3.nested();
                a.total() + t.second.value + q.value.second as i32 + b.deep() as i32
                    + d1.a + d3.b + n1.n + n3.n - 27
            }}"
        ),
    );
    both(&f, "Result: i32(42)\n");
}

#[test]
fn bounded_nested_type_arguments_cross_a_public_direct_import() {
    let f = make_fixture();
    f.write("src/shapes.mb", SHAPES);
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_nested_generics/direct_import.mb"),
    );
    both(&f, "Result: i32(42)\n");

    // Without the direct module import the methods stay inactive.
    f.write(
        "src/main.mb",
        "use shapes::Wrap;
         fn main() -> i32 { let a := Wrap<i32> { value: 20 }; let t := a.twin(); t.first.value }",
    );
    let output = run(&f, &["analyze-project"]);
    assert!(!output.success, "{}", output.stdout);
    assert!(output.stderr.contains("TE024"), "{}", output.stderr);
}

#[test]
fn unbounded_polymorphic_recursion_hits_the_specialization_limit() {
    let f = make_fixture();
    // Phantom parameter: every level instantiates a deeper `Wrap<Wrap<..>>`.
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_nested_generics/phantom_recursion.mb"),
    );
    for args in [
        &["analyze-project"][..],
        &["run"][..],
        &["build", "--core"][..],
    ] {
        let output = run(&f, args);
        assert!(!output.success, "{args:?}: {}", output.stdout);
        assert!(
            output.stderr.contains("TE007"),
            "{args:?}: {}",
            output.stderr
        );
        assert!(
            output.stderr.contains(
                "generic method specialization limit exceeded (maximum 256 distinct methods)"
            ),
            "{args:?}: {}",
            output.stderr
        );
    }

    // The same recursion through an owned field that really nests the value.
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_nested_generics/owned_recursion.mb"),
    );
    let output = run(&f, &["analyze-project"]);
    assert!(!output.success, "{}", output.stdout);
    assert!(
        output.stderr.contains(
            "generic method specialization limit exceeded (maximum 256 distinct methods)"
        ),
        "{}",
        output.stderr
    );
}
