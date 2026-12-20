use super::{err, run_both, Fixture};
use std::fs;

#[test]
fn a_user_type_named_bytes_is_an_ordinary_type_and_arrays_move() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bytes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/model.mb", "pub type Bytes = u8;");
    let source = "use self::model::Bytes;
        fn consume(data: array<u8, 1>) -> u8 { data[0] }
        fn main() -> u8 {
            let value: Bytes = 42;
            let data: array<u8, 1> = [value];
            consume(data)
        }";
    f.write("src/main.mb", source);
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: u8(42)\n");

    f.write(
        "src/main.mb",
        source.replace("consume(data)", "consume(data); data[0]"),
    );
    err(f.run(&["run"]), "BE001");
}

#[test]
fn fixed_array_syntax_is_inspectable_and_read_only_arrays_are_executable() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "arrays.mb",
        "fn main() { let values: array<i32, 3> = [1, 2, 3]; values[0]; }",
    );
    let parsed = f.run(&["syntax", "arrays.mb"]);
    assert!(
        parsed.status.success(),
        "{}",
        String::from_utf8_lossy(&parsed.stderr)
    );
    let analyzed = f.run(&["analyze", "arrays.mb"]);
    assert!(
        analyzed.status.success(),
        "{}",
        String::from_utf8_lossy(&analyzed.stderr)
    );
    let owned = f.run(&["ownership", "arrays.mb"]);
    assert!(
        owned.status.success(),
        "{}",
        String::from_utf8_lossy(&owned.stderr)
    );
    // Repetition executes; repeating an owned binding is a repeated move.
    f.write("repeat.mb", "fn main() { let values := [1; 3]; }");
    let repeated = f.run(&["ownership", "repeat.mb"]);
    assert!(
        repeated.status.success(),
        "{}",
        String::from_utf8_lossy(&repeated.stderr)
    );
    f.write(
        "moved.mb",
        "fn main() { let x := [1, 2]; let values := [x; 3]; }",
    );
    assert!(err(f.run(&["ownership", "moved.mb"]), "BE001").contains("'x'"));
    f.write("nested.mb", "fn main() { let values := [[1; 2]; 3]; }");
    assert!(f.run(&["ownership", "nested.mb"]).status.success());
    // Reference-typed elements stay gated.
    f.write(
        "refs.mb",
        "fn main() { var x := 1; let values := [x.borrow()]; }",
    );
    err(f.run(&["ownership", "refs.mb"]), "TE017");
}

#[test]
fn array_mutation_repetition_and_moves_run_from_source_and_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\n[host.cli]\nentry='app::main'\n",
    );
    // The element expression runs once per slot, in order: elements are 1, 2, 3.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/repetition_evaluation_order.mb"),
    );
    assert!(out.contains("123"), "{out}");
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/mutation_and_whole_array_move.mb"),
    );
    assert!(out.contains("59"), "{out}");
    // Element writes trap out of range from both runs.
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/dynamic_write_bounds_trap.mb"),
    );
    let source = f.run(&["run"]);
    assert_eq!(source.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
    assert!(f.run(&["build", "--core"]).status.success());
    let artifact = f.run(&["run", &f.app_path()]);
    assert_eq!(artifact.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));
    // Compile-time rejections.
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [1]; a[0] = 2; 0 }",
    );
    err(f.run(&["run"]), "TE004");
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [1, 2]; let b := a; a[0] + b[0] }",
    );
    err(f.run(&["run"]), "BE001");
    f.write(
        "src/app.mb",
        "fn main() -> i32 { var a := [1]; a[1] = 2; 0 }",
    );
    err(f.run(&["run"]), "TE008");
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a: array<i64, 65537> = [0; 65537]; 0 }",
    );
    assert!(err(f.run(&["run"]), "LE900").contains("configured stack size"));
}

#[test]
fn array_programs_run_from_source_and_artifact_with_dynamic_bounds_traps() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\n[host.cli]\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [1, 2, 3]; a[0] + a[2] }",
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains('4'));
    let built = f.run(&["build", "--core"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", &f.app_path()]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(source.stdout, artifact.stdout);

    // A dynamic out-of-range index traps from both source and artifact runs.
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/dynamic_read_bounds_trap.mb"),
    );
    let source = f.run(&["run"]);
    assert_eq!(source.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
    let built = f.run(&["build", "--core"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", &f.app_path()]);
    assert_eq!(artifact.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));

    // Extracting an aggregate element into a binding is a compile-time error.
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let a := [[1, 2], [3, 4]]; let x := a[1]; 0 }",
    );
    err(f.run(&["run"]), "TE022");
}

#[test]
fn fixed_array_types_are_checked_without_enabling_execution() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "arrays.mb",
        include_str!("../fixtures/cli/arrays/fixed_types_and_nested_arrays.mb"),
    );
    let checked = f.run(&["analyze", "arrays.mb"]);
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    // Nested arrays are executable too.
    let owned = f.run(&["ownership", "arrays.mb"]);
    assert!(
        owned.status.success(),
        "{}",
        String::from_utf8_lossy(&owned.stderr)
    );
    f.write(
        "invalid.mb",
        "fn main() { let values: array<i32, 3> = [1, 2]; }",
    );
    let invalid = f.run(&["analyze", "invalid.mb"]);
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("invalid.mb:1:"));
}

#[test]
fn array_parameters_run_from_source_and_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\n[host.cli]\nentry='app::main'\n",
    );
    let sum = include_str!("../fixtures/cli/arrays/borrow_parameter_sum_helper.mb");
    let fill = include_str!("../fixtures/cli/arrays/share_parameter_fill_helper.mb");
    // A borrow parameter called twice on the same array.
    let out = run_both(
        &f,
        &format!(
            "{sum} fn main() -> i32 {{ let a := [1, 2, 3]; sum(a.borrow()) * 10 + sum(a.borrow()) }}"
        ),
    );
    assert!(out.contains("66"), "{out}");
    // The caller observes writes made through a share parameter.
    let out = run_both(
        &f,
        &format!("{fill} fn main() -> i32 {{ var a := [0; 4]; fill(a.share(), 10); a[0] + a[3] }}"),
    );
    assert!(out.contains("23"), "{out}");
    // An owned parameter moves the source and the callee sees the contents.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/owned_parameter_move.mb"),
    );
    assert!(out.contains("44"), "{out}");
    // Recursion with an array borrow parameter.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/recursive_borrow_parameter.mb"),
    );
    assert!(out.contains("118"), "{out}");

    // A dynamic out-of-range index inside the callee traps in both runs.
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/borrow_parameter_dynamic_bounds.mb"),
    );
    let source = f.run(&["run"]);
    assert_eq!(source.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
    assert!(f.run(&["build", "--core"]).status.success());
    let artifact = f.run(&["run", &f.app_path()]);
    assert_eq!(artifact.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));

    // Indexing an owned call result reads the element in source and Wasm.
    let temporary = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/result_temporary_index.mb"),
    );
    assert!(temporary.contains("1"), "{temporary}");

    // Compile-time diagnostics.
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/borrow_parameter_static_bounds.mb"),
    );
    err(f.run(&["run"]), "TE008");
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/borrow_parameter_length_mismatch.mb"),
    );
    err(f.run(&["run"]), "TE002");
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/owned_parameter_use_after_move.mb"),
    );
    err(f.run(&["run"]), "BE001");
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/borrow_parameter_write_rejected.mb"),
    );
    err(f.run(&["run"]), "TE004");
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/arrays/overlapping_share_parameters.mb"),
    );
    err(f.run(&["run"]), "BE005");
}

#[test]
fn array_results_if_values_and_nested_arrays_run_from_source_and_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\n[host.cli]\nentry='app::main'\n",
    );
    let sum = include_str!("../fixtures/cli/arrays/borrow_parameter_sum_helper.mb");
    // A repetition-built result consumed by a borrow-taking sum and an owned call.
    let out = run_both(
        &f,
        &format!(
            "{sum} fn make(v: i32) -> array<i32, 3> {{ [v + 0; 3] }} fn own(a: array<i32, 3>) -> i32 {{ a[0] + a[2] }} fn main() -> i32 {{ let a := make(4); sum(a.borrow()) * 100 + own(make(5)) }}"
        ),
    );
    assert!(out.contains("1210"), "{out}");
    // An if-value chosen dynamically and recursion returning arrays.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/conditional_and_recursive_results.mb"),
    );
    assert!(out.contains("2355"), "{out}");
    // A 3x3 matrix filled by nested loops, then traced and summed.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/nested_matrix_trace_and_sum.mb"),
    );
    assert!(out.contains("1236"), "{out}");
    // Rows by borrow/share and a whole-row replacement.
    let out = run_both(
        &f,
        &format!(
            "{sum} fn zero(a: share array<i32, 3>) {{ a[0] = 0; a[1] = 0; a[2] = 0; }} fn main() -> i32 {{ var m := [[1, 2, 3], [4, 5, 6]]; zero(m[0].share()); m[1] = [7, 8, 9]; sum(m[0].borrow()) * 100 + sum(m[1].borrow()) }}"
        ),
    );
    assert!(out.contains("24"), "{out}");
    // Evaluation order of nested assignment: index, index, right-hand side.
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/arrays/nested_assignment_evaluation_order.mb"),
    );
    assert!(out.contains("123"), "{out}");

    // Either index of a nested read traps in both runs.
    for body in [
        "let m := [[1, 2], [3, 4]]; let i := 1; m[i + 1][0] + 0",
        "let m := [[1, 2], [3, 4]]; let i := 1; m[0][i + 1] + 0",
    ] {
        f.write("src/app.mb", format!("fn main() -> i32 {{ {body} }}"));
        let source = f.run(&["run"]);
        assert_eq!(source.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
        assert!(f.run(&["build", "--core"]).status.success());
        let artifact = f.run(&["run", &f.app_path()]);
        assert_eq!(artifact.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&artifact.stderr).contains("RE007"));
    }

    // Compile-time diagnostics.
    for (source, code) in [
        (
            "fn main() -> i32 { let m := [[1, 2], [3, 4]]; let r := m[0]; 0 }",
            "TE022",
        ),
        (
            "fn main() -> i32 { let m := [[1, 2], [3, 4]]; m[0][2] + 0 }",
            "TE008",
        ),
        (
            "fn main() -> i32 { let m := [[1, 2], [3, 4]]; m[2][0] + 0 }",
            "TE008",
        ),
        (
            include_str!("../fixtures/cli/arrays/nested_write_with_live_borrow.mb"),
            "BE005",
        ),
        (
            include_str!("../fixtures/cli/arrays/result_use_after_move.mb"),
            "BE001",
        ),
        (
            include_str!("../fixtures/cli/arrays/nested_frame_size_limit.mb"),
            "LE900",
        ),
    ] {
        f.write("src/app.mb", source);
        err(f.run(&["run"]), code);
    }
}

#[test]
fn array_parameters_cross_modules_and_stay_out_of_exported_signatures() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/vec.mb",
        include_str!("../fixtures/cli/arrays/cross_module_vector_helpers.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arrays/cross_module_parameter_main.mb"),
    );
    assert!(f.run(&["analyze-project"]).status.success());
    assert!(f.run(&["ownership-project"]).status.success());
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains("70"));
    assert!(f.run(&["build", "--core"]).status.success());
    let artifact = f.run(&["run", &f.app_path()]);
    assert_eq!(source.stdout, artifact.stdout);

    // Mismatched array types across a module boundary are type errors.
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arrays/cross_module_length_mismatch.mb"),
    );
    err(f.run(&["run"]), "TE002");

    // Owned and borrowed fixed arrays are package signatures.
    f.write("src/main.mb", "fn main() -> i32 { 0 }\n");
    f.write(
        "project.toml",
        "[package]\nname='arrays'\n[host.cli]\nentry='main::main'\n[exports]\nfirst='vec::first'\n",
    );
    let build = f.run(&["build", "--core", "--lib", "--output", "arrays.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("arrays.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes).unwrap();
    assert!(matches!(
        interface.exports[0].signature.parameters[0].ty,
        memobits_package_abi::ValueType::Array { length: 3, .. }
    ));
    f.write(
        "project.toml",
        "[package]\nname='arrays'\n[host.cli]\nentry='main::main'\n[exports]\ntotal='vec::total'\n",
    );
    let build = f.run(&["build", "--core", "--lib", "--output", "borrowed.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("borrowed.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes).unwrap();
    assert_eq!(
        interface.exports[0].signature.parameters[0].access,
        memobits_package_abi::ParameterAccess::Borrow
    );
    f.write("src/main.mb", "fn main(a: array<i32, 2>) -> i32 { 0 }\n");
    err(f.run(&["run"]), "LE900");
}
