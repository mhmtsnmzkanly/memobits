use super::{err, Fixture};

#[test]
fn tuple_element_order_is_checked_by_type() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "tuple.mb",
        "fn need(pair: (i32, bool)) {} fn main() { need((true, 1)); }",
    );
    err(f.run(&["analyze", "tuple.mb"]), "TE002");
}

#[test]
fn tuple_labels_are_occurrence_local_independently_of_function_order() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-label-scope'\n[host.cli]\nentry='main::main'\n",
    );
    for (index, source) in [
        include_str!(
            "../fixtures/cli/remaining/tuple_labels_are_occurrence_local_independently_of_function_order/case_01.mb"
        ),
        include_str!(
            "../fixtures/cli/remaining/tuple_labels_are_occurrence_local_independently_of_function_order/case_02.mb"
        ),
    ]
    .into_iter()
    .enumerate()
    {
        f.write("src/main.mb", source);
        let output = f.run(&["run"]);
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"Result: i32(42)\n");

        let artifact = format!("tuple-label-scope-{index}.wasm");
        let build = f.run(&["build", "--core", "--output", &artifact]);
        assert!(build.status.success(), "{build:?}");
        let wasm = f.run(&["run", &artifact]);
        assert!(wasm.status.success(), "{wasm:?}");
        assert_eq!(wasm.stdout, output.stdout);
    }
}

#[test]
fn user_type_named_tuple_marker_does_not_collide_with_synthetic_tuple_identity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-name-collision'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "type __Tuple { value: i32 } fn main() -> i32 { let value := __Tuple { value: 42 }; value.value }");
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
}

#[test]
fn tuple_reference_elements_are_gated_before_ir_validation() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "references.mb",
        "fn main() -> i32 { var value := 1; let view := value.borrow(); let pair := (view,); 0 }",
    );
    let message = err(f.run(&["analyze", "references.mb"]), "TE017");
    assert!(
        message.contains("tuple elements cannot contain direct or nested references"),
        "{message}"
    );
}

#[test]
fn tuple_nested_option_reference_is_gated_before_owner_can_escape() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "option-reference.mb",
        include_str!(
            "../fixtures/cli/remaining/tuple_nested_option_reference_is_gated_before_owner_can_escape/case_01.mb"
        ),
    );
    let message = err(f.run(&["analyze", "option-reference.mb"]), "TE017");
    assert!(
        message.contains("reference type arguments require embedded-loan tracking")
            || message.contains("tuple elements cannot contain direct or nested references")
            || message.contains("tuple types cannot contain direct or nested references"),
        "{message}"
    );
}

#[test]
fn tuples_preserve_order_across_internal_arguments_results_and_projections() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuples'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/tuples_preserve_order_across_internal_arguments_results_and_projections/case_01.mb"
        ),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "tuples.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuples.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn tuples_own_string_elements_locally_and_release_them() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-owners'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn main() -> i32 { let pair := (\"xy\", 40 as u32); (pair.0.len() + pair.1) as i32 }",
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "tuple-owners.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-owners.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn tuple_destructuring_moves_owned_elements_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-destructure'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/tuples/owned_destructure.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(84)\n");
    let build = f.run(&["build", "--core", "--output", "tuple-destructure.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-destructure.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn scalar_tuple_destructuring_runs_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-destructure-scalars'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/scalar_tuple_destructuring_runs/case_01.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "tuple-destructure-scalars.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-destructure-scalars.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn nested_tuple_patterns_and_string_wildcards_transfer_cleanup_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-pattern-ownership'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/tuples/nested_wildcards.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "tuple-pattern-ownership.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-pattern-ownership.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn nested_string_tuple_patterns_cover_final_binding_and_all_wildcards_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-pattern-final-and-discard'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/tuples/final_binding.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "tuple-pattern-final-and-discard.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-pattern-final-and-discard.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn owned_string_tuples_move_through_internal_calls_and_returns() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-owner-transport'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/tuples/owned_transport.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "tuple-owner-transport.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-owner-transport.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn owned_string_tuple_transport_rejects_use_after_move_and_package_tuples() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "move.mb",
        include_str!(
            "../fixtures/cli/remaining/owned_string_tuple_transport_rejects_use_after_move_and_nominal_structs/case_01.mb"
        ),
    );
    let moved = err(f.run(&["ownership", "move.mb"]), "BE001");
    assert!(moved.contains("pair"), "{moved}");
    f.write("project.toml", "[package]\nname='nominal-owner-gate'\n[host.cli]\nentry='main::main'\n[exports]\nforward='main::forward'\n");
    f.write("src/main.mb", "pub type Box { pub text: string } pub fn forward(value: Box) -> Box { value } fn main() {}");
    let nominal = f.run(&["build", "--core", "--lib", "--output", "record.wasm"]);
    assert!(nominal.status.success(), "{nominal:?}");
    let wasm = std::fs::read(f.0.join("record.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&wasm).unwrap();
    assert_eq!(interface.types[0].name, "Box");

    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/owned_string_tuple_transport_rejects_use_after_move_and_nominal_structs/case_02.mb"
        ),
    );
    let nominal_nested = err(f.run(&["build", "--core", "--lib"]), "LE900");
    // Tuple-shaped internal values do not yet have a stable package identity.
    assert!(
        nominal_nested.contains("exported signatures cannot take structs or struct references"),
        "{nominal_nested}"
    );
}

#[test]
fn later_argument_early_return_cleans_staged_owned_tuple() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-owner-early-argument'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/tuples/early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "tuple-owner-early-argument.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-owner-early-argument.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn tuples_nest_in_struct_fields_and_enum_payloads() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='nested-tuples'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/tuples/nested_payloads.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "nested-tuples.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "nested-tuples.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn labeled_tuple_initializer_reorders_written_values_to_local_alias_slots() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='tuple-labels'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/labeled_tuple_initializer_reorders_written_values_to_local_alias_slots/case_01.mb"
        ),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "tuple-labels.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "tuple-labels.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn nested_tuple_identity_ignores_occurrence_local_labels_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='nested-tuple-labels'\n[host.cli]\nentry='main::main'\n",
    );
    for (index, source_text) in [
        include_str!(
            "../fixtures/cli/remaining/nested_tuple_identity_ignores_occurrence_local_labels/case_01.mb"
        ),
        include_str!(
            "../fixtures/cli/remaining/nested_tuple_identity_ignores_occurrence_local_labels/case_02.mb"
        ),
    ]
    .into_iter()
    .enumerate()
    {
        f.write("src/main.mb", source_text);
        let source = f.run(&["run"]);
        assert!(source.status.success(), "{source:?}");
        assert_eq!(source.stdout, b"Result: i32(42)\n");
        let artifact = format!("nested-tuple-labels-{index}.wasm");
        let build = f.run(&["build", "--core", "--output", &artifact]);
        assert!(build.status.success(), "{build:?}");
        let wasm = f.run(&["run", &artifact]);
        assert!(wasm.status.success(), "{wasm:?}");
        assert_eq!(wasm.stdout, source.stdout);
    }

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/tuples/occurrence_labels.mb"),
    );
    let output = f.run(&["analyze", "src/main.mb"]);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("TE002"),
        "{output:?}"
    );
}

#[test]
fn labeled_tuple_malformed_forms_are_rejected() {
    let f = Fixture::new("memobits-cli");
    for (source, expected) in [
        (
            "fn take(pair: (left: i32, right: i32)) {} fn main() { take((left: 1, 2)); }",
            "TE002",
        ),
        (
            "fn take(pair: (left: i32, right: i32)) {} fn main() { take((left: 1, left: 2)); }",
            "TE002",
        ),
        (
            "fn take(pair: (left: i32, right: i32)) {} fn main() { take((first: 1, second: 2)); }",
            "TE002",
        ),
        (
            "fn take(pair: (left: i32, left: bool)) {} fn main() -> i32 { 42 }",
            "TE002",
        ),
        (
            "fn main() { let pair := (left: 1, left: 2); }",
            "duplicate tuple initializer label 'left'",
        ),
        (
            "fn main() { let pair := (left: 1, 2); }",
            "all labeled or all positional",
        ),
        (
            "fn main() { let pair := ((left: 1, left: 2), 0); }",
            "duplicate tuple initializer label 'left'",
        ),
    ] {
        f.write("labels.mb", source);
        let message = err(f.run(&["analyze", "labels.mb"]), "TE002");
        assert!(message.contains(expected), "{message}");
    }
}
