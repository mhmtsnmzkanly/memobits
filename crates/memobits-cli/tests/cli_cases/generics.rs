use super::{err, Fixture};

#[test]
fn generic_nominal_structs_specialize_types_and_const_lengths_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-structs'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/nominal/struct_const_lengths.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "generic-structs.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-structs.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn generic_nominal_structs_reject_mismatched_and_missing_arguments() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-errors'\n[host.cli]\nentry='main::main'\n",
    );
    for (source, message) in [
        (
            include_str!(
                "../fixtures/cli/remaining/generic_nominal_structs_reject_mismatched_and_missing_arguments/case_01.mb"
            ),
            "expected Box<i32>, found Box<u32>",
        ),
        (
            "type Box<T> { value: T } fn main() -> i32 { let boxed := Box { value: 1 }; boxed.value }",
            "requires 1 generic arguments",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["run"]), "TE002");
        assert!(diagnostic.contains(message), "{diagnostic}");
    }
}

#[test]
fn generic_nominal_enums_construct_and_match_contextual_instances() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-enums'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/nominal/enum_contextual_instances.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "generic-enums.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-enums.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn generic_nominal_enums_substitute_const_array_payloads_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-enum-arrays'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/nominal/enum_const_payload.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(43)\n");
    let build = f.run(&["build", "--core", "--output", "generic-enum-arrays.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-enum-arrays.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn generic_nominal_enum_constructors_reject_invalid_origins_and_payloads() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-enum-errors'\n[host.cli]\nentry='main::main'\n",
    );
    for (source, code, message) in [
        (
            include_str!(
                "../fixtures/cli/remaining/generic_nominal_enum_constructors_reject_invalid_origins_and_payloads/case_01.mb"
            ),
            "TE009",
            "unresolved or unsupported qualified function 'Other::Data'",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/generic_nominal_enum_constructors_reject_invalid_origins_and_payloads/case_02.mb"
            ),
            "TE002",
            "expected array<u8, 2>, found array<u8, 1>",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/generic_nominal_enum_constructors_reject_invalid_origins_and_payloads/case_03.mb"
            ),
            "TE010",
            "variant 'Packet<1>::Data' expects 1 argument(s), found 0",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/generic_nominal_enum_constructors_reject_invalid_origins_and_payloads/case_04.mb"
            ),
            "NE004",
            "unknown variant 'Packet::Missing'",
        ),
    ] {
        f.write("src/main.mb", source);
        let output = f.run(&["run"]);
        assert!(!output.status.success(), "unexpected acceptance: {source}");
        let diagnostic = String::from_utf8(output.stderr).unwrap();
        assert!(diagnostic.contains(code), "{source}: {diagnostic}");
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

#[test]
fn generic_functions_specialize_semantic_types_nested_and_recursive_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-function'
[host.cli]
entry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/specialize_recursive.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(
        String::from_utf8(source.stdout).unwrap(),
        "Result: i32(42)\n"
    );
    assert!(f
        .run(&[
            "build",
            "--core",
            "--output",
            "memobits-generic-identity.wasm"
        ])
        .status
        .success());
    assert_eq!(
        String::from_utf8(f.run(&["run", "memobits-generic-identity.wasm"]).stdout).unwrap(),
        "Result: i32(42)\n"
    );
}

#[test]
fn generic_functions_forward_array_type_and_const_arguments_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-array-function'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/forward_const_array.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "memobits-generic-array-function.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "memobits-generic-array-function.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn generic_functions_forward_caller_selected_interface_evidence() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-interface-evidence'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/forward_evidence.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "memobits-generic-interface-evidence.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "memobits-generic-interface-evidence.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn generic_interface_evidence_specializations_keep_caller_selections_distinct() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-interface-specializations'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/model.mb",
        include_str!("../fixtures/cli/generic_functions/evidence/model.mb"),
    );
    f.write(
        "src/common.mb",
        include_str!("../fixtures/cli/generic_functions/evidence/common.mb"),
    );
    f.write(
        "src/left.mb",
        include_str!("../fixtures/cli/generic_functions/evidence/left.mb"),
    );
    f.write(
        "src/right.mb",
        include_str!("../fixtures/cli/generic_functions/evidence/right.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/evidence/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "memobits-generic-interface-specializations.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "memobits-generic-interface-specializations.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn generic_interface_evidence_rejects_missing_and_ambiguous_candidates() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-interface-evidence-errors'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/evidence_missing.mb"),
    );
    let missing = err(f.run(&["run"]), "TE007");
    assert!(missing.contains("no visible implementation"), "{missing}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/evidence_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["run"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous generic evidence"),
        "{ambiguous}"
    );
}

#[test]
fn generic_array_call_checks_written_order_and_keeps_ownership_diagnostics() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-array-order'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/array_written_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "memobits-generic-array-order.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "memobits-generic-array-order.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/consume_then_infer.mb"),
    );
    let diagnostic = err(f.run(&["run"]), "BE001");
    assert!(diagnostic.contains("text"), "{diagnostic}");
}

#[test]
fn generic_inference_suppresses_followup_error_for_invalid_inference_argument() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-array-inference-error'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn identity<T>(value: T) -> T { value } fn main() -> i32 { identity(missing) }\n",
    );
    let output = f.run(&["run"]);
    assert!(!output.status.success());
    let diagnostic = String::from_utf8(output.stderr).unwrap();
    assert!(
        !diagnostic.contains("cannot infer a consistent type"),
        "{diagnostic}"
    );
}

#[test]
fn generic_call_preserves_diverging_inference_argument_semantics() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-divergence'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn identity<T>(value: T) -> T { value } fn main() -> i32 { identity({ return 42; 1 }) }\n",
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "memobits-generic-divergence.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "memobits-generic-divergence.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);

    f.write(
        "src/main.mb",
        "fn identity<T>(value: T) -> T { value } fn main() { identity({ return; 1 }); }\n",
    );
    let diagnostic = err(f.run(&["run"]), "TE002");
    assert!(
        diagnostic.contains("diverging argument without an expected result type"),
        "{diagnostic}"
    );
}

#[test]
fn generic_array_function_rejects_conflicting_const_arguments() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-array-function-errors'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/conflicting_const.mb"),
    );
    let diagnostic = err(f.run(&["run"]), "TE002");
    assert!(
        diagnostic.contains("expected array<i32, 1>, found array<i32, 2>"),
        "{diagnostic}"
    );

    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/generic_array_function_rejects_conflicting_const_arguments/case_01.mb"
        ),
    );
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(3)\n");
}

#[test]
fn generic_functions_reject_conflicting_types_and_preserve_owned_moves() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-function-errors'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn choose<T>(first: T, second: T) -> T { first } fn main() -> i32 { choose(1, true) }",
    );
    let diagnostic = err(f.run(&["run"]), "TE002");
    assert!(
        diagnostic.contains("expected i32, found bool"),
        "{diagnostic}"
    );

    f.write(
        "src/main.mb",
        "fn unsupported<T, U>(value: T) -> T { value } fn main() -> i32 { unsupported(1) }",
    );
    let diagnostic = err(f.run(&["run"]), "TE002");
    assert!(
        diagnostic.contains("cannot infer the type argument 'U'"),
        "{diagnostic}"
    );

    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/generic_functions_reject_conflicting_types_and_preserve_owned_moves/case_01.mb"
        ),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(5)\n");
    let build = f.run(&["build", "--core", "--output", "generic-owned.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-owned.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/generic_functions_reject_conflicting_types_and_preserve_owned_moves/case_02.mb"
        ),
    );
    let diagnostic = err(f.run(&["run"]), "BE001");
    assert!(diagnostic.contains("text"), "{diagnostic}");

    f.write(
        "src/generics.mb",
        "pub fn public_identity<T>(value: T) -> T { value }",
    );
    f.write(
        "src/main.mb",
        "use self::generics::public_identity; fn main() -> i32 { public_identity(42) }",
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "generic-import.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-import.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn generic_specialization_keeps_declaring_module_imports_and_prelude_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-import-env'\n[host.cli]\nentry='main::main'\n[prelude]\nprelude_normalize='ops::normalize'\n",
    );
    f.write(
        "src/ops.mb",
        include_str!("../fixtures/cli/generic_functions/import_env/ops.mb"),
    );
    f.write(
        "src/wrappers.mb",
        include_str!("../fixtures/cli/generic_functions/import_env/wrappers.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/import_env/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "generic-import-env.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-import-env.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn generic_specialization_uses_declaring_module_extensions_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-extension-env'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_functions/extension_env/main.mb"),
    );
    f.write(
        "src/methods.mb",
        include_str!("../fixtures/cli/generic_functions/extension_env/methods.mb"),
    );
    f.write(
        "src/wrappers.mb",
        include_str!("../fixtures/cli/generic_functions/extension_env/wrappers.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "generic-extension-env.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-extension-env.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    f.write(
        "src/wrappers.mb",
        include_str!("../fixtures/cli/generic_functions/extension_env/missing_import.mb"),
    );
    let diagnostic = err(f.run(&["run"]), "TE024");
    assert!(
        diagnostic.contains("struct 'Point' has no field 'doubled'"),
        "{diagnostic}"
    );
}
