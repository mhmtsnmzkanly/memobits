use super::{err, Fixture};

#[test]
fn user_defined_add_selects_core_ops_interface_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='add-interface-identity'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/add_interface_identity.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/add_selects_core_ops_interface/case_01.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "add-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "add-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn user_defined_sub_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='sub-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/sub_generic_operands.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "sub-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn user_defined_mul_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='mul-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/mul_generic_operands.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "mul-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "mul-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn user_defined_mul_rejects_wrong_rhs_type() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='mul-rhs'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/mul_wrong_rhs.mb"),
    );
    let diagnostic = err(
        f.run(&["build", "--core", "--output", "mul-rhs.wasm"]),
        "TE007",
    );
    assert!(
        diagnostic.contains("Mul requires an owned receiver"),
        "{diagnostic}"
    );
}

#[test]
fn user_defined_mul_rejects_missing_inactive_and_ambiguous_implementations() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='mul-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul/case_01.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible Mul implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul/case_02.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/mul/case_03.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Mul implementation"),
        "{inactive}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/mul_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Mul implementation"),
        "{ambiguous}"
    );
}

#[test]
fn user_defined_sub_rejects_wrong_rhs_type() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='sub-rhs'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/sub_wrong_rhs.mb"),
    );
    let diagnostic = err(
        f.run(&["build", "--core", "--output", "sub-rhs.wasm"]),
        "TE007",
    );
    assert!(
        diagnostic.contains("Sub requires an owned receiver"),
        "{diagnostic}"
    );
}

#[test]
fn user_defined_sub_rejects_missing_inactive_and_ambiguous_implementations() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='sub-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub/case_01.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible Sub implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub/case_02.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/sub/case_03.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Sub implementation"),
        "{inactive}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/sub_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Sub implementation"),
        "{ambiguous}"
    );
}

#[test]
fn user_defined_sub_consumes_both_owned_operands() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='sub-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/sub_move_left.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("left"), "{diagnostic}");
}

#[test]
fn user_defined_sub_rhs_early_return_unwinds_staged_owned_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='sub-early-return'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/sub_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "sub-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "sub-early-return.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn user_defined_mul_consumes_both_owned_operands() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='mul-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/mul_move_left.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("left"), "{diagnostic}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/mul_move_right.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("right"), "{diagnostic}");
}

#[test]
fn user_defined_mul_rhs_early_return_unwinds_staged_owned_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='mul-early-return'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/mul_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "mul-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "mul-early-return.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn user_defined_div_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='div-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/div_generic_operands.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "div-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "div-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn user_defined_div_rejects_wrong_rhs_type() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='div-rhs'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/div_wrong_rhs.mb"),
    );
    let diagnostic = err(
        f.run(&["build", "--core", "--output", "div-rhs.wasm"]),
        "TE007",
    );
    assert!(
        diagnostic.contains("Div requires an owned receiver"),
        "{diagnostic}"
    );
}

#[test]
fn user_defined_div_rejects_missing_inactive_and_ambiguous_implementations() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='div-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div/case_01.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible Div implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div/case_02.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/div/case_03.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Div implementation"),
        "{inactive}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/div_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Div implementation"),
        "{ambiguous}"
    );
}

#[test]
fn user_defined_div_consumes_both_owned_operands() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='div-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/div_move_left.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("left"), "{diagnostic}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/div_move_right.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("right"), "{diagnostic}");
}

#[test]
fn user_defined_div_rhs_early_return_unwinds_staged_owned_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='div-early-return'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/div_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "div-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "div-early-return.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn user_defined_rem_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='rem-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/rem_generic_operands.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(0)\n");
    let build = f.run(&["build", "--core", "--output", "rem-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "rem-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn user_defined_rem_rejects_wrong_rhs_type() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='rem-rhs'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/rem_wrong_rhs.mb"),
    );
    let diagnostic = err(
        f.run(&["build", "--core", "--output", "rem-rhs.wasm"]),
        "TE007",
    );
    assert!(
        diagnostic.contains("Rem requires an owned receiver"),
        "{diagnostic}"
    );
}

#[test]
fn user_defined_rem_rejects_missing_inactive_and_ambiguous_implementations() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='rem-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem/case_01.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible Rem implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem/case_02.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/rem/case_03.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Rem implementation"),
        "{inactive}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/rem_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Rem implementation"),
        "{ambiguous}"
    );
}

#[test]
fn user_defined_rem_consumes_both_owned_operands() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='rem-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/rem_move_left.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("left"), "{diagnostic}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/rem_move_right.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("right"), "{diagnostic}");
}

#[test]
fn user_defined_rem_rhs_early_return_unwinds_staged_owned_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='rem-early-return'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/arithmetic/rem_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "rem-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "rem-early-return.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn user_defined_bitand_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitand-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitand_interface.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(8)\n");
    let build = f.run(&["build", "--core", "--output", "bitand-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitand-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(8)\n");
}

#[test]
fn user_defined_bitand_rejects_wrong_rhs_and_missing_ambiguous_implementations() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitand-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitand/case_01.mb"),
    );
    let wrong = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        wrong.contains("BitAnd requires an owned receiver"),
        "{wrong}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitand/case_02.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible BitAnd implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitand/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/bitand/case_04.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible BitAnd implementation"),
        "{inactive}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitand_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous BitAnd implementation"),
        "{ambiguous}"
    );
}

#[test]
fn user_defined_bitand_consumes_owned_operands_and_unwinds_rhs_early_return() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitand-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitand_move_left.mb"),
    );
    let moved_left = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_left.contains("left"), "{moved_left}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitand_move_right.mb"),
    );
    let moved_right = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_right.contains("right"), "{moved_right}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitand_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bitand-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitand-early-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");
}

#[test]
fn user_defined_bitand_evaluates_operands_left_to_right() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitand-order'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitand_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(10)\n");
    let build = f.run(&["build", "--core", "--output", "bitand-order.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitand-order.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(10)\n");
}

#[test]
fn user_defined_bitor_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitor-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitor_interface.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(14)\n");
    let build = f.run(&["build", "--core", "--output", "bitor-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitor-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(14)\n");
}

#[test]
fn user_defined_bitor_rejects_wrong_rhs_and_missing_implementation() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitor-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitor/case_01.mb"),
    );
    let wrong = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        wrong.contains("BitOr requires an owned receiver"),
        "{wrong}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitor/case_02.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible BitOr implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitor_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous BitOr implementation"),
        "{ambiguous}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitor/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/bitor/case_04.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible BitOr implementation"),
        "{inactive}"
    );
}

#[test]
fn user_defined_bitor_consumes_owned_operands_and_unwinds_rhs_early_return() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitor-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitor_move_left.mb"),
    );
    let moved = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved.contains("left"), "{moved}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitor_move_right.mb"),
    );
    let moved_rhs = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_rhs.contains("right"), "{moved_rhs}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitor_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bitor-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitor-early-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");
}

#[test]
fn user_defined_bitor_evaluates_operands_left_to_right() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitor-order'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitor_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(14)\n");
    let build = f.run(&["build", "--core", "--output", "bitor-order.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitor-order.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(14)\n");
}

#[test]
fn user_defined_bitxor_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitxor-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitxor_interface.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(6)\n");
    let build = f.run(&["build", "--core", "--output", "bitxor-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitxor-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(6)\n");
}

#[test]
fn user_defined_bitxor_rejects_wrong_rhs_and_missing_implementation() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitxor-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitxor/case_01.mb"),
    );
    let wrong = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        wrong.contains("BitXor requires an owned receiver"),
        "{wrong}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitxor/case_02.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible BitXor implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitxor_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous BitXor implementation"),
        "{ambiguous}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/bitxor/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/bitxor/case_04.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible BitXor implementation"),
        "{inactive}"
    );
}

#[test]
fn user_defined_bitxor_consumes_owned_operands_and_unwinds_rhs_early_return() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitxor-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitxor_move_left.mb"),
    );
    let moved = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved.contains("left"), "{moved}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitxor_move_right.mb"),
    );
    let moved_rhs = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_rhs.contains("right"), "{moved_rhs}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitxor_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bitxor-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitxor-early-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");
}

#[test]
fn user_defined_bitxor_consumes_rhs_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitxor-rhs-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitxor_move_right.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("right"), "{diagnostic}");
}

#[test]
fn user_defined_bitxor_evaluates_operands_left_to_right() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitxor-order'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/bitxor_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(6)\n");
    let build = f.run(&["build", "--core", "--output", "bitxor-order.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitxor-order.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(6)\n");
}

#[test]
fn user_defined_shl_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shl-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shl_interface.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(12288)\n");
    let build = f.run(&["build", "--core", "--output", "shl-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shl-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(12288)\n");
}

#[test]
fn user_defined_shl_rejects_wrong_rhs_and_missing_implementation() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shl-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/shl/case_01.mb"),
    );
    let wrong = err(f.run(&["analyze-project"]), "TE007");
    assert!(wrong.contains("Shl requires an owned receiver"), "{wrong}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/shl/case_02.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible Shl implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shl_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Shl implementation"),
        "{ambiguous}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/shl/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/shl/case_04.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Shl implementation"),
        "{inactive}"
    );
}

#[test]
fn user_defined_shl_consumes_owned_operands_and_unwinds_rhs_early_return() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shl-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shl_move_left.mb"),
    );
    let moved = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved.contains("left"), "{moved}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shl_move_right.mb"),
    );
    let moved_rhs = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_rhs.contains("right"), "{moved_rhs}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shl_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "shl-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shl-early-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");
}

#[test]
fn user_defined_shl_consumes_rhs_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shl-rhs-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shl_move_right.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("right"), "{diagnostic}");
}

#[test]
fn user_defined_shl_evaluates_operands_left_to_right() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shl-order'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shl_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(12288)\n");
    let build = f.run(&["build", "--core", "--output", "shl-order.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shl-order.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(12288)\n");
}

#[test]
fn user_defined_neg_supports_nominal_owned_receiver_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='neg-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/neg_interface.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(-5)\n");
    let build = f.run(&["build", "--core", "--output", "neg-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "neg-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(-5)\n");
}

#[test]
fn user_defined_neg_rejects_missing_implementation_and_consumes_receiver() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='neg-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "type Input {} fn main() -> i32 { let result := -Input {}; 0 }",
    );
    let missing = f.run(&["run"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible Neg implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/neg_move_receiver.mb"),
    );
    let moved = f.run(&["run"]);
    assert!(!moved.status.success(), "{moved:?}");
}

#[test]
fn user_defined_neg_rejects_inactive_private_and_ambiguous_implementations() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='neg-visibility'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/neg_rejects_inactive_private_and_ambiguous_implementations/case_01.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/neg_rejects_inactive_private_and_ambiguous_implementations/case_02.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Neg implementation"),
        "{inactive}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/neg_rejects_inactive_private_and_ambiguous_implementations/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/neg_rejects_inactive_private_and_ambiguous_implementations/case_04.mb"),
    );
    let private = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        private.contains("matching Neg implementation is private or inactive"),
        "{private}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/neg_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Neg implementation for `-`"),
        "{ambiguous}"
    );
}

#[test]
fn user_defined_neg_evaluates_operand_once_and_primitive_negation_stays_builtin() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='neg-order'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/neg_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(-7)\n");
    let build = f.run(&["build", "--core", "--output", "neg-order.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "neg-order.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(-7)\n");
}

#[test]
fn user_defined_shr_supports_heterogeneous_generic_operands_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shr-interface'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shr_interface.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(3)\n");
    let build = f.run(&["build", "--core", "--output", "shr-interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(3)\n");
}

#[test]
fn user_defined_shr_rejects_wrong_rhs_and_missing_implementation() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shr-selection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/shr/case_01.mb"),
    );
    let wrong = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        wrong.contains(
            "Shr requires an owned receiver and an owned operand matching its associated Rhs"
        ),
        "{wrong}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/shr/case_02.mb"),
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible Shr implementation"),
        "{missing}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shr_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Shr implementation"),
        "{ambiguous}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/shr/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/shr/case_04.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Shr implementation"),
        "{inactive}"
    );
}

#[test]
fn user_defined_shr_consumes_owned_operands_and_unwinds_rhs_early_return() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shr-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shr_move_left.mb"),
    );
    let moved = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved.contains("left"), "{moved}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shr_move_right.mb"),
    );
    let moved_rhs = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_rhs.contains("right"), "{moved_rhs}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shr_early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "shr-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-early-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");
}

#[test]
fn user_defined_shr_consumes_rhs_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shr-rhs-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shr_move_right.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("right"), "{diagnostic}");
}

#[test]
fn user_defined_shr_evaluates_operands_left_to_right() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shr-order'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/bitwise/shr_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(3)\n");
    let build = f.run(&["build", "--core", "--output", "shr-order.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-order.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(3)\n");
}

#[test]
fn user_defined_ordering_borrows_receiver_and_runs_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='partial-ord'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/ordering_generic.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(42)\n");
    let build = f.run(&["build", "--core", "--output", "partial-ord.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "partial-ord.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/ordering_wrong_rhs.mb"),
    );
    let wrong_rhs = err(f.run(&["analyze-project"]), "TE007");
    assert!(wrong_rhs.contains("PartialOrd requires"), "{wrong_rhs}");
    f.write(
        "src/main.mb",
        "type Key {} fn main() -> bool { Key {} < Key {} }",
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible PartialOrd implementation"),
        "{missing}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/ordering_move_rhs.mb"),
    );
    let moved_rhs = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_rhs.contains("right"), "{moved_rhs}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/ordering_ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous PartialOrd implementation for `<`"),
        "{ambiguous}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/ordering_borrows_receiver/case_01.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/ordering_borrows_receiver/case_02.mb"),
    );
    let private = err(f.run(&["analyze-project"]), "TE007");
    assert!(private.contains("private or inactive"), "{private}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/ordering_borrows_receiver/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/ordering_borrows_receiver/case_04.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible PartialOrd implementation"),
        "{inactive}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/ordering_wrong_signature.mb"),
    );
    let wrong_signature = err(f.run(&["analyze-project"]), "ME005");
    assert!(wrong_signature.contains("bool"), "{wrong_signature}");
}

#[test]
fn user_defined_add_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='add-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/add_assign_places.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(19)\n");
    let build = f.run(&["build", "--core", "--output", "add-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "add-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(19)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/add_assign_generic.mb"),
    );
    let generic = f.run(&["run"]);
    assert!(generic.status.success(), "{generic:?}");
    assert_eq!(generic.stdout, b"Result: u32(12)\n");
    let generic_build = f.run(&["build", "--core", "--output", "add-assign-generic.wasm"]);
    assert!(generic_build.status.success(), "{generic_build:?}");
    let generic_artifact = f.run(&["run", "add-assign-generic.wasm"]);
    assert!(generic_artifact.status.success(), "{generic_artifact:?}");
    assert_eq!(generic_artifact.stdout, b"Result: i32(12)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_01.mb"),
    );
    let missing_evidence = f.run(&["analyze-project"]);
    assert!(!missing_evidence.status.success(), "{missing_evidence:?}");
    assert!(
        String::from_utf8_lossy(&missing_evidence.stderr)
            .contains("no visible implementation of 'core::ops::AddAssign'"),
        "{missing_evidence:?}"
    );

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var value: u32 = 7; value += 5; value }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(12)\n");
    let primitive_build = f.run(&["build", "--core", "--output", "add-assign-primitive.wasm"]);
    assert!(primitive_build.status.success(), "{primitive_build:?}");
    let primitive_artifact = f.run(&["run", "add-assign-primitive.wasm"]);
    assert!(
        primitive_artifact.status.success(),
        "{primitive_artifact:?}"
    );
    assert_eq!(primitive_artifact.stdout, b"Result: i32(12)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_02.mb"),
    );
    let early_return = f.run(&["run"]);
    assert!(early_return.status.success(), "{early_return:?}");
    assert_eq!(early_return.stdout, b"Result: u32(9)\n");
    let early_build = f.run(&["build", "--core", "--output", "add-assign-return.wasm"]);
    assert!(early_build.status.success(), "{early_build:?}");
    let early_wasm = f.run(&["run", "add-assign-return.wasm"]);
    assert!(early_wasm.status.success(), "{early_wasm:?}");
    assert_eq!(early_wasm.stdout, b"Result: i32(9)\n");

    // The indexed place is captured before RHS evaluation. Returning from the
    // RHS block must skip AddAssign and its deliberate dynamic divide-by-zero.
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/add_assign_index_early_return.mb"),
    );
    let indexed_early_return = f.run(&["run"]);
    assert!(
        indexed_early_return.status.success(),
        "{indexed_early_return:?}"
    );
    assert_eq!(indexed_early_return.stdout, b"Result: u32(11)\n");
    let indexed_build = f.run(&[
        "build",
        "--core",
        "--output",
        "add-assign-indexed-return.wasm",
    ]);
    assert!(indexed_build.status.success(), "{indexed_build:?}");
    let indexed_wasm = f.run(&["run", "add-assign-indexed-return.wasm"]);
    assert!(indexed_wasm.status.success(), "{indexed_wasm:?}");
    assert_eq!(indexed_wasm.stdout, b"Result: i32(11)\n");

    // A field-projected target must also skip the method when RHS evaluation
    // returns from the enclosing function.
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/add_assign_field_early_return.mb"),
    );
    let field_early_return = f.run(&["run"]);
    assert!(
        field_early_return.status.success(),
        "{field_early_return:?}"
    );
    assert_eq!(field_early_return.stdout, b"Result: u32(12)\n");
    let field_build = f.run(&[
        "build",
        "--core",
        "--output",
        "add-assign-field-return.wasm",
    ]);
    assert!(field_build.status.success(), "{field_build:?}");
    let field_wasm = f.run(&["run", "add-assign-field-return.wasm"]);
    assert!(field_wasm.status.success(), "{field_wasm:?}");
    assert_eq!(field_wasm.stdout, b"Result: i32(12)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_03.mb"),
    );
    let wrong_signature = f.run(&["analyze-project"]);
    assert!(!wrong_signature.status.success(), "{wrong_signature:?}");
    assert!(
        String::from_utf8_lossy(&wrong_signature.stderr).contains("extension method 'add_assign'"),
        "{wrong_signature:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/add_assign_conflicting_loan.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/bitand_assign_conflicting_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_04.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible AddAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_05.mb"),
    );
    let immutable = f.run(&["analyze-project"]);
    assert!(!immutable.status.success(), "{immutable:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_06.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/add_assign_ambiguous.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous AddAssign"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_07.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/add_assign_mutates_nominal_target/case_08.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible AddAssign implementation"),
        "{inactive:?}"
    );
}

#[test]
fn user_defined_sub_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='sub-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/sub_assign_places.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(32)\n");
    let build = f.run(&["build", "--core", "--output", "sub-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(32)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/sub_assign_generic.mb"),
    );
    let generic = f.run(&["run"]);
    assert!(generic.status.success(), "{generic:?}");
    assert_eq!(generic.stdout, b"Result: u32(13)\n");
    let generic_build = f.run(&["build", "--core", "--output", "sub-assign-generic.wasm"]);
    assert!(generic_build.status.success(), "{generic_build:?}");
    let generic_artifact = f.run(&["run", "sub-assign-generic.wasm"]);
    assert!(generic_artifact.status.success(), "{generic_artifact:?}");
    assert_eq!(generic_artifact.stdout, b"Result: i32(13)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_01.mb"),
    );
    let missing_evidence = f.run(&["analyze-project"]);
    assert!(!missing_evidence.status.success(), "{missing_evidence:?}");
    assert!(
        String::from_utf8_lossy(&missing_evidence.stderr)
            .contains("no visible implementation of 'core::ops::SubAssign'"),
        "{missing_evidence:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/sub_assign_wrong_rhs.mb"),
    );
    let generic_wrong_rhs = f.run(&["analyze-project"]);
    assert!(!generic_wrong_rhs.status.success(), "{generic_wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_02.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(13)\n");
    let build = f.run(&["build", "--core", "--output", "sub-assign-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(13)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/sub_assign_field_early_return.mb"),
    );
    let field_early = f.run(&["run"]);
    assert!(field_early.status.success(), "{field_early:?}");
    assert_eq!(field_early.stdout, b"Result: u32(14)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "sub-assign-field-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign-field-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(14)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/sub_assign_index_early_return.mb"),
    );
    let index_early = f.run(&["run"]);
    assert!(index_early.status.success(), "{index_early:?}");
    assert_eq!(index_early.stdout, b"Result: u32(15)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "sub-assign-index-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign-index-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(15)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_03.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible SubAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_04.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_05.mb"),
    );
    let immutable = f.run(&["analyze-project"]);
    assert!(!immutable.status.success(), "{immutable:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/sub_assign_ambiguous.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous SubAssign"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_07.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible SubAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/sub_assign_mutates_nominal_target/case_08.mb"),
    );
    // Keep the imported module live while its implementation remains private.
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var value: u32 = 9; value -= 4; value }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(5)\n");
    let primitive_build = f.run(&["build", "--core", "--output", "sub-assign-primitive.wasm"]);
    assert!(primitive_build.status.success(), "{primitive_build:?}");
    let primitive_artifact = f.run(&["run", "sub-assign-primitive.wasm"]);
    assert!(
        primitive_artifact.status.success(),
        "{primitive_artifact:?}"
    );
    assert_eq!(primitive_artifact.stdout, b"Result: i32(5)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/sub_assign_conflicting_loan.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/bitand_assign_conflicting_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );
}

#[test]
fn user_defined_mul_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='sub-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_places.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(88)\n");
    let build = f.run(&["build", "--core", "--output", "sub-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(88)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_01.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(13)\n");
    let build = f.run(&["build", "--core", "--output", "sub-assign-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(13)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_field_early_return.mb"),
    );
    let field_early = f.run(&["run"]);
    assert!(field_early.status.success(), "{field_early:?}");
    assert_eq!(field_early.stdout, b"Result: u32(14)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "sub-assign-field-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign-field-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(14)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_index_early_return.mb"),
    );
    let index_early = f.run(&["run"]);
    assert!(index_early.status.success(), "{index_early:?}");
    assert_eq!(index_early.stdout, b"Result: u32(15)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "sub-assign-index-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "sub-assign-index-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(15)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_02.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible MulAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_03.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_generic.mb"),
    );
    let generic = f.run(&["run"]);
    assert!(generic.status.success(), "{generic:?}");
    assert_eq!(generic.stdout, b"Result: u32(42)\n");
    let generic_build = f.run(&["build", "--core", "--output", "mul-assign-generic.wasm"]);
    assert!(generic_build.status.success(), "{generic_build:?}");
    let generic_artifact = f.run(&["run", "mul-assign-generic.wasm"]);
    assert!(generic_artifact.status.success(), "{generic_artifact:?}");
    assert_eq!(generic_artifact.stdout, b"Result: i32(42)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_move_rhs.mb"),
    );
    let moved_rhs = f.run(&["ownership-project"]);
    assert!(!moved_rhs.status.success(), "{moved_rhs:?}");
    assert!(
        String::from_utf8_lossy(&moved_rhs.stderr).contains("rhs"),
        "{moved_rhs:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_04.mb"),
    );
    let missing_generic = f.run(&["analyze-project"]);
    assert!(!missing_generic.status.success(), "{missing_generic:?}");
    assert!(
        String::from_utf8_lossy(&missing_generic.stderr)
            .contains("no visible implementation of 'core::ops::MulAssign'"),
        "{missing_generic:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_wrong_rhs.mb"),
    );
    let wrong_generic_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_generic_rhs.status.success(), "{wrong_generic_rhs:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var value: u32 = 7; value *= 6; value }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(42)\n");
    let primitive_build = f.run(&["build", "--core", "--output", "mul-assign-primitive.wasm"]);
    assert!(primitive_build.status.success(), "{primitive_build:?}");
    let primitive_artifact = f.run(&["run", "mul-assign-primitive.wasm"]);
    assert!(
        primitive_artifact.status.success(),
        "{primitive_artifact:?}"
    );
    assert_eq!(primitive_artifact.stdout, b"Result: i32(42)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_05.mb"),
    );
    let immutable = f.run(&["analyze-project"]);
    assert!(!immutable.status.success(), "{immutable:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_ambiguous.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous MulAssign"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_07.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible MulAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/mul_assign_mutates_nominal_target/case_08.mb"),
    );
    // Keep the imported module live while its implementation remains private.
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var value: u32 = 9; value *= 4; value }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(36)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/mul_assign_conflicting_loan.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/bitand_assign_conflicting_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );
}

#[test]
fn user_defined_div_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='div-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_places.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(19)\n");
    let build = f.run(&["build", "--core", "--output", "div-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "div-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(19)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_01.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(13)\n");
    let build = f.run(&["build", "--core", "--output", "div-assign-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "div-assign-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(13)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_field_early_return.mb"),
    );
    let field_early = f.run(&["run"]);
    assert!(field_early.status.success(), "{field_early:?}");
    assert_eq!(field_early.stdout, b"Result: u32(14)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "div-assign-field-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "div-assign-field-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(14)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_index_early_return.mb"),
    );
    let index_early = f.run(&["run"]);
    assert!(index_early.status.success(), "{index_early:?}");
    assert_eq!(index_early.stdout, b"Result: u32(15)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "div-assign-index-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "div-assign-index-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(15)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_02.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible DivAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_03.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_generic.mb"),
    );
    let generic = f.run(&["run"]);
    assert!(generic.status.success(), "{generic:?}");
    assert_eq!(generic.stdout, b"Result: u32(27)\n");
    let generic_build = f.run(&["build", "--core", "--output", "div-assign-generic.wasm"]);
    assert!(generic_build.status.success(), "{generic_build:?}");
    let generic_artifact = f.run(&["run", "div-assign-generic.wasm"]);
    assert!(generic_artifact.status.success(), "{generic_artifact:?}");
    assert_eq!(generic_artifact.stdout, b"Result: i32(27)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_move_rhs.mb"),
    );
    let moved_rhs = f.run(&["ownership-project"]);
    assert!(
        !moved_rhs.status.success(),
        "owned generic RHS must be consumed: {moved_rhs:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_wrong_rhs.mb"),
    );
    let generic_wrong_rhs = f.run(&["analyze-project"]);
    assert!(!generic_wrong_rhs.status.success(), "{generic_wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_04.mb"),
    );
    let missing_evidence = f.run(&["analyze-project"]);
    assert!(!missing_evidence.status.success(), "{missing_evidence:?}");
    assert!(
        String::from_utf8_lossy(&missing_evidence.stderr)
            .contains("no visible implementation of 'core::ops::DivAssign'"),
        "{missing_evidence:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_05.mb"),
    );
    let immutable = f.run(&["analyze-project"]);
    assert!(!immutable.status.success(), "{immutable:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_ambiguous.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous DivAssign"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_07.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible DivAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/div_assign_mutates_nominal_target/case_08.mb"),
    );
    // Keep the imported module live while its implementation remains private.
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var value: u32 = 9; value /= 4; value }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(2)\n");
    let primitive_build = f.run(&["build", "--core", "--output", "primitive-div-assign.wasm"]);
    assert!(primitive_build.status.success(), "{primitive_build:?}");
    let primitive_artifact = f.run(&["run", "primitive-div-assign.wasm"]);
    assert!(
        primitive_artifact.status.success(),
        "{primitive_artifact:?}"
    );
    assert_eq!(primitive_artifact.stdout, b"Result: i32(2)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/div_assign_conflicting_loan.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/bitand_assign_conflicting_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );
}

#[test]
fn user_defined_rem_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='rem-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/rem_assign_places.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(2)\n");
    let build = f.run(&["build", "--core", "--output", "rem-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "rem-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(2)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_01.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(13)\n");
    let build = f.run(&["build", "--core", "--output", "rem-assign-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "rem-assign-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(13)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/rem_assign_field_early_return.mb"),
    );
    let field_early = f.run(&["run"]);
    assert!(field_early.status.success(), "{field_early:?}");
    assert_eq!(field_early.stdout, b"Result: u32(14)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "rem-assign-field-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "rem-assign-field-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(14)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/rem_assign_index_early_return.mb"),
    );
    let index_early = f.run(&["run"]);
    assert!(index_early.status.success(), "{index_early:?}");
    assert_eq!(index_early.stdout, b"Result: u32(15)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "rem-assign-index-return.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "rem-assign-index-return.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(15)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_02.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible RemAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_03.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_04.mb"),
    );
    let generic = f.run(&["analyze-project"]);
    assert!(
        generic.status.success(),
        "generic constrained RemAssign is accepted when never called: {generic:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_05.mb"),
    );
    let immutable = f.run(&["analyze-project"]);
    assert!(!immutable.status.success(), "{immutable:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/rem_assign_ambiguous.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous RemAssign"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_07.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible RemAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_06.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/rem_assign_mutates_nominal_target/case_08.mb"),
    );
    // Keep the imported module live while its implementation remains private.
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var value: u32 = 9; value %= 4; value }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(1)\n");
    let primitive_build = f.run(&["build", "--core", "--output", "primitive-rem-assign.wasm"]);
    assert!(primitive_build.status.success(), "{primitive_build:?}");
    let primitive_artifact = f.run(&["run", "primitive-rem-assign.wasm"]);
    assert!(
        primitive_artifact.status.success(),
        "{primitive_artifact:?}"
    );
    assert_eq!(primitive_artifact.stdout, b"Result: i32(1)\n");

    f.write(
        "src/main.mb",
        "fn main() -> i32 { var value: i32 = -2147483648; value %= -1; value }",
    );
    let signed_min = f.run(&["run"]);
    assert!(signed_min.status.success(), "{signed_min:?}");
    assert_eq!(signed_min.stdout, b"Result: i32(0)\n");
    let signed_min_build = f.run(&["build", "--core", "--output", "signed-min-rem-assign.wasm"]);
    assert!(signed_min_build.status.success(), "{signed_min_build:?}");
    let signed_min_artifact = f.run(&["run", "signed-min-rem-assign.wasm"]);
    assert!(
        signed_min_artifact.status.success(),
        "{signed_min_artifact:?}"
    );
    assert_eq!(signed_min_artifact.stdout, b"Result: i32(0)\n");

    f.write(
        "src/main.mb",
        "fn main() -> i32 { var value: i32 = 7; value %= 0; value }",
    );
    let remainder_zero = f.run(&["run"]);
    let remainder_zero_error = err(remainder_zero, "RE007");
    assert!(
        remainder_zero_error.contains("remainder by zero"),
        "{remainder_zero_error}"
    );
    let remainder_zero_build = f.run(&["build", "--core", "--output", "remainder-zero.wasm"]);
    assert!(
        remainder_zero_build.status.success(),
        "{remainder_zero_build:?}"
    );
    let remainder_zero_artifact = err(f.run(&["run", "remainder-zero.wasm"]), "RE007");
    assert!(
        remainder_zero_artifact.contains("remainder by zero"),
        "{remainder_zero_artifact}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/rem_assign_conflicting_loan.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/bitand_assign_conflicting_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );
}

#[test]
fn user_defined_equality_borrows_receiver_and_runs_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='partial-eq'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/equality_generic.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(12)\n");
    let build = f.run(&["build", "--core", "--output", "partial-eq.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "partial-eq.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(12)\n");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_01.mb"),
    );
    let moved_rhs = err(f.run(&["ownership-project"]), "BE001");
    assert!(moved_rhs.contains("right"), "{moved_rhs}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_02.mb"),
    );
    let wrong_rhs = err(f.run(&["analyze-project"]), "TE007");
    assert!(wrong_rhs.contains("PartialEq requires"), "{wrong_rhs}");
    f.write(
        "src/main.mb",
        "type Key {} fn main() -> bool { Key {} == Key {} }",
    );
    let missing = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        missing.contains("no visible PartialEq implementation"),
        "{missing}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_03.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous PartialEq implementation for `!=`"),
        "{ambiguous}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_04.mb"),
    );
    let wrong_receiver = err(f.run(&["analyze-project"]), "ME005");
    assert!(
        wrong_receiver.contains("does not match interface"),
        "{wrong_receiver}"
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_05.mb"),
    );
    let wrong_result = err(f.run(&["analyze-project"]), "ME005");
    assert!(wrong_result.contains("bool"), "{wrong_result}");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_06.mb"),
    );
    let early_return = f.run(&["run"]);
    assert!(early_return.status.success(), "{early_return:?}");
    assert_eq!(early_return.stdout, b"Result: u32(42)\n");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/comparison_assign/equality_order.mb"),
    );
    let order_source = f.run(&["run"]);
    assert!(order_source.status.success(), "{order_source:?}");
    assert_eq!(order_source.stdout, b"Result: u32(42)\n");
    let order_build = f.run(&["build", "--core", "--output", "partial-eq-order.wasm"]);
    assert!(order_build.status.success(), "{order_build:?}");
    let order_artifact = f.run(&["run", "partial-eq-order.wasm"]);
    assert!(order_artifact.status.success(), "{order_artifact:?}");
    assert_eq!(order_artifact.stdout, b"Result: i32(42)\n");
    f.write("src/main.mb", "use other; use core::ops::PartialEq; pub type Key {} fn main() -> bool { Key {} == Key {} }");
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_07.mb"),
    );
    let private = err(f.run(&["analyze-project"]), "TE007");
    assert!(private.contains("private or inactive"), "{private}");
    f.write("src/main.mb", "use other::marker; use core::ops::PartialEq; pub type Key {} fn main() -> bool { Key {} == Key {} }");
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/equality_borrows_receiver/case_08.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible PartialEq implementation"),
        "{inactive}"
    );
}

#[test]
fn user_defined_add_ignores_local_interface_named_add() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "add-gate.mb",
        include_str!("../fixtures/cli/generic_ops/local_add_gate.mb"),
    );
    let diagnostic = err(f.run(&["analyze", "add-gate.mb"]), "TE007");
    assert!(
        diagnostic.contains("no visible Add implementation"),
        "{diagnostic}"
    );
}

#[test]
fn core_add_extension_requires_direct_public_module_visibility() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='add-visibility'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/core_add_extension_requires_direct_public_module_visibility/case_01.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/core_add_extension_requires_direct_public_module_visibility/case_02.mb"),
    );
    let inactive = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        inactive.contains("no visible Add implementation"),
        "{inactive}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/remaining/core_add_extension_requires_direct_public_module_visibility/case_03.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/remaining/core_add_extension_requires_direct_public_module_visibility/case_04.mb"),
    );
    let private = err(f.run(&["analyze-project"]), "TE007");
    assert!(private.contains("private or inactive"), "{private}");
}

#[test]
fn generic_add_bound_dispatches_through_core_evidence() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-add-bound'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/core_evidence.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "generic-add.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "generic-add.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn heterogeneous_add_rejects_wrong_rhs_missing_bindings_and_unresolved_projection() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='add-associated-rejections'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/wrong_rhs.mb"),
    );
    let wrong_rhs = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        wrong_rhs.contains("matching its associated Rhs"),
        "{wrong_rhs}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/missing_bindings.mb"),
    );
    let missing_binding = err(f.run(&["analyze-project"]), "ME005");
    assert!(
        missing_binding.contains("missing associated type binding 'Output'"),
        "{missing_binding}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/unresolved_projection.mb"),
    );
    let unresolved_projection = err(f.run(&["analyze-project"]), "TE008");
    assert!(
        unresolved_projection.contains("associated type projection 'T::Output' is unresolved"),
        "{unresolved_projection}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/reversed_arguments.mb"),
    );
    let ambiguous_projection = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous_projection.contains("ambiguous generic evidence"),
        "{ambiguous_projection}"
    );
}

#[test]
fn generic_heterogeneous_add_forwards_each_callers_selected_evidence() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='generic-associated-add-evidence'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/model.mb",
        include_str!("../fixtures/cli/generic_ops/evidence_model.mb"),
    );
    f.write(
        "src/common.mb",
        include_str!("../fixtures/cli/generic_ops/evidence_common.mb"),
    );
    f.write(
        "src/left.mb",
        include_str!("../fixtures/cli/generic_ops/evidence_left.mb"),
    );
    f.write(
        "src/right.mb",
        include_str!("../fixtures/cli/generic_ops/evidence_right.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/evidence_main.mb"),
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
        "memobits-generic-associated-add-evidence.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "memobits-generic-associated-add-evidence.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn user_defined_add_consumes_both_owned_operands() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='add-move'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/move_left.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE001");
    assert!(diagnostic.contains("left"), "{diagnostic}");
}

#[test]
fn user_defined_add_rhs_early_return_unwinds_staged_owned_operand() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='add-early-return'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/early_return.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "add-early-return.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "add-early-return.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn user_defined_add_rejects_wrong_signature_and_ambiguous_evidence() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='add-signature'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/wrong_signature.mb"),
    );
    let wrong_signature = err(f.run(&["analyze-project"]), "ME005");
    assert!(
        wrong_signature.contains("does not match interface 'core::ops::Add'"),
        "{wrong_signature}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/generic_ops/ambiguous.mb"),
    );
    let ambiguous = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        ambiguous.contains("ambiguous Add implementation"),
        "{ambiguous}"
    );
}

#[test]
fn user_defined_bitand_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitand-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/local_field_index.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(14)\n");
    let build = f.run(&["build", "--core", "--output", "bitand-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitand-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(14)\n");

    for (name, source, value) in [
        ("local", "var bits := Bits { value: 4 }; bits &= { return 21; Mask { value: 1 } }; 0", 21),
        ("field", "var wrapper := Wrapper { item: Bits { value: 4 } }; wrapper.item &= { return 22; Mask { value: 1 } }; 0", 22),
        ("index", "var calls: u32 = 0; var items := [Bits { value: 4 }]; items[index(calls.share())] &= { return 23; Mask { value: 1 } }; 0", 23),
    ] {
        let generated = format!("use core::ops::BitAndAssign; type Bits {{ value: u32 }} type Mask {{ value: u32 }} type Wrapper {{ item: Bits }} extend Bits of BitAndAssign {{ type Rhs = Mask; fn bitand_assign(share self, rhs: Mask) {{ self.value &= rhs.value; }} }} fn index(calls: share u32) -> u32 {{ calls += 1; 0 }} fn main() -> u32 {{ {source} }}");
        f.write("src/main.mb", &generated);
        let result = f.run(&["run"]);
        assert!(result.status.success(), "{name}: {result:?}");
        assert_eq!(result.stdout, format!("Result: u32({value})\n").as_bytes());
        let artifact_name = format!("bitand-assign-{name}.wasm");
        let build = f.run(&["build", "--core", "--output", &artifact_name]);
        assert!(build.status.success(), "{name}: {build:?}");
        let artifact = f.run(&["run", &artifact_name]);
        assert!(artifact.status.success(), "{name}: {artifact:?}");
        assert_eq!(artifact.stdout, format!("Result: i32({value})\n").as_bytes());
    }

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/overlapping_loan.mb"),
    );
    // The owner loan survives the RHS, but checked element-address formation is
    // delayed until the RHS completes, so an early return skips bounds checking.
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/bounds_skipped_on_return.mb"),
    );
    let out_of_bounds = f.run(&["run"]);
    assert!(out_of_bounds.status.success(), "{out_of_bounds:?}");
    assert_eq!(out_of_bounds.stdout, b"Result: u32(24)\n");
    let oob_build = f.run(&["build", "--core", "--output", "bitand-assign-oob.wasm"]);
    assert!(oob_build.status.success(), "{oob_build:?}");
    let oob_artifact = f.run(&["run", "bitand-assign-oob.wasm"]);
    assert!(oob_artifact.status.success(), "{oob_artifact:?}");
    assert_eq!(oob_artifact.stdout, b"Result: i32(24)\n");

    for (interface, method, operator) in [
        ("AddAssign", "add_assign", "+="),
        ("SubAssign", "sub_assign", "-="),
        ("MulAssign", "mul_assign", "*="),
        ("DivAssign", "div_assign", "/="),
        ("RemAssign", "rem_assign", "%="),
    ] {
        let source_text = format!("use core::ops::{interface}; type Counter {{ value: u32 }} extend Counter of {interface} {{ type Rhs = u32; fn {method}(share self, rhs: u32) {{ self.value += rhs; }} }} fn main() -> u32 {{ var items := [Counter {{ value: 1 }}]; var index: u32 = 0; index += 1; items[index] {operator} {{ return 25; 0 }}; 0 }}");
        f.write("src/main.mb", &source_text);
        let source = f.run(&["run"]);
        assert!(source.status.success(), "{interface}: {source:?}");
        assert_eq!(source.stdout, b"Result: u32(25)\n");
        let artifact_name = format!("{interface}-oob.wasm");
        let build = f.run(&["build", "--core", "--output", &artifact_name]);
        assert!(build.status.success(), "{interface}: {build:?}");
        let artifact = f.run(&["run", &artifact_name]);
        assert!(artifact.status.success(), "{interface}: {artifact:?}");
        assert_eq!(artifact.stdout, b"Result: i32(25)\n");
    }

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/overlapping_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/disjoint_elements.mb"),
    );
    let disjoint = f.run(&["run"]);
    assert!(disjoint.status.success(), "{disjoint:?}");
    assert_eq!(disjoint.stdout, b"Result: u32(12)\n");
    let disjoint_build = f.run(&["build", "--core", "--output", "bitand-assign-disjoint.wasm"]);
    assert!(disjoint_build.status.success(), "{disjoint_build:?}");
    let disjoint_artifact = f.run(&["run", "bitand-assign-disjoint.wasm"]);
    assert!(disjoint_artifact.status.success(), "{disjoint_artifact:?}");
    assert_eq!(disjoint_artifact.stdout, b"Result: i32(12)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/missing_implementation.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible BitAndAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/inactive_extension_module.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr)
            .contains("no visible BitAndAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/private_extension_module.mb"),
    );
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/malformed_implementation.mb"),
    );
    let malformed = f.run(&["analyze-project"]);
    assert!(!malformed.status.success(), "{malformed:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitand/generic_constraint.mb"),
    );
    let generic = f.run(&["analyze-project"]);
    assert!(
        generic.status.success(),
        "generic constrained BitAndAssign is accepted when never called: {generic:?}"
    );

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 15; bits &= 6; bits }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(6)\n");
    let primitive_build = f.run(&[
        "build",
        "--core",
        "--output",
        "primitive-bitand-assign.wasm",
    ]);
    assert!(primitive_build.status.success(), "{primitive_build:?}");
    let primitive_artifact = f.run(&["run", "primitive-bitand-assign.wasm"]);
    assert!(
        primitive_artifact.status.success(),
        "{primitive_artifact:?}"
    );
    assert_eq!(primitive_artifact.stdout, b"Result: i32(6)\n");
}

#[test]
fn user_defined_bitor_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitor-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/local_field_index.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(34)\n");
    let build = f.run(&["build", "--core", "--output", "bitor-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitor-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(34)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/early_return.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(29)\n");
    let build = f.run(&["build", "--core", "--output", "bitor-assign-early.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitor-assign-early.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(29)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/overlapping_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/disjoint_elements.mb"),
    );
    let disjoint = f.run(&["run"]);
    assert!(disjoint.status.success(), "{disjoint:?}");
    assert_eq!(disjoint.stdout, b"Result: u32(7)\n");
    let build = f.run(&["build", "--core", "--output", "bitor-assign-disjoint.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitor-assign-disjoint.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(7)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/bounds_skipped_on_return.mb"),
    );
    let out_of_bounds = f.run(&["run"]);
    assert!(!out_of_bounds.status.success(), "{out_of_bounds:?}");
    assert!(
        String::from_utf8_lossy(&out_of_bounds.stderr).contains("RE007"),
        "{out_of_bounds:?}"
    );
    let build = f.run(&["build", "--core", "--output", "bitor-assign-oob.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitor-assign-oob.wasm"]);
    assert!(!artifact.status.success(), "{artifact:?}");
    assert!(
        String::from_utf8_lossy(&artifact.stderr).contains("RE007"),
        "{artifact:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/missing_implementation.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible BitOrAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/wrong_rhs.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/generic_constraint.mb"),
    );
    let generic = f.run(&["analyze-project"]);
    assert!(
        generic.status.success(),
        "generic constrained BitOrAssign is accepted when never called: {generic:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/inactive_extension_module.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible BitOrAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/private_extension_module.mb"),
    );
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");
    assert!(
        String::from_utf8_lossy(&private.stderr).contains("BitOrAssign"),
        "{private:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/ambiguous_extension.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitor/malformed_implementation.mb"),
    );
    let malformed = f.run(&["analyze-project"]);
    assert!(!malformed.status.success(), "{malformed:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 8; bits |= 3; bits }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(11)\n");
    let build = f.run(&["build", "--core", "--output", "primitive-bitor-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-bitor-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(11)\n");
}
#[test]
fn user_defined_bitxor_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='bitxor-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/local_field_index.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(32)\n");
    let build = f.run(&["build", "--core", "--output", "bitxor-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitxor-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(32)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/early_return.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(29)\n");
    let build = f.run(&["build", "--core", "--output", "bitxor-assign-early.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitxor-assign-early.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(29)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/overlapping_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/disjoint_elements.mb"),
    );
    let disjoint = f.run(&["run"]);
    assert!(disjoint.status.success(), "{disjoint:?}");
    assert_eq!(disjoint.stdout, b"Result: u32(7)\n");
    let build = f.run(&["build", "--core", "--output", "bitxor-assign-disjoint.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitxor-assign-disjoint.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(7)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/bounds_skipped_on_return.mb"),
    );
    let out_of_bounds = f.run(&["run"]);
    assert!(!out_of_bounds.status.success(), "{out_of_bounds:?}");
    assert!(
        String::from_utf8_lossy(&out_of_bounds.stderr).contains("RE007"),
        "{out_of_bounds:?}"
    );
    let build = f.run(&["build", "--core", "--output", "bitxor-assign-oob.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "bitxor-assign-oob.wasm"]);
    assert!(!artifact.status.success(), "{artifact:?}");
    assert!(
        String::from_utf8_lossy(&artifact.stderr).contains("RE007"),
        "{artifact:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/missing_implementation.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible BitXorAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/wrong_rhs.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/generic_constraint.mb"),
    );
    let generic = f.run(&["analyze-project"]);
    assert!(
        generic.status.success(),
        "generic constrained BitXorAssign is accepted when never called: {generic:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/inactive_extension_module.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr)
            .contains("no visible BitXorAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/private_extension_module.mb"),
    );
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");
    assert!(
        String::from_utf8_lossy(&private.stderr).contains("BitXorAssign"),
        "{private:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/ambiguous_extension.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/bitxor/malformed_implementation.mb"),
    );
    let malformed = f.run(&["analyze-project"]);
    assert!(!malformed.status.success(), "{malformed:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 10; bits ^= 3; bits }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(9)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "primitive-bitxor-assign.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-bitxor-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(9)\n");
}
#[test]
fn user_defined_shl_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shl-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/local_field_index.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(152)\n");
    let build = f.run(&["build", "--core", "--output", "shl-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shl-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(152)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/early_return.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(29)\n");
    let build = f.run(&["build", "--core", "--output", "shl-assign-early.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shl-assign-early.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(29)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/overlapping_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/disjoint_elements.mb"),
    );
    let disjoint = f.run(&["run"]);
    assert!(disjoint.status.success(), "{disjoint:?}");
    assert_eq!(disjoint.stdout, b"Result: u32(8)\n");
    let build = f.run(&["build", "--core", "--output", "shl-assign-disjoint.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shl-assign-disjoint.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(8)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/bounds_skipped_on_return.mb"),
    );
    let out_of_bounds = f.run(&["run"]);
    assert!(!out_of_bounds.status.success(), "{out_of_bounds:?}");
    assert!(
        String::from_utf8_lossy(&out_of_bounds.stderr).contains("RE007"),
        "{out_of_bounds:?}"
    );
    let build = f.run(&["build", "--core", "--output", "shl-assign-oob.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shl-assign-oob.wasm"]);
    assert!(!artifact.status.success(), "{artifact:?}");
    assert!(
        String::from_utf8_lossy(&artifact.stderr).contains("RE007"),
        "{artifact:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/missing_implementation.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible ShlAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/wrong_rhs.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/generic_constraint.mb"),
    );
    let generic = f.run(&["analyze-project"]);
    assert!(
        generic.status.success(),
        "generic constrained ShlAssign is accepted when never called: {generic:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/shl/inactive_extension_module.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible ShlAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/shl/private_extension_module.mb"),
    );
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");
    assert!(
        String::from_utf8_lossy(&private.stderr).contains("ShlAssign"),
        "{private:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/ambiguous_extension.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/malformed_implementation.mb"),
    );
    let malformed = f.run(&["analyze-project"]);
    assert!(!malformed.status.success(), "{malformed:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 10; bits <<= 3; bits }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(80)\n");
    let build = f.run(&["build", "--core", "--output", "primitive-shl-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-shl-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(80)\n");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 1; bits <<= 0; bits <<= 31; bits }",
    );
    let boundaries = f.run(&["run"]);
    assert!(boundaries.status.success(), "{boundaries:?}");
    assert_eq!(boundaries.stdout, b"Result: u32(2147483648)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "primitive-shl-assign-boundaries.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-shl-assign-boundaries.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(-2147483648)\n");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 1; bits <<= 32; bits }",
    );
    let static_count = f.run(&["analyze-project"]);
    assert!(!static_count.status.success(), "{static_count:?}");
    assert!(
        String::from_utf8_lossy(&static_count.stderr).contains("LE003"),
        "{static_count:?}"
    );

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 1; bits <<= 16 + 16; bits }",
    );
    let static_expression = f.run(&["analyze-project"]);
    assert!(!static_expression.status.success(), "{static_expression:?}");
    assert!(
        String::from_utf8_lossy(&static_expression.stderr).contains("LE003"),
        "{static_expression:?}"
    );

    f.write(
        "src/main.mb",
        "fn count() -> u32 { 32 } fn main() -> u32 { var bits: u32 = 1; bits <<= count(); bits }",
    );
    let dynamic_count = f.run(&["run"]);
    assert!(!dynamic_count.status.success(), "{dynamic_count:?}");
    assert!(
        String::from_utf8_lossy(&dynamic_count.stderr).contains("RE007"),
        "{dynamic_count:?}"
    );
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "primitive-shl-assign-dynamic.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-shl-assign-dynamic.wasm"]);
    assert!(!artifact.status.success(), "{artifact:?}");
    assert!(
        String::from_utf8_lossy(&artifact.stderr).contains("RE007"),
        "{artifact:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shl/custom_rhs.mb"),
    );
    let custom_rhs = f.run(&["run"]);
    assert!(custom_rhs.status.success(), "{custom_rhs:?}");
    assert_eq!(custom_rhs.stdout, b"Result: u32(2)\n");
}

#[test]
fn user_defined_shr_assign_mutates_nominal_target_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='shr-assign'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/local_field_index.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: u32(7)\n");
    let build = f.run(&["build", "--core", "--output", "shr-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(7)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/early_return.mb"),
    );
    let early = f.run(&["run"]);
    assert!(early.status.success(), "{early:?}");
    assert_eq!(early.stdout, b"Result: u32(29)\n");
    let build = f.run(&["build", "--core", "--output", "shr-assign-early.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-assign-early.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(29)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/overlapping_loan.mb"),
    );
    let alias = f.run(&["ownership-project"]);
    assert!(!alias.status.success(), "{alias:?}");
    assert!(
        String::from_utf8_lossy(&alias.stderr).contains("while it is shared"),
        "{alias:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/disjoint_elements.mb"),
    );
    let disjoint = f.run(&["run"]);
    assert!(disjoint.status.success(), "{disjoint:?}");
    assert_eq!(disjoint.stdout, b"Result: u32(4)\n");
    let build = f.run(&["build", "--core", "--output", "shr-assign-disjoint.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-assign-disjoint.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(4)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/bounds_skipped_on_return.mb"),
    );
    let out_of_bounds = f.run(&["run"]);
    assert!(!out_of_bounds.status.success(), "{out_of_bounds:?}");
    assert!(
        String::from_utf8_lossy(&out_of_bounds.stderr).contains("RE007"),
        "{out_of_bounds:?}"
    );
    let build = f.run(&["build", "--core", "--output", "shr-assign-oob.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-assign-oob.wasm"]);
    assert!(!artifact.status.success(), "{artifact:?}");
    assert!(
        String::from_utf8_lossy(&artifact.stderr).contains("RE007"),
        "{artifact:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/missing_implementation.mb"),
    );
    let missing = f.run(&["analyze-project"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("no visible ShrAssign implementation"),
        "{missing:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/wrong_rhs.mb"),
    );
    let wrong_rhs = f.run(&["analyze-project"]);
    assert!(!wrong_rhs.status.success(), "{wrong_rhs:?}");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/generic_constraint.mb"),
    );
    let generic = f.run(&["run"]);
    assert!(generic.status.success(), "{generic:?}");
    assert_eq!(generic.stdout, b"Result: u32(8)\n");
    let build = f.run(&["build", "--core", "--output", "shr-assign-generic.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "shr-assign-generic.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(8)\n");

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/missing_generic_evidence.mb"),
    );
    let missing_evidence = f.run(&["analyze-project"]);
    assert!(!missing_evidence.status.success(), "{missing_evidence:?}");
    assert!(
        String::from_utf8_lossy(&missing_evidence.stderr)
            .contains("no visible implementation of 'core::ops::ShrAssign'"),
        "{missing_evidence:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/shr/inactive_extension_module.mb"),
    );
    let inactive = f.run(&["analyze-project"]);
    assert!(!inactive.status.success(), "{inactive:?}");
    assert!(
        String::from_utf8_lossy(&inactive.stderr).contains("no visible ShrAssign implementation"),
        "{inactive:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/inactive_extension.mb"),
    );
    f.write(
        "src/other.mb",
        include_str!("../fixtures/cli/compound_assign/shr/private_extension_module.mb"),
    );
    let private = f.run(&["analyze-project"]);
    assert!(!private.status.success(), "{private:?}");
    assert!(
        String::from_utf8_lossy(&private.stderr).contains("ShrAssign"),
        "{private:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/ambiguous_extension.mb"),
    );
    let ambiguous = f.run(&["analyze-project"]);
    assert!(!ambiguous.status.success(), "{ambiguous:?}");
    assert!(
        String::from_utf8_lossy(&ambiguous.stderr).contains("ambiguous"),
        "{ambiguous:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/malformed_implementation.mb"),
    );
    let malformed = f.run(&["analyze-project"]);
    assert!(!malformed.status.success(), "{malformed:?}");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 10; bits >>= 3; bits }",
    );
    let primitive = f.run(&["run"]);
    assert!(primitive.status.success(), "{primitive:?}");
    assert_eq!(primitive.stdout, b"Result: u32(1)\n");
    let build = f.run(&["build", "--core", "--output", "primitive-shr-assign.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-shr-assign.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(1)\n");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 1; bits >>= 0; bits >>= 31; bits }",
    );
    let boundaries = f.run(&["run"]);
    assert!(boundaries.status.success(), "{boundaries:?}");
    assert_eq!(boundaries.stdout, b"Result: u32(0)\n");
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "primitive-shr-assign-boundaries.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-shr-assign-boundaries.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(0)\n");

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 1; bits >>= 32; bits }",
    );
    let static_count = f.run(&["analyze-project"]);
    assert!(!static_count.status.success(), "{static_count:?}");
    assert!(
        String::from_utf8_lossy(&static_count.stderr).contains("LE003"),
        "{static_count:?}"
    );

    f.write(
        "src/main.mb",
        "fn main() -> u32 { var bits: u32 = 1; bits >>= 16 + 16; bits }",
    );
    let static_expression = f.run(&["analyze-project"]);
    assert!(!static_expression.status.success(), "{static_expression:?}");
    assert!(
        String::from_utf8_lossy(&static_expression.stderr).contains("LE003"),
        "{static_expression:?}"
    );

    f.write(
        "src/main.mb",
        "fn count() -> u32 { 32 } fn main() -> u32 { var bits: u32 = 1; bits >>= count(); bits }",
    );
    let dynamic_count = f.run(&["run"]);
    assert!(!dynamic_count.status.success(), "{dynamic_count:?}");
    assert!(
        String::from_utf8_lossy(&dynamic_count.stderr).contains("RE007"),
        "{dynamic_count:?}"
    );
    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "primitive-shr-assign-dynamic.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "primitive-shr-assign-dynamic.wasm"]);
    assert!(!artifact.status.success(), "{artifact:?}");
    assert!(
        String::from_utf8_lossy(&artifact.stderr).contains("RE007"),
        "{artifact:?}"
    );

    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/compound_assign/shr/custom_rhs.mb"),
    );
    let custom_rhs = f.run(&["run"]);
    assert!(custom_rhs.status.success(), "{custom_rhs:?}");
    assert_eq!(custom_rhs.stdout, b"Result: u32(2)\n");
}
