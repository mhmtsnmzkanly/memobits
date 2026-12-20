//! Corrupt one invariant at a time after lowering and before emission.
use memobits_compiler::{emit, Output};
use memobits_ir::{BlockId, FunctionId, InstructionKind, Primitive, Program, Type};

fn fixture() -> Program {
    let parsed = memobits_syntax::parse(
        memobits_diagnostics::SourceId(1),
        r#"type Item { n: i32 } fn main() -> i32 { let s := "a".concat("b"); s.len() as i32 }"#,
    );
    let program =
        memobits_analysis::lower_module(&parsed.module, "fixture", &["main".into()]).unwrap();
    assert!(memobits_ownership::check_ownership(&program).is_empty());
    program
}

#[test]
fn malformed_revisions_fail_deterministically_before_emission() {
    let program = fixture();
    let corruptions: &[fn(&mut Program)] = &[
        |p| p.types[0].span.start = usize::MAX,
        |p| p.functions[0].entry = BlockId(u32::MAX),
        |p| *p.functions[0].signature.result = Type::Primitive(Primitive::Bool),
        |p| {
            p.functions[0].blocks[0]
                .instructions
                .retain(|i| !i.kind.is_cleanup())
        },
        |p| p.functions[0].span.start = usize::MAX,
        |p| p.functions[0].locals[0].span.start = usize::MAX,
        |p| {
            p.functions[0].blocks[0].instructions[0]
                .span
                .as_mut()
                .unwrap()
                .start = usize::MAX
        },
        |p| {
            p.functions[0].blocks[0]
                .terminator
                .span
                .as_mut()
                .unwrap()
                .start = usize::MAX
        },
        |p| {
            let block = &mut p.functions[0].blocks[0];
            if let memobits_ir::TerminatorKind::Return(Some(value)) = &mut block.terminator.kind {
                value.span.as_mut().unwrap().start = usize::MAX;
            } else {
                panic!("expected a return");
            }
        },
    ];
    for (i, corrupt) in corruptions.iter().enumerate() {
        let mut invalid = program.clone();
        corrupt(&mut invalid);
        assert!(invalid.validate().is_err(), "mutation {i}");
        let errors = || {
            emit(
                &invalid,
                Output::Application(FunctionId(0)),
                &Default::default(),
                false,
            )
            .err()
            .unwrap()
        };
        assert_eq!(errors(), errors());
    }
    assert!(program.functions[0].blocks[0]
        .instructions
        .iter()
        .any(|i| matches!(i.kind, InstructionKind::EndStringLocal { .. })));
}

#[test]
fn a_valid_shape_does_not_authorize_a_second_move_at_emission() {
    let parsed = memobits_syntax::parse(
        memobits_diagnostics::SourceId(1),
        r#"fn main() -> i32 { let s := "a".concat("b"); let moved := s; s.len() as i32 }"#,
    );
    let program =
        memobits_analysis::lower_module(&parsed.module, "fixture", &["main".into()]).unwrap();
    program.validate().unwrap();
    let diagnostics = memobits_ownership::check_ownership(&program);
    assert!(
        diagnostics.iter().any(|d| d.code.to_string() == "BE001"),
        "{diagnostics:?}"
    );
    let exports = std::collections::BTreeMap::from([("main".to_string(), FunctionId(0))]);
    for component in [false, true] {
        for output in [
            Output::Application(FunctionId(0)),
            Output::Library(&exports),
        ] {
            let Err(errors) = emit(&program, output, &Default::default(), component) else {
                panic!("emission must refuse invalid ownership");
            };
            assert_eq!(errors, diagnostics);
        }
    }
}
