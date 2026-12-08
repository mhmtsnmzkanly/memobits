use memobits_diagnostics::{SourceId, Span};
use memobits_ir::*;

pub fn span() -> Span {
    Span {
        source: SourceId(0),
        start: 0,
        end: 1,
    }
}
pub fn i32_ty() -> Type {
    Type::Primitive(Primitive::I32)
}
pub fn bool_ty() -> Type {
    Type::Primitive(Primitive::Bool)
}
pub fn operand(source: Source, mode: UseMode) -> Operand {
    Operand {
        source,
        mode,
        span: Some(span()),
    }
}
pub fn function() -> Function {
    Function {
        path: CanonicalFunction {
            package: "test".into(),
            module: vec!["main".into()],
            name: "main".into(),
        },
        span: span(),
        signature: Signature {
            parameters: vec![],
            result: Box::new(i32_ty()),
            borrowed_result_source: None,
        },
        parameter_locals: vec![],
        locals: vec![],
        values: vec![i32_ty()],
        blocks: vec![Block {
            parameters: vec![],
            instructions: vec![Instruction {
                span: Some(span()),
                output: Some(ValueId(0)),
                kind: InstructionKind::Constant(Constant::Integer("42".into())),
            }],
            terminator: Terminator {
                span: Some(span()),
                kind: TerminatorKind::Return(Some(operand(
                    Source::Value(ValueId(0)),
                    UseMode::Consume,
                ))),
            },
        }],
        entry: BlockId(0),
    }
}

pub fn messages(f: Function) -> Vec<String> {
    Program {
        functions: vec![f],
        ..Program::default()
    }
    .validate()
    .err()
    .unwrap_or_default()
    .into_iter()
    .map(|error| error.message)
    .collect()
}

pub fn ins(output: Option<u32>, kind: InstructionKind) -> Instruction {
    Instruction {
        span: Some(span()),
        output: output.map(ValueId),
        kind,
    }
}
pub fn val(id: u32, mode: UseMode) -> Operand {
    operand(Source::Value(ValueId(id)), mode)
}
pub fn loc(id: u32, mode: UseMode) -> Operand {
    operand(Source::Local(LocalId(id)), mode)
}

pub fn has(errors: &[String], needle: &str) -> bool {
    errors.iter().any(|e| e.contains(needle))
}
