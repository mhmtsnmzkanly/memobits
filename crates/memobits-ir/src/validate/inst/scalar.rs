use crate::ids::{BlockId, FunctionId};
use crate::inst::{Instruction, InstructionKind};
use crate::ops::{BinaryOp, Constant, Source, UnaryOp, UseMode};
use crate::program::{Function, Program, ValidationError};
use crate::types::{
    is_integer, is_numeric, is_signed_integer, primitive_name, Primitive, Type, TypeDef,
    TypeDefKind,
};
use crate::validate::{operand_type, push};

fn valid_core(
    op: memobits_core::CoreOperation,
    receiver: &Type,
    argument: Option<&Type>,
    output: &Type,
) -> bool {
    let u32_ty = Type::Primitive(Primitive::U32);
    let resolve = |scalar| match scalar {
        memobits_core::Scalar::U32 => &u32_ty,
        memobits_core::Scalar::Receiver => receiver,
    };
    is_integer(receiver)
        && op.parameter().map(resolve) == argument
        && resolve(op.result()) == output
}

pub(super) fn validate(
    program: &Program,
    function: &Function,
    instruction: &Instruction,
    out: Option<&Type>,
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) {
    match &instruction.kind {
        InstructionKind::CharFromU32 { value } => {
            let input = operand_type(program, function, value, errors, id, block);
            if input.is_some_and(|ty| ty != Type::Primitive(Primitive::U32)) {
                push(
                    errors,
                    id,
                    Some(block),
                    "char::from_u32 requires a u32 operand",
                );
            }
            let valid = matches!(out, Some(Type::Enum(option))
                if program.types.get(option.0 as usize)
                    .is_some_and(|ty| ty.is_scalar_option("char?", Primitive::Char)));
            if !valid {
                push(
                    errors,
                    id,
                    Some(block),
                    "char::from_u32 requires a char? output",
                );
            }
        }
        InstructionKind::Assert { condition } => {
            let ty = operand_type(program, function, condition, errors, id, block);
            if instruction.output.is_some()
                || condition.mode == UseMode::Consume
                || ty != Some(Type::Primitive(Primitive::Bool))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "assert requires a non-consumed bool condition and no output",
                );
            }
        }
        InstructionKind::DropLocal { value } => {
            let ty = operand_type(program, function, value, errors, id, block);
            if instruction.output.is_some()
                || value.mode != UseMode::Consume
                || !matches!(value.source, Source::Local(_))
                || !matches!(ty, Some(Type::String | Type::List(_) | Type::Box(_)))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "drop requires a consumed String or primitive List local and no output",
                );
            }
        }
        InstructionKind::Constant(value) => {
            if out.is_none() {
                push(errors, id, Some(block), "constant requires an output value");
            }
            let okay = matches!(
                (value, out),
                (
                    Constant::Integer(_),
                    Some(Type::Primitive(
                        Primitive::I8
                            | Primitive::I16
                            | Primitive::I32
                            | Primitive::I64
                            | Primitive::U8
                            | Primitive::U16
                            | Primitive::U32
                            | Primitive::U64
                            | Primitive::Char,
                    )),
                ) | (
                    Constant::Float(_),
                    Some(Type::Primitive(Primitive::F32 | Primitive::F64))
                ) | (Constant::Bool(_), Some(Type::Primitive(Primitive::Bool)))
                    | (Constant::Unit, Some(Type::Primitive(Primitive::Unit)))
                    | (Constant::String(_), Some(Type::String))
                    | (Constant::Bytes(_), Some(Type::EmbeddedBytes))
            );
            let valid_char = match (value, out) {
                (Constant::Integer(text), Some(Type::Primitive(Primitive::Char))) => {
                    text.parse::<u32>().ok().and_then(char::from_u32).is_some()
                }
                _ => true,
            };
            let okay = okay
                || match (value, out) {
                    (Constant::Function(target), Some(Type::Function(signature))) => program
                        .functions
                        .get(target.0 as usize)
                        .is_some_and(|function| &function.signature == signature),
                    _ => false,
                };
            if out.is_some() && (!okay || !valid_char) {
                push(
                    errors,
                    id,
                    Some(block),
                    "constant output type is incompatible",
                );
            }
        }
        InstructionKind::Capture(operand) => {
            let input = operand_type(program, function, operand, errors, id, block);
            if input
                .as_ref()
                .is_some_and(|ty| program.is_borrow_option(ty))
                && operand.mode != UseMode::Consume
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "borrow Option capture must consume its operand",
                );
            }
            if out.is_none() {
                push(errors, id, Some(block), "capture requires an output value");
            }
            if input
                .as_ref()
                .zip(out)
                .is_some_and(|(input, output)| input != output)
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "capture output type differs from operand type",
                );
            }
        }
        InstructionKind::Copy { source } => {
            let input = operand_type(program, function, source, errors, id, block);
            if out.is_none() {
                push(errors, id, Some(block), "copy requires an output value");
            }
            if source.mode != UseMode::Read {
                push(errors, id, Some(block), "copy must only read its source");
            }
            match &input {
                Some(Type::Primitive(Primitive::Unit)) | None => {
                    if input.is_some() {
                        push(
                            errors,
                            id,
                            Some(block),
                            "copy is available only for primitive values",
                        );
                    }
                }
                Some(Type::Primitive(_) | Type::Function(_) | Type::EmbeddedBytes) => {
                    if out.is_some_and(|output| Some(output) != input.as_ref()) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "copy output type differs from source type",
                        );
                    }
                }
                Some(Type::Reference { inner, .. })
                    if matches!(inner.as_ref(), Type::Enum(enum_id)
                        if matches!(program.types.get(enum_id.0 as usize),
                            Some(TypeDef { kind: TypeDefKind::Enum { variants }, .. })
                                if variants.iter().all(|variant| variant.payload.is_empty()))) =>
                {
                    if out.is_some_and(|output| output != inner.as_ref()) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "copy output type differs from the referenced enum",
                        );
                    }
                }
                Some(Type::Enum(enum_id))
                    if matches!(program.types.get(enum_id.0 as usize),
                        Some(TypeDef { kind: TypeDefKind::Enum { variants }, .. })
                            if variants.iter().all(|variant| variant.payload.is_empty())) =>
                {
                    if out.is_some_and(|output| Some(output) != input.as_ref()) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "copy output type differs from source type",
                        );
                    }
                }
                Some(_) => push(
                    errors,
                    id,
                    Some(block),
                    "copy is available only for primitive values",
                ),
            }
        }
        InstructionKind::Unary { op, operand } => {
            let input = operand_type(program, function, operand, errors, id, block);
            if out.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "unary instruction requires an output value",
                );
            }
            if let (Some(input), Some(output)) = (input, out) {
                let okay = match op {
                    UnaryOp::Not => input == Type::Primitive(Primitive::Bool) && output == &input,
                    UnaryOp::Plus | UnaryOp::Negate => is_numeric(&input) && output == &input,
                    UnaryOp::Complement => is_integer(&input) && output == &input,
                    UnaryOp::Absolute => is_signed_integer(&input) && output == &input,
                    UnaryOp::Float(op) => {
                        matches!(input, Type::Primitive(Primitive::F32 | Primitive::F64))
                            && if op.predicate() {
                                output == &Type::Primitive(Primitive::Bool)
                            } else {
                                output == &input
                            }
                    }
                    UnaryOp::Core(op) => valid_core(*op, &input, None, output),
                };
                if !okay {
                    push(
                        errors,
                        id,
                        Some(block),
                        "unary operand/output types are incompatible",
                    );
                }
            }
        }
        InstructionKind::Cast {
            value,
            source,
            target,
        } => {
            let input = operand_type(program, function, value, errors, id, block);
            let expected = Type::Primitive(*target);
            let numeric = |primitive: Primitive| {
                matches!(
                    primitive,
                    Primitive::I8
                        | Primitive::I16
                        | Primitive::I32
                        | Primitive::I64
                        | Primitive::U8
                        | Primitive::U16
                        | Primitive::U32
                        | Primitive::U64
                        | Primitive::F32
                        | Primitive::F64
                )
            };
            let valid_cast = (numeric(*source) && numeric(*target))
                || (*source == Primitive::Char && *target == Primitive::U32);
            if instruction.output.is_none()
                || !valid_cast
                || input != Some(Type::Primitive(*source))
                || out != Some(&expected)
                || value.mode != UseMode::Read
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "numeric cast source, target, or operand type is invalid",
                );
            }
        }
        InstructionKind::Binary { op, left, right } => {
            if matches!(op, BinaryOp::And | BinaryOp::Or) {
                push(
                    errors,
                    id,
                    Some(block),
                    "logical and/or must be represented with control flow to preserve short-circuit evaluation",
                );
            }
            let lhs = operand_type(program, function, left, errors, id, block);
            let rhs = operand_type(program, function, right, errors, id, block);
            if out.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "binary instruction requires an output value",
                );
            }
            if let (Some(lhs), Some(rhs), Some(output)) = (lhs, rhs, out) {
                let both = lhs == rhs;
                let bool_ty = Type::Primitive(Primitive::Bool);
                let okay = match op {
                    BinaryOp::Add | BinaryOp::Subtract | BinaryOp::Multiply | BinaryOp::Divide => {
                        both && is_numeric(&lhs) && output == &lhs
                    }
                    BinaryOp::Saturating(_) => both && is_integer(&lhs) && output == &lhs,
                    BinaryOp::ShiftLeft | BinaryOp::ShiftRight => {
                        is_integer(&lhs) && rhs == Type::Primitive(Primitive::U32) && output == &lhs
                    }
                    BinaryOp::Checked(checked) => {
                        let valid_argument = match checked.parameter() {
                            memobits_core::Scalar::Receiver => both,
                            memobits_core::Scalar::U32 => rhs == Type::Primitive(Primitive::U32),
                        };
                        valid_argument
                            && is_integer(&lhs)
                            && is_checked_option(program, &lhs, output)
                    }
                    BinaryOp::MultiplyOverflowed => both && is_integer(&lhs) && output == &bool_ty,
                    BinaryOp::Power => {
                        is_integer(&lhs) && rhs == Type::Primitive(Primitive::U32) && output == &lhs
                    }
                    BinaryOp::Core(op) => valid_core(*op, &lhs, Some(&rhs), output),
                    BinaryOp::Remainder => both && is_integer(&lhs) && output == &lhs,
                    BinaryOp::Less
                    | BinaryOp::LessEqual
                    | BinaryOp::Greater
                    | BinaryOp::GreaterEqual => both && is_numeric(&lhs) && output == &bool_ty,
                    BinaryOp::Equal | BinaryOp::NotEqual => {
                        both && (is_numeric(&lhs)
                            || lhs == bool_ty
                            || lhs == Type::Primitive(Primitive::Char))
                            && output == &bool_ty
                    }
                    BinaryOp::And | BinaryOp::Or => both && lhs == bool_ty && output == &bool_ty,
                };
                if !okay {
                    push(
                        errors,
                        id,
                        Some(block),
                        "binary operand/output types are incompatible",
                    );
                }
            }
        }
        InstructionKind::Assign {
            target,
            value,
            initialize,
        } => {
            if instruction.output.is_some() {
                push(
                    errors,
                    id,
                    Some(block),
                    "assignment cannot define an output value",
                );
            }
            let actual = operand_type(program, function, value, errors, id, block);
            if actual
                .as_ref()
                .is_some_and(|ty| program.is_borrow_option(ty))
                && (!initialize || value.mode != UseMode::Consume)
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "borrow Option assignment requires a consuming initialization",
                );
            }
            if matches!(actual, Some(Type::List(_) | Type::Box(_)))
                && (value.mode != UseMode::Consume
                    || !initialize
                        && function
                            .locals
                            .get(target.0 as usize)
                            .is_some_and(|local| !local.mutable))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "List assignment requires a consuming move and a mutable target for replacement",
                );
            }
            match function.locals.get(target.0 as usize) {
                None => push(
                    errors,
                    id,
                    Some(block),
                    format!("assignment target {:?} is out of range", target),
                ),
                Some(local) if actual.as_ref().is_some_and(|ty| ty != &local.ty) => push(
                    errors,
                    id,
                    Some(block),
                    "assignment value type differs from local type",
                ),
                _ => {}
            }
        }
        _ => unreachable!("handled by another instruction validator"),
    }
}

/// Whether `output` is the scalar option type `T?` of the integer type `lhs`.
fn is_checked_option(program: &Program, lhs: &Type, output: &Type) -> bool {
    let (Type::Primitive(payload), Type::Enum(id)) = (lhs, output) else {
        return false;
    };
    let name = format!("{}?", primitive_name(*payload));
    program
        .types
        .get(id.0 as usize)
        .is_some_and(|ty| ty.is_scalar_option(&name, *payload))
}

#[cfg(test)]
mod core_tests {
    use super::*;
    use memobits_core::{CoreRegistry, Method};

    #[test]
    fn reject_malformed_core_shapes_before_emission() {
        let i8_ty = Type::Primitive(Primitive::I8);
        let u32_ty = Type::Primitive(Primitive::U32);
        let bad = Type::Primitive(Primitive::F32);
        let inline = |name| match CoreRegistry::resolve(name) {
            Some(Method::Inline(op)) => op,
            _ => panic!("expected inline operation"),
        };
        let count = inline("leading_zeros");
        let rotate = inline("rotate_left");
        assert!(valid_core(count, &i8_ty, None, &u32_ty));
        assert!(!valid_core(count, &bad, None, &u32_ty));
        assert!(!valid_core(count, &i8_ty, None, &i8_ty));
        assert!(!valid_core(count, &i8_ty, Some(&u32_ty), &u32_ty));
        assert!(valid_core(rotate, &i8_ty, Some(&u32_ty), &i8_ty));
        assert!(!valid_core(rotate, &i8_ty, None, &i8_ty));
        assert!(!valid_core(rotate, &i8_ty, Some(&i8_ty), &i8_ty));
        assert!(!valid_core(rotate, &i8_ty, Some(&u32_ty), &u32_ty));
    }
}
