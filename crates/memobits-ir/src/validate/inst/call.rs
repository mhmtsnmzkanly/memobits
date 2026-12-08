use crate::ids::{BlockId, FunctionId};
use crate::inst::{Instruction, InstructionKind};
use crate::ops::{Source, UseMode};
use crate::program::{Function, Program, ValidationError};
use crate::types::{Access, Signature, Type, TypeDefKind};
use crate::validate::{operand_type, push};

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
        InstructionKind::ClosureNew {
            function: target,
            captures,
        } => {
            let argument_types = captures
                .iter()
                .map(|capture| operand_type(program, function, capture, errors, id, block))
                .collect::<Vec<_>>();
            match program.functions.get(target.0 as usize) {
                None => push(errors, id, Some(block), "closure function is out of range"),
                Some(lifted) => {
                    let parameters = &lifted.signature.parameters;
                    if captures.is_empty() || captures.len() > parameters.len() {
                        push(
                            errors,
                            id,
                            Some(block),
                            "closure capture count differs from the closure function's parameters",
                        );
                    } else {
                        let declared = parameters.len() - captures.len();
                        let value_signature = Signature {
                            parameters: parameters[..declared].to_vec(),
                            result: lifted.signature.result.clone(),
                            borrowed_result_source: None,
                        };
                        if out != Some(&Type::Function(value_signature)) {
                            push(
                                errors,
                                id,
                                Some(block),
                                "closure value type differs from the closure function's declared signature",
                            );
                        }
                        for ((capture, actual), parameter) in captures
                            .iter()
                            .zip(argument_types)
                            .zip(&parameters[declared..])
                        {
                            let type_matches = actual.as_ref().is_some_and(|actual| {
                                match (parameter.access, actual) {
                                    (Access::Borrow, Type::Reference { access, inner }) => {
                                        matches!(access, Access::Borrow | Access::Share)
                                            && inner.as_ref() == &parameter.ty
                                    }
                                    (
                                        Access::Share,
                                        Type::Reference {
                                            access: Access::Share,
                                            inner,
                                        },
                                    ) => inner.as_ref() == &parameter.ty,
                                    _ => false,
                                }
                            });
                            if !type_matches {
                                push(
                                    errors,
                                    id,
                                    Some(block),
                                    "closure capture type or reference access differs from the capture parameter",
                                );
                            }
                            let expected_mode = match parameter.access {
                                Access::Share => UseMode::Share,
                                _ => UseMode::Borrow,
                            };
                            if capture.mode != expected_mode {
                                push(
                                    errors,
                                    id,
                                    Some(block),
                                    "closure capture use mode differs from the capture parameter access",
                                );
                            }
                        }
                    }
                }
            }
            if out.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "closure creation requires an output value",
                );
            }
        }
        InstructionKind::ClosureOwned {
            function: target,
            env,
            enum_ty,
            variant,
            ..
        } => {
            let env_type = operand_type(program, function, env, errors, id, block);
            let payload = match program.types.get(enum_ty.0 as usize).map(|ty| &ty.kind) {
                Some(TypeDefKind::Enum { variants }) => {
                    variants.get(*variant as usize).map(|v| v.payload.clone())
                }
                _ => None,
            };
            match (program.functions.get(target.0 as usize), payload) {
                (Some(lifted), Some(payload))
                    if payload.len() <= lifted.signature.parameters.len() =>
                {
                    let parameters = &lifted.signature.parameters;
                    let declared = parameters.len() - payload.len();
                    let value_signature = Signature {
                        parameters: parameters[..declared].to_vec(),
                        result: lifted.signature.result.clone(),
                        borrowed_result_source: None,
                    };
                    if out != Some(&Type::Function(value_signature)) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "owned closure value type differs from the closure function's declared signature",
                        );
                    }
                    for (parameter, field) in parameters[declared..].iter().zip(&payload) {
                        let matches_field = parameter.ty == *field
                            && matches!(parameter.access, Access::Borrow | Access::Share);
                        if !matches_field {
                            push(
                                errors,
                                id,
                                Some(block),
                                "owned closure capture parameter differs from the environment field",
                            );
                        }
                    }
                }
                _ => push(
                    errors,
                    id,
                    Some(block),
                    "owned closure function or environment variant is out of range",
                ),
            }
            if env_type.as_ref() != Some(&Type::Box(Box::new(Type::Enum(*enum_ty)))) {
                push(
                    errors,
                    id,
                    Some(block),
                    "owned closure environment must be a Box of its environment enum",
                );
            }
        }
        InstructionKind::Call { callee, arguments } => {
            let callee_type = operand_type(program, function, callee, errors, id, block);
            let argument_types = arguments
                .iter()
                .map(|arg| operand_type(program, function, arg, errors, id, block))
                .collect::<Vec<_>>();
            if out.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "call requires an output value, including Unit calls",
                );
            }
            match callee_type {
                Some(Type::Function(signature)) => {
                    if signature.parameters.len() != arguments.len() {
                        push(
                            errors,
                            id,
                            Some(block),
                            "call argument count differs from signature",
                        );
                    }
                    for ((arg, actual), parameter) in arguments
                        .iter()
                        .zip(argument_types)
                        .zip(&signature.parameters)
                    {
                        if matches!(parameter.ty, Type::List(_) | Type::Box(_))
                            && parameter.access == Access::Owned
                            && !matches!(arg.source, Source::Local(_))
                        {
                            push(
                                errors,
                                id,
                                Some(block),
                                "owned List arguments require a named whole local",
                            );
                        }
                        // Internal direct calls pass the original reference address.
                        let pointee_matches = |inner: &Type| {
                            inner == &parameter.ty
                                || matches!(callee.source, Source::Function(_))
                                    && program.has_error_ancestor(inner, &parameter.ty)
                        };
                        let type_matches = actual.as_ref().is_some_and(|actual| {
                            match (parameter.access, actual) {
                                (Access::Owned, actual) => actual == &parameter.ty,
                                (Access::Borrow, Type::Reference { access, inner }) => {
                                    matches!(access, Access::Borrow | Access::Share)
                                        && pointee_matches(inner)
                                }
                                (
                                    Access::Share,
                                    Type::Reference {
                                        access: Access::Share,
                                        inner,
                                    },
                                ) => pointee_matches(inner),
                                _ => false,
                            }
                        });
                        if !type_matches {
                            push(
                                errors,
                                id,
                                Some(block),
                                "call argument type or reference access differs from parameter",
                            );
                        }
                        let expected_mode = match parameter.access {
                            Access::Owned => UseMode::Consume,
                            Access::Borrow => UseMode::Borrow,
                            Access::Share => UseMode::Share,
                        };
                        if arg.mode != expected_mode {
                            push(
                                errors,
                                id,
                                Some(block),
                                "call argument use mode differs from parameter access",
                            );
                        }
                    }
                    if out.is_some_and(|ty| ty != signature.result.as_ref()) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "call result type differs from signature",
                        );
                    }
                }
                Some(_) => push(errors, id, Some(block), "call target is not a function"),
                None => {}
            }
        }
        _ => unreachable!("handled by another instruction validator"),
    }
}
