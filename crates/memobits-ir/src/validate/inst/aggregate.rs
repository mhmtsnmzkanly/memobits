use super::memory::use_mode_for_access;
use crate::ids::{BlockId, FunctionId};
use crate::inst::{Instruction, InstructionKind};
use crate::ops::{ArrayInit, Source, UseMode};
use crate::owner_model;
use crate::program::{Function, Program, ValidationError};
use crate::types::{Primitive, Type, TypeDef, TypeDefKind};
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
        InstructionKind::EndStructLocal { local } => {
            if instruction.output.is_some()
                || !function
                    .locals
                    .get(local.0 as usize)
                    .is_some_and(|local| owner_model::owns_string_aggregate(program, &local.ty))
            {
                let message = function.locals.get(local.0 as usize).map_or(
                    "struct scope exit requires a String-owning struct local and no output",
                    |binding| match &binding.ty {
                        Type::Enum(_) => {
                            "enum scope exit requires a String-owning enum local and no output"
                        }
                        _ => {
                            "struct scope exit requires a String-owning struct local and no output"
                        }
                    },
                );
                push(errors, id, Some(block), message);
            }
        }
        InstructionKind::ArrayNew { init } => {
            let operand_types = match init {
                ArrayInit::Elements(elements) => elements
                    .iter()
                    .map(|operand| {
                        let actual = operand_type(program, function, operand, errors, id, block);
                        if operand.mode != UseMode::Consume {
                            push(
                                errors,
                                id,
                                Some(block),
                                "array element operand must be consumed",
                            );
                        }
                        actual
                    })
                    .collect::<Vec<_>>(),
                ArrayInit::Zeroed => Vec::new(),
            };
            match out {
                None => push(
                    errors,
                    id,
                    Some(block),
                    "array creation requires an output value",
                ),
                Some(Type::Array { element, len }) => match init {
                    ArrayInit::Elements(elements) => {
                        if elements.len() != *len as usize {
                            push(
                                errors,
                                id,
                                Some(block),
                                "array literal length differs from output array length",
                            );
                        }
                        if operand_types
                            .iter()
                            .flatten()
                            .any(|actual| actual != element.as_ref())
                        {
                            push(
                                errors,
                                id,
                                Some(block),
                                "array element type differs from output array element type",
                            );
                        }
                    }
                    ArrayInit::Zeroed => {}
                },
                Some(_) => push(
                    errors,
                    id,
                    Some(block),
                    "array creation output must have an array type",
                ),
            }
        }
        InstructionKind::StructNew { ty, fields } => {
            let operand_types = fields
                .iter()
                .map(|operand| {
                    let actual = operand_type(program, function, operand, errors, id, block);
                    if operand.mode != UseMode::Consume {
                        push(
                            errors,
                            id,
                            Some(block),
                            "struct field operand must be consumed",
                        );
                    }
                    actual
                })
                .collect::<Vec<_>>();
            if out.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "struct creation requires an output value",
                );
            }
            if out.is_some_and(|output| output != &Type::Struct(*ty)) {
                push(
                    errors,
                    id,
                    Some(block),
                    "struct creation output must have the created struct type",
                );
            }
            match program.types.get(ty.0 as usize) {
                None => push(
                    errors,
                    id,
                    Some(block),
                    format!("struct type {:?} is out of range", ty),
                ),
                Some(TypeDef {
                    kind: TypeDefKind::Enum { .. },
                    ..
                }) => push(
                    errors,
                    id,
                    Some(block),
                    format!("struct creation names enum type {:?}", ty),
                ),
                Some(TypeDef {
                    kind: TypeDefKind::Struct { fields: declared },
                    ..
                }) => {
                    if declared.len() != fields.len() {
                        push(
                            errors,
                            id,
                            Some(block),
                            "struct creation operand count differs from the field count",
                        );
                    }
                    if operand_types
                        .iter()
                        .zip(declared)
                        .any(|(actual, field)| actual.as_ref().is_some_and(|a| a != &field.ty))
                    {
                        push(
                            errors,
                            id,
                            Some(block),
                            "struct field operand type differs from the declared field type",
                        );
                    }
                }
            }
        }
        InstructionKind::EnumNew {
            ty,
            variant,
            payload,
        } => {
            let operand_types = payload
                .iter()
                .map(|operand| {
                    let actual = operand_type(program, function, operand, errors, id, block);
                    if operand.mode != UseMode::Consume {
                        push(
                            errors,
                            id,
                            Some(block),
                            "enum payload operand must be consumed",
                        );
                    }
                    actual
                })
                .collect::<Vec<_>>();
            if out.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "enum creation requires an output value",
                );
            }
            if out.is_some_and(|output| output != &Type::Enum(*ty)) {
                push(
                    errors,
                    id,
                    Some(block),
                    "enum creation output must have the created enum type",
                );
            }
            match program.types.get(ty.0 as usize) {
                None => push(
                    errors,
                    id,
                    Some(block),
                    format!("enum type {:?} is out of range", ty),
                ),
                Some(TypeDef {
                    kind: TypeDefKind::Struct { .. },
                    ..
                }) => push(
                    errors,
                    id,
                    Some(block),
                    format!("enum creation names struct type {:?}", ty),
                ),
                Some(TypeDef {
                    kind: TypeDefKind::Enum { variants },
                    ..
                }) => match variants.get(*variant as usize) {
                    None => push(
                        errors,
                        id,
                        Some(block),
                        format!("variant index {variant} is out of range"),
                    ),
                    Some(declared) => {
                        if declared.payload.len() != payload.len() {
                            push(
                                errors,
                                id,
                                Some(block),
                                "enum creation operand count differs from the variant's payload",
                            );
                        }
                        if operand_types
                            .iter()
                            .zip(&declared.payload)
                            .any(|(actual, ty)| actual.as_ref().is_some_and(|a| a != ty))
                        {
                            push(
                                errors,
                                id,
                                Some(block),
                                "enum payload operand type differs from the declared payload type",
                            );
                        }
                    }
                },
            }
        }
        InstructionKind::Extract { base, field } => {
            let actual = operand_type(program, function, base, errors, id, block);
            if base.mode == UseMode::Borrow || base.mode == UseMode::Share {
                push(
                    errors,
                    id,
                    Some(block),
                    "field extraction base must be read or consumed",
                );
            }
            let field_type = match actual {
                Some(Type::Struct(type_id)) => match program.types.get(type_id.0 as usize) {
                    Some(TypeDef {
                        kind: TypeDefKind::Struct { fields },
                        ..
                    }) => match fields.get(*field as usize) {
                        Some(declared) => Some(declared.ty.clone()),
                        None => {
                            push(
                                errors,
                                id,
                                Some(block),
                                format!("field index {field} is out of range"),
                            );
                            None
                        }
                    },
                    Some(TypeDef {
                        kind: TypeDefKind::Enum { .. },
                        ..
                    }) => {
                        push(
                            errors,
                            id,
                            Some(block),
                            format!("struct type {:?} names an enum", type_id),
                        );
                        None
                    }
                    None => {
                        push(
                            errors,
                            id,
                            Some(block),
                            format!("struct type {:?} is out of range", type_id),
                        );
                        None
                    }
                },
                Some(_) => {
                    push(
                        errors,
                        id,
                        Some(block),
                        "field extraction base must be a struct owner",
                    );
                    None
                }
                None => None,
            };
            match (out, field_type) {
                (None, _) => push(
                    errors,
                    id,
                    Some(block),
                    "field extraction requires an output value",
                ),
                (Some(output), Some(expected)) if output != &expected => push(
                    errors,
                    id,
                    Some(block),
                    "field extraction output differs from the field type",
                ),
                _ => {}
            }
        }
        InstructionKind::EnumTag { base } => {
            let actual = operand_type(program, function, base, errors, id, block);
            let enum_type = match (&actual, base.mode) {
                (Some(Type::Enum(type_id)), UseMode::Read) => Some(*type_id),
                (Some(Type::Reference { access, inner }), mode)
                    if matches!(inner.as_ref(), Type::Enum(_))
                        && (use_mode_for_access(*access) == Some(mode)
                            || mode == UseMode::Borrow) =>
                {
                    match inner.as_ref() {
                        Type::Enum(type_id) => Some(*type_id),
                        _ => None,
                    }
                }
                (None, _) => None,
                _ => {
                    push(
                        errors,
                        id,
                        Some(block),
                        "enum tag base must be an enum owner read, or a reference to an enum",
                    );
                    None
                }
            };
            if let Some(type_id) = enum_type {
                if !matches!(
                    program.types.get(type_id.0 as usize),
                    Some(TypeDef {
                        kind: TypeDefKind::Enum { .. },
                        ..
                    })
                ) {
                    push(
                        errors,
                        id,
                        Some(block),
                        format!("enum tag type {:?} does not name an enum", type_id),
                    );
                }
            }
            if out != Some(&Type::Primitive(Primitive::U32)) {
                push(errors, id, Some(block), "enum tag output must be u32");
            }
        }
        InstructionKind::VariantExtract {
            base,
            variant,
            field,
        } => {
            let actual = operand_type(program, function, base, errors, id, block);
            if base.mode == UseMode::Borrow || base.mode == UseMode::Share {
                push(
                    errors,
                    id,
                    Some(block),
                    "variant extraction base must be read or consumed",
                );
            }
            let payload_type = match actual {
                Some(Type::Enum(type_id)) => match program.types.get(type_id.0 as usize) {
                    Some(TypeDef {
                        kind: TypeDefKind::Enum { variants },
                        ..
                    }) => match variants.get(*variant as usize) {
                        None => {
                            push(
                                errors,
                                id,
                                Some(block),
                                format!("variant index {variant} is out of range"),
                            );
                            None
                        }
                        Some(declared) => match declared.payload.get(*field as usize) {
                            None => {
                                push(
                                    errors,
                                    id,
                                    Some(block),
                                    format!("payload index {field} is out of range"),
                                );
                                None
                            }
                            Some(ty) => Some(ty.clone()),
                        },
                    },
                    _ => {
                        push(
                            errors,
                            id,
                            Some(block),
                            format!("enum type {:?} is out of range or names a struct", type_id),
                        );
                        None
                    }
                },
                Some(_) => {
                    push(
                        errors,
                        id,
                        Some(block),
                        "variant extraction base must be an enum owner",
                    );
                    None
                }
                None => None,
            };
            if matches!(payload_type, Some(Type::Reference { .. })) && base.mode != UseMode::Consume
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "extracting a borrow Option payload must consume the wrapper",
                );
            }
            // A String payload may be read out by a non-final extraction when a
            // later extraction of the same owner local consumes the enum cell.
            let consumed_later = matches!(base.source, Source::Local(owner)
                if function.blocks.get(block.0 as usize).is_some_and(|candidate|
                    candidate.instructions.iter().any(|later| matches!(&later.kind,
                        InstructionKind::VariantExtract { base: later_base, .. }
                            if later_base.source == Source::Local(owner)
                                && later_base.mode == UseMode::Consume))));
            if payload_type == Some(Type::String)
                && base.mode != UseMode::Consume
                && !consumed_later
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "String enum payloads require a consuming match",
                );
            }
            match (out, payload_type) {
                (None, _) => push(
                    errors,
                    id,
                    Some(block),
                    "variant extraction requires an output value",
                ),
                (Some(output), Some(expected)) if output != &expected => push(
                    errors,
                    id,
                    Some(block),
                    "variant extraction output differs from the payload type",
                ),
                _ => {}
            }
        }
        _ => unreachable!("handled by another instruction validator"),
    }
}

/// An aggregate `Extract` that only reads its base must be followed, in the
/// same block, by an instruction that consumes the base. This keeps whole-value
/// destructuring the only way an aggregate leaves a struct.
pub(crate) fn validate_extract_consumption(
    function: &Function,
    rest: &[Instruction],
    errors: &mut Vec<ValidationError>,
    id: FunctionId,
    block: BlockId,
) {
    let Some((base, output)) = (match rest.first() {
        Some(Instruction {
            kind:
                InstructionKind::Extract { base, .. } | InstructionKind::VariantExtract { base, .. },
            output: Some(output),
            ..
        }) => Some((base, output)),
        _ => None,
    }) else {
        return;
    };
    let aggregate = function.values.get(output.0 as usize).is_some_and(|ty| {
        matches!(
            ty,
            Type::String | Type::Array { .. } | Type::Struct(_) | Type::Enum(_)
        )
    });
    if !aggregate || base.mode == UseMode::Consume {
        return;
    }
    let consumed = rest[1..].iter().any(|later| match &later.kind {
        InstructionKind::Extract { base: other, .. }
        | InstructionKind::VariantExtract { base: other, .. } => {
            other.source == base.source && other.mode == UseMode::Consume
        }
        InstructionKind::Capture(operand) => {
            operand.source == base.source && operand.mode == UseMode::Consume
        }
        _ => false,
    });
    if !consumed {
        push(
            errors,
            id,
            Some(block),
            "aggregate field extraction must be followed by a consuming use of the whole value in the same block",
        );
    }
}
