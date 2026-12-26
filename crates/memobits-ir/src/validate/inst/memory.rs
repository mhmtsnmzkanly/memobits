use crate::heap_strings::patterns::list_share_destination;
use crate::ids::{BlockId, FunctionId};
use crate::inst::{Instruction, InstructionKind};
use crate::ops::{Source, UseMode};
use crate::program::{Function, Program, ValidationError};
use crate::types::{is_integer, Access, Type, TypeDef, TypeDefKind};
use crate::validate::{operand_type, push};

pub(super) fn use_mode_for_access(access: Access) -> Option<UseMode> {
    match access {
        Access::Owned => None,
        Access::Borrow => Some(UseMode::Borrow),
        Access::Share => Some(UseMode::Share),
    }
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
        InstructionKind::Borrow { owner, access, .. } => {
            let actual = operand_type(program, function, owner, errors, id, block);
            if instruction.output.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "borrow requires an output reference",
                );
            }
            let expected_mode = use_mode_for_access(*access);
            if expected_mode.is_none() || owner.mode != expected_mode.unwrap() {
                push(
                    errors,
                    id,
                    Some(block),
                    "borrow operand mode does not match requested access",
                );
            }
            let borrowed_type = actual.and_then(|actual| match actual {
                Type::Reference {
                    access: owner_access,
                    inner,
                } => {
                    let permitted = match access {
                        Access::Owned => false,
                        Access::Borrow => {
                            matches!(owner_access, Access::Borrow | Access::Share)
                        }
                        Access::Share => owner_access == Access::Share,
                    };
                    if !permitted {
                        push(
                            errors,
                            id,
                            Some(block),
                            "borrow cannot strengthen reference access",
                        );
                    }
                    Some(*inner)
                }
                Type::List(_) | Type::Box(_)
                    if matches!(access, Access::Borrow | Access::Share)
                        && matches!(owner.source, Source::Local(_)) =>
                {
                    Some(actual)
                }
                // A function value is lent like a primitive (it is a scalar).
                Type::Primitive(_)
                | Type::Function(_)
                | Type::EmbeddedBytes
                | Type::String
                | Type::Array { .. }
                | Type::Struct(_)
                | Type::Enum(_)
                    if *access != Access::Owned =>
                {
                    Some(actual)
                }
                _ => {
                    push(
                        errors,
                        id,
                        Some(block),
                        "borrow source must be a primitive, array or struct owner or a reference",
                    );
                    None
                }
            });
            if let (Some(inner), Some(output)) = (borrowed_type, out) {
                let expected = Type::Reference {
                    access: *access,
                    inner: Box::new(inner),
                };
                if output != &expected {
                    push(
                        errors,
                        id,
                        Some(block),
                        "borrow output type is incompatible",
                    );
                }
            }
        }
        InstructionKind::ElementAddr {
            base,
            index,
            access,
            ..
        } => {
            let actual = operand_type(program, function, base, errors, id, block);
            let index_type = operand_type(program, function, index, errors, id, block);
            if instruction.output.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "element address requires an output reference",
                );
            }
            let expected_mode = use_mode_for_access(*access);
            if expected_mode.is_none() || base.mode != expected_mode.unwrap() {
                push(
                    errors,
                    id,
                    Some(block),
                    "element address base mode does not match requested access",
                );
            }
            if index.mode != UseMode::Read {
                push(
                    errors,
                    id,
                    Some(block),
                    "element address index must use Read mode",
                );
            }
            if index_type.is_some_and(|ty| !is_integer(&ty)) {
                push(
                    errors,
                    id,
                    Some(block),
                    "element address index must be an integer",
                );
            }
            let element = actual.and_then(|actual| match actual {
                Type::Array { element, .. } | Type::List(element) | Type::Box(element)
                    if *access != Access::Owned =>
                {
                    Some(*element)
                }
                Type::Reference {
                    access: owner_access,
                    inner,
                } => {
                    let permitted = match access {
                        Access::Owned => false,
                        Access::Borrow => {
                            matches!(owner_access, Access::Borrow | Access::Share)
                        }
                        Access::Share => owner_access == Access::Share,
                    };
                    if !permitted {
                        push(
                            errors,
                            id,
                            Some(block),
                            "element address cannot strengthen reference access",
                        );
                    }
                    match *inner {
                        Type::Array { element, .. } | Type::List(element) | Type::Box(element) => {
                            Some(*element)
                        }
                        _ => {
                            push(
                                errors,
                                id,
                                Some(block),
                                "element address base must be an array owner or array reference",
                            );
                            None
                        }
                    }
                }
                _ => {
                    push(
                        errors,
                        id,
                        Some(block),
                        "element address base must be an array owner or array reference",
                    );
                    None
                }
            });
            if let (Some(element), Some(output)) = (element, out) {
                let expected = Type::Reference {
                    access: *access,
                    inner: Box::new(element),
                };
                if output != &expected {
                    push(
                        errors,
                        id,
                        Some(block),
                        "element address output type is incompatible",
                    );
                }
            }
        }
        InstructionKind::FieldAddr {
            base,
            field,
            access,
            ..
        } => {
            let actual = operand_type(program, function, base, errors, id, block);
            if instruction.output.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "field address requires an output reference",
                );
            }
            let expected_mode = use_mode_for_access(*access);
            if expected_mode.is_none() || base.mode != expected_mode.unwrap() {
                push(
                    errors,
                    id,
                    Some(block),
                    "field address base mode does not match requested access",
                );
            }
            // A struct owner, or a reference to a struct (a `borrow`/`share`
            // parameter or binding) whose access is at least the requested one.
            let struct_id = match actual {
                Some(Type::Struct(type_id)) if *access != Access::Owned => Some(type_id),
                Some(Type::Reference {
                    access: owner_access,
                    inner,
                }) if matches!(inner.as_ref(), Type::Struct(_)) => {
                    let permitted = match access {
                        Access::Owned => false,
                        Access::Borrow => matches!(owner_access, Access::Borrow | Access::Share),
                        Access::Share => owner_access == Access::Share,
                    };
                    if !permitted {
                        push(
                            errors,
                            id,
                            Some(block),
                            "field address cannot strengthen reference access",
                        );
                    }
                    match *inner {
                        Type::Struct(type_id) => Some(type_id),
                        _ => None,
                    }
                }
                Some(_) => {
                    push(
                        errors,
                        id,
                        Some(block),
                        "field address base must be a struct owner or struct reference",
                    );
                    None
                }
                None => None,
            };
            let field_type =
                struct_id.and_then(|type_id| match program.types.get(type_id.0 as usize) {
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
                });
            if let (Some(field_type), Some(output)) = (field_type, out) {
                let expected = Type::Reference {
                    access: *access,
                    inner: Box::new(field_type),
                };
                if output != &expected {
                    push(
                        errors,
                        id,
                        Some(block),
                        "field address output type is incompatible",
                    );
                }
            }
        }
        InstructionKind::VariantAddr {
            base,
            variant,
            field,
            access,
            ..
        } => {
            let actual = operand_type(program, function, base, errors, id, block);
            if instruction.output.is_none() {
                push(
                    errors,
                    id,
                    Some(block),
                    "variant address requires an output reference",
                );
            }
            let expected_mode = use_mode_for_access(*access);
            if expected_mode.is_none() || base.mode != expected_mode.unwrap() {
                push(
                    errors,
                    id,
                    Some(block),
                    "variant address base mode does not match requested access",
                );
            }
            let enum_id = match actual {
                Some(Type::Enum(type_id)) if *access != Access::Owned => Some(type_id),
                Some(Type::Reference {
                    access: owner_access,
                    inner,
                }) if matches!(inner.as_ref(), Type::Enum(_)) => {
                    let permitted = match access {
                        Access::Owned => false,
                        Access::Borrow => matches!(owner_access, Access::Borrow | Access::Share),
                        Access::Share => owner_access == Access::Share,
                    };
                    if !permitted {
                        push(
                            errors,
                            id,
                            Some(block),
                            "variant address cannot strengthen reference access",
                        );
                    }
                    match *inner {
                        Type::Enum(type_id) => Some(type_id),
                        _ => None,
                    }
                }
                Some(_) => {
                    push(
                        errors,
                        id,
                        Some(block),
                        "variant address base must be an enum owner or enum reference",
                    );
                    None
                }
                None => None,
            };
            let payload_type =
                enum_id.and_then(|type_id| match program.types.get(type_id.0 as usize) {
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
                });
            if let (Some(payload_type), Some(output)) = (payload_type, out) {
                let expected = Type::Reference {
                    access: *access,
                    inner: Box::new(payload_type),
                };
                if output != &expected {
                    push(
                        errors,
                        id,
                        Some(block),
                        "variant address output type is incompatible",
                    );
                }
            }
        }
        InstructionKind::Load { reference } => {
            let actual = operand_type(program, function, reference, errors, id, block);
            if instruction.output.is_none() {
                push(errors, id, Some(block), "load requires an output value");
            }
            match actual {
                Some(Type::Reference { access, inner }) => {
                    let expected_mode = use_mode_for_access(access);
                    if expected_mode.is_none() || reference.mode != expected_mode.unwrap() {
                        push(
                            errors,
                            id,
                            Some(block),
                            "load operand mode does not match reference access",
                        );
                    }
                    if matches!(inner.as_ref(), Type::List(_) | Type::Box(_)) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "whole Lists and Boxes cannot be loaded through a borrow",
                        );
                    }
                    if matches!(inner.as_ref(), Type::Array { .. }) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "load of a whole array is not supported; read elements instead",
                        );
                    }
                    if matches!(inner.as_ref(), Type::Struct(_)) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "load of a whole struct is not supported; read fields instead",
                        );
                    }
                    if matches!(inner.as_ref(), Type::Enum(_)) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "load of a whole enum is not supported",
                        );
                    }
                    if out.is_some_and(|output| output != inner.as_ref()) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "load output type differs from referent",
                        );
                    }
                }
                Some(_) => push(errors, id, Some(block), "load source is not a reference"),
                None => {}
            }
        }
        InstructionKind::SwapPlaces { left, right } => {
            if instruction.output.is_some() {
                push(
                    errors,
                    id,
                    Some(block),
                    "swap cannot define an output value",
                );
            }
            let left_ty = operand_type(program, function, left, errors, id, block);
            let right_ty = operand_type(program, function, right, errors, id, block);
            match (left_ty, right_ty) {
                (
                    Some(Type::Reference {
                        access: Access::Share,
                        inner: left_inner,
                    }),
                    Some(Type::Reference {
                        access: Access::Share,
                        inner: right_inner,
                    }),
                ) => {
                    if left_inner != right_inner {
                        push(errors, id, Some(block), "swap operands differ in type");
                    }
                    if left.mode != UseMode::Share || right.mode != UseMode::Share {
                        push(errors, id, Some(block), "swap requires Share operand mode");
                    }
                }
                (None, _) | (_, None) => {}
                _ => push(
                    errors,
                    id,
                    Some(block),
                    "swap requires two exclusive Share references",
                ),
            }
        }
        InstructionKind::Store { reference, value } => {
            if instruction.output.is_some() {
                push(
                    errors,
                    id,
                    Some(block),
                    "store cannot define an output value",
                );
            }
            let actual_reference = operand_type(program, function, reference, errors, id, block);
            let actual_value = operand_type(program, function, value, errors, id, block);
            match actual_reference {
                Some(Type::Reference {
                    access: Access::Share,
                    inner,
                }) => {
                    if matches!(inner.as_ref(), Type::List(_) | Type::Box(_))
                        && list_share_destination(function, reference, &inner).is_none()
                    {
                        push(
                            errors,
                            id,
                            Some(block),
                            "whole List replacement requires a mutable share local or direct share parameter",
                        );
                    }
                    if reference.mode != UseMode::Share {
                        push(errors, id, Some(block), "store requires Share operand mode");
                    }
                    if actual_value.as_ref().is_some_and(|ty| ty != inner.as_ref()) {
                        push(
                            errors,
                            id,
                            Some(block),
                            "store value type differs from referent",
                        );
                    }
                    if value.mode != UseMode::Consume {
                        push(errors, id, Some(block), "store value must be consumed");
                    }
                }
                Some(Type::Reference { .. }) => push(
                    errors,
                    id,
                    Some(block),
                    "store requires an exclusive Share reference",
                ),
                Some(_) => push(errors, id, Some(block), "store target is not a reference"),
                None => {}
            }
        }
        _ => unreachable!("handled by another instruction validator"),
    }
}
