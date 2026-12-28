use crate::ids::{BlockId, FunctionId};
use crate::inst::{Instruction, InstructionKind};
use crate::ops::{InterpolationPart, InterpolationRadix, Source, StringSearchMode, UseMode};
use crate::program::{Function, Program, ValidationError};
use crate::types::{Access, EntryOutcome, Primitive, Type, TypeDef, TypeDefKind};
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
        InstructionKind::AppendString { owner, suffix } => {
            let owner_ty = operand_type(program, function, owner, errors, id, block);
            let suffix_ty = operand_type(program, function, suffix, errors, id, block);
            if !matches!(owner_ty, Some(Type::Reference { access: Access::Share, inner }) if *inner == Type::String)
                || !matches!(suffix_ty, Some(Type::Reference { access: Access::Borrow, inner }) if *inner == Type::String)
                || owner.mode != UseMode::Read
                || suffix.mode != UseMode::Read
                || (instruction.output.is_some() && out != Some(&Type::Primitive(Primitive::Bool)))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "String append requires an exclusive String owner and a borrowed String suffix",
                );
            }
        }
        InstructionKind::ValidateUtf8 {
            source,
            length,
            construct_string,
        } => {
            let input = operand_type(program, function, source, errors, id, block);
            let len = operand_type(program, function, length, errors, id, block);
            if !matches!(input, Some(Type::Reference { access: Access::Borrow, inner })
                if matches!(inner.as_ref(), Type::Array { element, .. } if **element == Type::Primitive(Primitive::U8)))
                || source.mode != UseMode::Read
                || length.mode != UseMode::Read
                || len != Some(Type::Primitive(Primitive::I32))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "UTF-8 validation requires a borrowed byte array and i32 length",
                );
            }
            let success = if *construct_string {
                Type::String
            } else {
                Type::Primitive(Primitive::I32)
            };
            let valid_result = out
                .and_then(|ty| program.utf8_outcome_error(ty, &success))
                .is_some();
            if !valid_result {
                push(
                    errors,
                    id,
                    Some(block),
                    "invalid result type for UTF-8 operation",
                );
            }
        }
        InstructionKind::InitInterpolatedString { target, parts } => {
            let valid_local = function
                .locals
                .get(target.0 as usize)
                .is_some_and(|local| local.ty == Type::String)
                && !function.parameter_locals.contains(target);
            if !valid_local || instruction.output.is_some() {
                push(
                    errors,
                    id,
                    Some(block),
                    "string interpolation requires a new String local and no output",
                );
            }
            for part in parts {
                let (source, format) = match part {
                    InterpolationPart::Value(source) => (source, None),
                    InterpolationPart::FormattedValue(source, format) => (source, Some(format)),
                    InterpolationPart::Text(_) => continue,
                };
                let input = operand_type(program, function, source, errors, id, block);
                let formattable = match &input {
                    Some(Type::Reference {
                        access: Access::Borrow,
                        inner,
                    }) => **inner == Type::String,
                    Some(Type::Primitive(kind)) => !matches!(kind, Primitive::Unit),
                    _ => false,
                };
                if !formattable || source.mode != UseMode::Read {
                    push(
                        errors,
                        id,
                        Some(block),
                        "string interpolation requires read-only String borrows or integer, float, bool and char values",
                    );
                }
                if format.is_some_and(|format| {
                    !(1..=1024).contains(&format.width) || !matches!(format.fill, b' ' | b'0')
                }) || format.is_some_and(|format| {
                    format.radix != InterpolationRadix::Decimal
                        && !matches!(input, Some(Type::Primitive(kind)) if matches!(kind, Primitive::I8 | Primitive::I16 | Primitive::I32 | Primitive::I64 | Primitive::U8 | Primitive::U16 | Primitive::U32 | Primitive::U64))
                }) || format.is_some_and(|format| {
                    format.prefix && format.radix == InterpolationRadix::Decimal
                }) || format.is_some_and(|format| {
                    format.precision.is_some_and(|precision| precision > 1024)
                        || (format.precision.is_some()
                            && (format.radix != InterpolationRadix::Decimal
                                || !matches!(input, Some(Type::Primitive(Primitive::F32 | Primitive::F64)))))
                }) {
                    push(
                        errors,
                        id,
                        Some(block),
                        "invalid interpolation width format",
                    );
                }
            }
        }
        InstructionKind::InitConcatString { target, strings } => {
            let valid_local = function
                .locals
                .get(target.0 as usize)
                .is_some_and(|local| local.ty == Type::String)
                && !function.parameter_locals.contains(target);
            if !valid_local || instruction.output.is_some() {
                push(
                    errors,
                    id,
                    Some(block),
                    "concat requires a new String local and no output",
                );
            }
            for source in strings {
                let input = operand_type(program, function, source, errors, id, block);
                if !matches!(input, Some(Type::Reference { access: Access::Borrow, inner }) if *inner == Type::String)
                    || source.mode != UseMode::Read
                {
                    push(
                        errors,
                        id,
                        Some(block),
                        "concat requires read-only String borrows",
                    );
                }
            }
        }
        InstructionKind::StringEquals { strings } => {
            if instruction
                .output
                .map(|output| &function.values[output.0 as usize])
                != Some(&Type::Primitive(Primitive::Bool))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "string equality requires a bool output",
                );
            }
            for source in strings {
                let input = operand_type(program, function, source, errors, id, block);
                if !matches!(input, Some(Type::Reference { access: Access::Borrow, inner }) if *inner == Type::String)
                    || source.mode != UseMode::Read
                {
                    push(
                        errors,
                        id,
                        Some(block),
                        "string equality requires read-only String borrows",
                    );
                }
            }
        }
        InstructionKind::EndStringLocal { local } => {
            if instruction.output.is_some()
                || !function
                    .locals
                    .get(local.0 as usize)
                    .is_some_and(|local| local.ty == Type::String)
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "String scope exit requires a String local and no output",
                );
            }
        }
        InstructionKind::StringLen { source }
        | InstructionKind::StringSearch { source, .. }
        | InstructionKind::StringIsCharBoundary { source, .. }
        | InstructionKind::StringByteAt { source, .. }
        | InstructionKind::StringScalarAt { source, .. }
        | InstructionKind::StringNextScalar { source, .. }
        | InstructionKind::StringSlice { source, .. }
        | InstructionKind::StringView { source, .. }
        | InstructionKind::StringScalarRead { source, .. } => {
            let input = operand_type(program, function, source, errors, id, block);
            // A view may also borrow a byte-array buffer (`array<u8, N>.view_str`);
            // the backend validates its UTF-8 before building the descriptor.
            let byte_buffer_view = matches!(instruction.kind, InstructionKind::StringView { .. })
                && input.as_ref().is_some_and(|ty| {
                    matches!(ty, Type::Reference { inner, .. }
                        if matches!(inner.as_ref(), Type::Array { element, .. }
                            if **element == Type::Primitive(Primitive::U8)))
                });
            if !input.as_ref().is_some_and(|ty| {
                byte_buffer_view
                    || (matches!(ty, Type::EmbeddedBytes)
                        && matches!(
                            instruction.kind,
                            InstructionKind::StringLen { .. }
                                | InstructionKind::StringByteAt { .. }
                        ))
                    || matches!(ty, Type::String)
                    || matches!(ty, Type::Reference { inner, .. } if **inner == Type::String)
            }) || source.mode != UseMode::Read
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "String operation must read a String or String reference",
                );
            }
            if let InstructionKind::StringView {
                error: Some(error), ..
            } = &instruction.kind
            {
                let ty = operand_type(program, function, error, errors, id, block);
                let valid = matches!(ty, Some(Type::Reference { access: Access::Share, inner })
                    if matches!(*inner, Type::Struct(error) if program.utf8_error_layout(error).is_some()));
                if !valid || error.mode != UseMode::Read || !byte_buffer_view {
                    push(
                        errors,
                        id,
                        Some(block),
                        "checked byte view requires a shared Utf8Error",
                    );
                }
            }
            if let InstructionKind::StringView { access, .. } = &instruction.kind {
                if *access != Access::Borrow {
                    push(
                        errors,
                        id,
                        Some(block),
                        "String view must create Borrow access",
                    );
                }
            }
            if let InstructionKind::StringIsCharBoundary { offset, .. }
            | InstructionKind::StringByteAt { offset, .. }
            | InstructionKind::StringScalarAt { offset, .. }
            | InstructionKind::StringNextScalar { offset, .. }
            | InstructionKind::StringScalarRead { offset, .. } = &instruction.kind
            {
                if operand_type(program, function, offset, errors, id, block)
                    != Some(Type::Primitive(Primitive::U32))
                    || offset.mode != UseMode::Read
                {
                    push(errors, id, Some(block), "String offset must be read as u32");
                }
            }
            if let InstructionKind::StringSearch {
                needle,
                start,
                mode,
                ..
            } = &instruction.kind
            {
                let input = operand_type(program, function, needle, errors, id, block);
                if !input.as_ref().is_some_and(|ty| {
                    matches!(ty, Type::String)
                        || matches!(ty, Type::Reference { inner, .. } if **inner == Type::String)
                }) || needle.mode != UseMode::Read
                {
                    push(
                        errors,
                        id,
                        Some(block),
                        "String search needle must be read as a String or String reference",
                    );
                }
                if let Some(start) = start {
                    if *mode != StringSearchMode::SplitNext
                        || operand_type(program, function, start, errors, id, block)
                            != Some(Type::Primitive(Primitive::U32))
                        || start.mode != UseMode::Read
                    {
                        push(
                            errors,
                            id,
                            Some(block),
                            "String split start must be read as u32",
                        );
                    }
                } else if *mode == StringSearchMode::SplitNext {
                    push(
                        errors,
                        id,
                        Some(block),
                        "String split requires a start offset",
                    );
                }
            }
            if let InstructionKind::StringSlice { start, end, .. }
            | InstructionKind::StringView { start, end, .. } = &instruction.kind
            {
                for bound in [start, end] {
                    if operand_type(program, function, bound, errors, id, block)
                        != Some(Type::Primitive(Primitive::U32))
                        || bound.mode != UseMode::Read
                    {
                        push(
                            errors,
                            id,
                            Some(block),
                            "String slice bounds must be read as u32",
                        );
                    }
                }
            }
            let valid_result = match &instruction.kind {
                kind @ (InstructionKind::StringByteAt { .. }
                | InstructionKind::StringScalarAt { .. }) => {
                    let (name, payload) = if matches!(kind, InstructionKind::StringByteAt { .. }) {
                        ("u8?", Primitive::U8)
                    } else {
                        ("u32?", Primitive::U32)
                    };
                    matches!(out, Some(Type::Enum(id))
                        if program.types.get(id.0 as usize).is_some_and(|ty| ty.is_scalar_option(name, payload)))
                }
                InstructionKind::StringNextScalar { .. } => {
                    let tuple_option = |ty: &TypeDef| {
                        let TypeDefKind::Enum { variants } = &ty.kind else {
                            return false;
                        };
                        let [some, none] = variants.as_slice() else {
                            return false;
                        };
                        let [Type::Struct(tuple_id)] = some.payload.as_slice() else {
                            return false;
                        };
                        none.payload.is_empty()
                            && matches!(ty.entry_outcome, None | Some(EntryOutcome::Option))
                            && program.types.get(tuple_id.0 as usize).is_some_and(|tuple| {
                                matches!(&tuple.kind, TypeDefKind::Struct { fields }
                                    if matches!(fields.as_slice(), [a, b]
                                        if a.ty == Type::Primitive(Primitive::U32)
                                            && b.ty == Type::Primitive(Primitive::U32)))
                            })
                    };
                    matches!(out, Some(Type::Enum(type_id))
                        if program.types.get(type_id.0 as usize).is_some_and(tuple_option))
                }
                InstructionKind::StringSlice { .. } => {
                    let string_option = |ty: &TypeDef| {
                        let TypeDefKind::Enum { variants } = &ty.kind else {
                            return false;
                        };
                        matches!(variants.as_slice(), [some, none]
                            if matches!(ty.entry_outcome, None | Some(EntryOutcome::Option))
                                && some.payload.as_slice() == [Type::String]
                                && none.payload.is_empty())
                    };
                    matches!(out, Some(Type::Enum(type_id))
                        if program.types.get(type_id.0 as usize).is_some_and(string_option))
                }
                InstructionKind::StringView { .. } => {
                    matches!(out, Some(Type::Enum(type_id))
                        if program.types.get(type_id.0 as usize)
                            .and_then(TypeDef::borrow_option_referent) == Some(&Type::String))
                }
                InstructionKind::StringIsCharBoundary { .. } => {
                    out == Some(&Type::Primitive(Primitive::Bool))
                }
                InstructionKind::StringSearch {
                    mode: StringSearchMode::Prefix | StringSearchMode::Suffix,
                    ..
                } => out == Some(&Type::Primitive(Primitive::Bool)),
                InstructionKind::StringSearch {
                    mode: StringSearchMode::Find,
                    ..
                } => {
                    matches!(out, Some(Type::Enum(id)) if program.types.get(id.0 as usize).is_some_and(|ty| ty.is_scalar_option("u32?", Primitive::U32)))
                }
                InstructionKind::StringSearch {
                    mode: StringSearchMode::SplitNext,
                    ..
                } => {
                    let tuple_option = |ty: &TypeDef| {
                        let TypeDefKind::Enum { variants } = &ty.kind else {
                            return false;
                        };
                        let [some, none] = variants.as_slice() else {
                            return false;
                        };
                        let [Type::Struct(tuple_id)] = some.payload.as_slice() else {
                            return false;
                        };
                        matches!(ty.entry_outcome, None | Some(EntryOutcome::Option))
                            && none.payload.is_empty()
                            && program.types.get(tuple_id.0 as usize).is_some_and(|tuple| {
                                matches!(&tuple.kind, TypeDefKind::Struct { fields }
                                    if matches!(fields.as_slice(), [a, b, c]
                                        if a.ty == Type::Primitive(Primitive::U32)
                                            && b.ty == Type::Primitive(Primitive::U32)
                                            && c.ty == Type::Primitive(Primitive::Bool)))
                            })
                    };
                    matches!(out, Some(Type::Enum(id)) if program.types.get(id.0 as usize).is_some_and(tuple_option))
                }
                InstructionKind::StringScalarRead { width, .. } => {
                    out == Some(&Type::Primitive(if *width {
                        Primitive::U32
                    } else {
                        Primitive::Char
                    }))
                }
                _ => out == Some(&Type::Primitive(Primitive::U32)),
            };
            if !valid_result {
                push(
                    errors,
                    id,
                    Some(block),
                    "String operation has the wrong output type",
                );
            }
        }
        InstructionKind::ReplaceStringField {
            target,
            field,
            value,
        } => {
            let actual = operand_type(program, function, value, errors, id, block);
            let destination = function.locals.get(target.0 as usize).is_some_and(|local| {
                let (ty, allowed) = match &local.ty {
                    Type::Struct(ty) => (
                        *ty,
                        local.mutable && !function.parameter_locals.contains(target),
                    ),
                    Type::Reference {
                        access: Access::Share,
                        inner,
                    } if function.parameter_locals.contains(target) => {
                        let Type::Struct(ty) = inner.as_ref() else {
                            return false;
                        };
                        let Some(position) = function
                            .parameter_locals
                            .iter()
                            .position(|parameter| parameter == target)
                        else {
                            return false;
                        };
                        (*ty, function.signature.parameters[position].access == Access::Share)
                    }
                    _ => return false,
                };
                allowed
                    && program.types.get(ty.0 as usize).is_some_and(|ty| {
                        matches!(&ty.kind, TypeDefKind::Struct { fields }
                            if fields.get(*field as usize).is_some_and(|field| field.ty == Type::String))
                    })
            });
            if instruction.output.is_some()
                || !destination
                || actual != Some(Type::String)
                || value.mode != UseMode::Consume
                || !matches!(value.source, Source::Local(_))
            {
                push(
                    errors,
                    id,
                    Some(block),
                    "String field replacement requires a mutable local or shared struct parameter and a consumed String local",
                );
            }
        }
        _ => unreachable!("handled by another instruction validator"),
    }
}
