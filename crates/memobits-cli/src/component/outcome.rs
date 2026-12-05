//! Bounded canonical adapter for primitive root `Error` application outcomes.
use memobits_entry_abi::{Family, Metadata, Scalar};
use memobits_ir::{ParameterType, Primitive, Program, Type, TypeDefKind, TypeId};
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction, MemArg, MemoryType, Module, TypeSection, ValType,
};

pub(super) struct ErrorField {
    pub name: String,
    pub scalar: Scalar,
    pub source_offset: u32,
    pub canonical_offset: u32,
}

pub(super) struct Adapter {
    pub success: Option<wasm_encoder::PrimitiveValType>,
    pub optional: bool,
    pub standalone: bool,
    pub nested_option_depth: u8,
    pub error_type_name: String,
    pub error_wit_name: String,
    pub error_fields: Vec<ErrorField>,
    pub module: Vec<u8>,
}

pub(super) fn marker_tag(adapter: &Adapter) -> Vec<u8> {
    if adapter.nested_option_depth > 1 {
        format!("root-nested-option-v2\0{}", adapter.nested_option_depth).into_bytes()
    } else if adapter.standalone {
        b"root-option-v1".to_vec()
    } else if adapter.optional {
        b"root-optional-error-v1".to_vec()
    } else if adapter.success.is_none() {
        b"root-unit-error-v1".to_vec()
    } else if adapter.error_type_name != "Error" {
        let mut tag = b"root-derived-error-v1\0".to_vec();
        tag.extend(adapter.error_type_name.as_bytes());
        tag.push(0);
        let fields = adapter
            .error_fields
            .iter()
            .map(|field| {
                format!(
                    "{},{},{},{}",
                    field.name, field.scalar as u8, field.source_offset, field.canonical_offset
                )
            })
            .collect::<Vec<_>>()
            .join(";");
        tag.extend(fields.as_bytes());
        tag
    } else {
        b"root-error-v1".to_vec()
    }
}

pub(super) fn prepare(
    core: &[u8],
    program: &Program,
    parameters: &[ParameterType],
    ty: &Type,
) -> Result<Option<Adapter>, String> {
    let Some((standalone, error_type)) = classify(program, ty)? else {
        return Ok(None);
    };
    let data = memobits_runtime::custom_section(core, memobits_entry_abi::SECTION)
        .ok_or("missing outcome metadata")?;
    let meta = Metadata::decode(data).ok_or("invalid outcome metadata")?;
    prepare_from_metadata(core, meta, standalone, error_type, program, parameters)
}

/// Prepare a library export adapter using metadata selected by its exact
/// source export alias. Library metadata is intentionally keyed by alias so
/// each export can carry a different outcome family and payload layout.
pub(super) fn prepare_library(
    core: &[u8],
    records: &[memobits_entry_abi::LibraryMetadata<'_>],
    program: &Program,
    alias: &str,
    parameters: &[ParameterType],
    ty: &Type,
) -> Result<Option<Adapter>, String> {
    let Some((standalone, error_type)) = classify(program, ty)? else {
        return Ok(None);
    };
    let Some(record) = records.iter().find(|record| record.alias == alias) else {
        return Err(format!(
            "missing library outcome metadata for export '{alias}'"
        ));
    };
    prepare_from_metadata(
        core,
        record.outcome,
        standalone,
        error_type,
        program,
        parameters,
    )
}

fn classify(program: &Program, ty: &Type) -> Result<Option<(bool, Option<TypeId>)>, String> {
    let Type::Enum(id) = ty else { return Ok(None) };
    let def = &program.types[id.0 as usize];
    let standalone = match def.entry_outcome {
        Some(memobits_ir::EntryOutcome::Option) => true,
        Some(memobits_ir::EntryOutcome::Result) => false,
        None => return Ok(None),
    };
    if standalone {
        return Ok(Some((true, None)));
    }
    let TypeDefKind::Enum { variants } = &def.kind else {
        return Ok(None);
    };
    let [Type::Struct(error_id)] = variants[1].payload.as_slice() else {
        return Ok(None);
    };
    let error = &program.types[error_id.0 as usize];
    let TypeDefKind::Struct { fields } = &error.kind else {
        return Ok(None);
    };
    if error.error_ancestry.is_none()
        || fields.is_empty()
        || fields.iter().any(
            |field| !matches!(field.ty, Type::Primitive(primitive) if primitive != Primitive::Unit),
        )
    {
        return Err("component outcomes require Error types with primitive fields".into());
    }
    Ok(Some((false, Some(*error_id))))
}

fn primitive_scalar(ty: &Type) -> Option<Scalar> {
    let Type::Primitive(primitive) = ty else {
        return None;
    };
    Some(match primitive {
        Primitive::Bool => Scalar::Bool,
        Primitive::Char => Scalar::Char,
        Primitive::I8 => Scalar::I8,
        Primitive::I16 => Scalar::I16,
        Primitive::I32 => Scalar::I32,
        Primitive::I64 => Scalar::I64,
        Primitive::U8 => Scalar::U8,
        Primitive::U16 => Scalar::U16,
        Primitive::U32 => Scalar::U32,
        Primitive::U64 => Scalar::U64,
        Primitive::F32 => Scalar::F32,
        Primitive::F64 => Scalar::F64,
        Primitive::Unit => return None,
    })
}

fn prepare_from_metadata(
    core: &[u8],
    meta: Metadata<'_>,
    standalone: bool,
    error_type: Option<TypeId>,
    program: &Program,
    parameters: &[ParameterType],
) -> Result<Option<Adapter>, String> {
    let metadata_option = matches!(meta.family, Family::Option | Family::NestedOption);
    if standalone != metadata_option {
        return Err("incompatible component option metadata".into());
    }
    let nested_option_depth = if meta.family == Family::NestedOption {
        ((u32::from(meta.payload_offset) + u32::from(meta.inner_offset)) / meta.success.width())
            as u8
    } else {
        0
    };
    let nested_option = nested_option_depth > 1;
    let error_type_name = if standalone {
        String::new()
    } else {
        meta.error_name.to_owned()
    };
    if let Some(error_id) = error_type {
        let definition = &program.types[error_id.0 as usize];
        let expected_name = if definition.error_ancestry == Some(memobits_ir::ErrorAncestry::Root) {
            definition.path.name.clone()
        } else {
            format!(
                "{}::{}::{}",
                definition.path.package,
                definition.path.module.join("::"),
                definition.path.name
            )
        };
        if meta.error_name != expected_name {
            return Err("outcome metadata Error identity does not match its source type".into());
        }
    }
    let error_fields = if standalone {
        Vec::new()
    } else if meta.error_fields.is_empty() && meta.error_name == "Error" {
        vec![ErrorField {
            name: "code".to_owned(),
            scalar: Scalar::U32,
            source_offset: 4,
            canonical_offset: 0,
        }]
    } else {
        memobits_entry_abi::parse_error_fields(meta.error_fields)
            .ok_or("invalid outcome Error field metadata")?
            .into_iter()
            .map(|field| ErrorField {
                name: field.name.to_owned(),
                scalar: field.scalar,
                source_offset: field.source_offset,
                canonical_offset: field.canonical_offset,
            })
            .collect()
    };
    if !standalone && error_fields.is_empty() {
        return Err("component outcomes require primitive Error fields".into());
    }
    if !standalone && error_type_name != "Error" && meta.error_fields.is_empty() {
        return Err("derived Error outcomes require field metadata".into());
    }
    if let Some(error_id) = error_type {
        let TypeDefKind::Struct { fields } = &program.types[error_id.0 as usize].kind else {
            return Err("outcome Error identity is not a struct".into());
        };
        if fields.len() != error_fields.len()
            || fields.iter().zip(&error_fields).any(|(source, adapter)| {
                source.name != adapter.name || primitive_scalar(&source.ty) != Some(adapter.scalar)
            })
        {
            return Err("outcome metadata Error fields do not match its source type".into());
        }
    }
    let error_wit_name = if error_type_name == "Error" {
        "error".to_owned()
    } else if error_type_name.is_empty() {
        String::new()
    } else {
        let leaf = error_type_name
            .rsplit("::")
            .next()
            .unwrap_or(&error_type_name);
        super::wit_name(leaf)?
    };
    let optional = meta.family == Family::OptionalResult;
    let (success, align) = match meta.success {
        Scalar::Bool => (Some(wasm_encoder::PrimitiveValType::Bool), 4),
        Scalar::I8 => (Some(wasm_encoder::PrimitiveValType::S8), 4),
        Scalar::I16 => (Some(wasm_encoder::PrimitiveValType::S16), 4),
        Scalar::I32 => (Some(wasm_encoder::PrimitiveValType::S32), 4),
        Scalar::I64 => (Some(wasm_encoder::PrimitiveValType::S64), 8),
        Scalar::U8 => (Some(wasm_encoder::PrimitiveValType::U8), 4),
        Scalar::U16 => (Some(wasm_encoder::PrimitiveValType::U16), 4),
        Scalar::U32 => (Some(wasm_encoder::PrimitiveValType::U32), 4),
        Scalar::U64 => (Some(wasm_encoder::PrimitiveValType::U64), 8),
        Scalar::F32 => (Some(wasm_encoder::PrimitiveValType::F32), 4),
        Scalar::F64 => (Some(wasm_encoder::PrimitiveValType::F64), 8),
        Scalar::Char => (Some(wasm_encoder::PrimitiveValType::Char), 4),
        Scalar::Unit => (None, 4),
    };
    let align = if standalone {
        meta.success.width().max(1)
    } else {
        error_fields
            .iter()
            .map(|field| field.scalar.width().max(1))
            .fold(align, u32::max)
    };
    if u32::from(meta.payload_offset) != align {
        return Err("incompatible outcome layout for component adapter".into());
    }
    let mut memory = None;
    for item in wasmparser::Parser::new(0).parse_all(core) {
        if let wasmparser::Payload::MemorySection(section) = item.map_err(|e| e.to_string())? {
            for entry in section {
                let m = entry.map_err(|e| e.to_string())?;
                if memory.is_some() || m.memory64 || m.shared {
                    return Err("unsupported outcome memory".into());
                }
                memory = Some(MemoryType {
                    minimum: m.initial,
                    maximum: m.maximum,
                    memory64: m.memory64,
                    shared: m.shared,
                    page_size_log2: m.page_size_log2,
                });
            }
        }
    }
    let memory = memory.ok_or("missing outcome memory")?;
    let mut core_parameters = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        let Type::Primitive(primitive) = &parameter.ty else {
            return Err("component outcome adapters support only scalar parameters".into());
        };
        core_parameters.push(match primitive {
            Primitive::Unit => return Err("component parameters cannot use Unit".into()),
            Primitive::Bool
            | Primitive::Char
            | Primitive::I8
            | Primitive::I16
            | Primitive::I32
            | Primitive::U8
            | Primitive::U16
            | Primitive::U32 => ValType::I32,
            Primitive::I64 | Primitive::U64 => ValType::I64,
            Primitive::F32 => ValType::F32,
            Primitive::F64 => ValType::F64,
        });
    }
    let address_local = parameters.len() as u32;
    let size_local = address_local + 1;
    let mut module = Module::new();
    let mut types = TypeSection::new();
    types
        .ty()
        .function(core_parameters.clone(), [ValType::I32, ValType::I32]);
    types.ty().function(core_parameters.clone(), [ValType::I32]);
    let mut imports = ImportSection::new();
    imports.import("inner", "main", EntityType::Function(0));
    imports.import("inner", "memory", EntityType::Memory(memory));
    let mut functions = FunctionSection::new();
    functions.function(1);
    let mut exports = ExportSection::new();
    exports.export("main", ExportKind::Func, 1);
    let mut body = Function::new([(2, ValType::I32)]);
    for index in 0..parameters.len() {
        body.instruction(&Instruction::LocalGet(index as u32));
    }
    body.instruction(&Instruction::Call(0));
    body.instruction(&Instruction::LocalSet(size_local)); // size
    body.instruction(&Instruction::LocalSet(address_local)); // address
    body.instruction(&Instruction::LocalGet(size_local));
    body.instruction(&Instruction::I32Const(meta.size as i32));
    body.instruction(&Instruction::I32Ne);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);
    // Reject unknown variant tags before canonical lifting.
    body.instruction(&Instruction::LocalGet(address_local));
    body.instruction(&Instruction::I32Load8U(MemArg {
        offset: 0,
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::I32GtU);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);
    if standalone && !nested_option {
        let tag = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load8U(tag));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Xor);
        body.instruction(&Instruction::I32Store8(tag));
    } else if nested_option {
        let width = u64::from(meta.success.width());
        for level in 0..nested_option_depth {
            if level > 0 {
                for prior in 0..level {
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Load8U(MemArg {
                        offset: u64::from(prior) * width,
                        align: 0,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    // Earlier tags have already been reversed to canonical
                    // form, where Some is one.
                    body.instruction(&Instruction::I32Const(1));
                    body.instruction(&Instruction::I32Eq);
                    if prior > 0 {
                        body.instruction(&Instruction::I32And);
                    }
                }
                body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            }
            let tag = MemArg {
                offset: u64::from(level) * width,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            };
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::I32Load8U(tag));
            body.instruction(&Instruction::I32Const(1));
            body.instruction(&Instruction::I32GtU);
            body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            body.instruction(&Instruction::Unreachable);
            body.instruction(&Instruction::End);
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::I32Load8U(tag));
            body.instruction(&Instruction::I32Const(1));
            body.instruction(&Instruction::I32Xor);
            body.instruction(&Instruction::I32Store8(tag));
            if level > 0 {
                body.instruction(&Instruction::End);
            }
        }
    } else if standalone {
        unreachable!("standalone option handled above");
    } else {
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load8U(MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        }));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Eq);
        body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        let payload = u64::from(meta.payload_offset);
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load(MemArg {
            offset: payload,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        }));
        body.instruction(&Instruction::I32Const(meta.error_id as i32));
        body.instruction(&Instruction::I32Ne);
        body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Unreachable);
        body.instruction(&Instruction::End);
        // Copy each typed Error field from the private struct layout into its
        // canonical WIT record offset, omitting the leading identity word.
        for field in &error_fields {
            let (load, store, align): (
                fn(MemArg) -> Instruction<'static>,
                fn(MemArg) -> Instruction<'static>,
                u32,
            ) = match field.scalar {
                Scalar::Bool | Scalar::I8 | Scalar::U8 => {
                    (Instruction::I32Load8U, Instruction::I32Store8, 0)
                }
                Scalar::I16 | Scalar::U16 => (Instruction::I32Load16U, Instruction::I32Store16, 1),
                Scalar::I32 | Scalar::U32 | Scalar::F32 | Scalar::Char => {
                    (Instruction::I32Load, Instruction::I32Store, 2)
                }
                Scalar::I64 | Scalar::U64 | Scalar::F64 => {
                    (Instruction::I64Load, Instruction::I64Store, 3)
                }
                Scalar::Unit => unreachable!("Error records cannot contain Unit fields"),
            };
            let source = payload + u64::from(field.source_offset);
            let destination = payload + u64::from(field.canonical_offset);
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&load(MemArg {
                offset: source,
                align,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            body.instruction(&store(MemArg {
                offset: destination,
                align,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
        }
        if optional {
            body.instruction(&Instruction::Else);
            // Private option tags are Some=0, None=1, the reverse of canonical
            // option tags. The scalar payload itself is already correctly aligned.
            let option = MemArg {
                offset: payload,
                align: 0,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            };
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::I32Load8U(option));
            body.instruction(&Instruction::I32Const(1));
            body.instruction(&Instruction::I32GtU);
            body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            body.instruction(&Instruction::Unreachable);
            body.instruction(&Instruction::End);
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::I32Load8U(option));
            body.instruction(&Instruction::I32Const(1));
            body.instruction(&Instruction::I32Xor);
            body.instruction(&Instruction::I32Store8(option));
        }
        body.instruction(&Instruction::End);
    }
    body.instruction(&Instruction::LocalGet(address_local));
    body.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&body);
    module
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&exports)
        .section(&code);
    Ok(Some(Adapter {
        success,
        optional,
        standalone,
        nested_option_depth,
        error_type_name,
        error_wit_name,
        error_fields,
        module: module.finish(),
    }))
}
