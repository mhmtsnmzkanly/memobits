//! Bounded canonical adapter for primitive root `Error` application outcomes.
use memobits_entry_abi::{Family, Metadata, Scalar};
use memobits_ir::{ErrorAncestry, ParameterType, Primitive, Program, Type, TypeDefKind};
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction, MemArg, MemoryType, Module, TypeSection, ValType,
};

pub(super) struct Adapter {
    pub success: wasm_encoder::PrimitiveValType,
    pub optional: bool,
    pub standalone: bool,
    pub nested_option: bool,
    pub module: Vec<u8>,
}

pub(super) fn marker_tag(adapter: &Adapter) -> &'static [u8] {
    if adapter.nested_option {
        b"root-nested-option-v1"
    } else if adapter.standalone {
        b"root-option-v1"
    } else if adapter.optional {
        b"root-optional-error-v1"
    } else {
        b"root-error-v1"
    }
}

pub(super) fn prepare(
    core: &[u8],
    program: &Program,
    parameters: &[ParameterType],
    ty: &Type,
) -> Result<Option<Adapter>, String> {
    let Some(standalone) = classify(program, ty)? else {
        return Ok(None);
    };
    let data = memobits_runtime::custom_section(core, memobits_entry_abi::SECTION)
        .ok_or("missing outcome metadata")?;
    let meta = Metadata::decode(data).ok_or("invalid outcome metadata")?;
    prepare_from_metadata(core, meta, standalone, parameters)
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
    let Some(standalone) = classify(program, ty)? else {
        return Ok(None);
    };
    let Some(record) = records.iter().find(|record| record.alias == alias) else {
        return Err(format!(
            "missing library outcome metadata for export '{alias}'"
        ));
    };
    prepare_from_metadata(core, record.outcome, standalone, parameters)
}

fn classify(program: &Program, ty: &Type) -> Result<Option<bool>, String> {
    let Type::Enum(id) = ty else { return Ok(None) };
    let def = &program.types[id.0 as usize];
    let standalone = match def.entry_outcome {
        Some(memobits_ir::EntryOutcome::Option) => true,
        Some(memobits_ir::EntryOutcome::Result) => false,
        None => return Ok(None),
    };
    if !standalone {
        let TypeDefKind::Enum { variants } = &def.kind else {
            return Ok(None);
        };
        let [Type::Struct(error)] = variants[1].payload.as_slice() else {
            return Ok(None);
        };
        let error = &program.types[error.0 as usize];
        let TypeDefKind::Struct { fields } = &error.kind else {
            return Ok(None);
        };
        if error.error_ancestry != Some(ErrorAncestry::Root)
            || fields.len() != 1
            || fields[0].name != "code"
            || fields[0].ty != Type::Primitive(Primitive::U32)
        {
            return Err("component outcomes currently require the exact root Error type".into());
        }
    }
    Ok(Some(standalone))
}

fn prepare_from_metadata(
    core: &[u8],
    meta: Metadata<'_>,
    standalone: bool,
    parameters: &[ParameterType],
) -> Result<Option<Adapter>, String> {
    let metadata_option = matches!(meta.family, Family::Option | Family::NestedI32Option);
    if standalone != metadata_option {
        return Err("incompatible component option metadata".into());
    }
    let nested_option = meta.family == Family::NestedI32Option;
    if !standalone && meta.error_name != "Error" {
        return Err("component outcomes currently require the exact root Error type".into());
    }
    let optional = meta.family == Family::OptionalResult;
    let (success, align) = match meta.success {
        Scalar::Bool => (wasm_encoder::PrimitiveValType::Bool, 4),
        Scalar::I8 => (wasm_encoder::PrimitiveValType::S8, 4),
        Scalar::I16 => (wasm_encoder::PrimitiveValType::S16, 4),
        Scalar::I32 => (wasm_encoder::PrimitiveValType::S32, 4),
        Scalar::I64 => (wasm_encoder::PrimitiveValType::S64, 8),
        Scalar::U8 => (wasm_encoder::PrimitiveValType::U8, 4),
        Scalar::U16 => (wasm_encoder::PrimitiveValType::U16, 4),
        Scalar::U32 => (wasm_encoder::PrimitiveValType::U32, 4),
        Scalar::U64 => (wasm_encoder::PrimitiveValType::U64, 8),
        Scalar::F32 => (wasm_encoder::PrimitiveValType::F32, 4),
        Scalar::F64 => (wasm_encoder::PrimitiveValType::F64, 8),
        Scalar::Char => (wasm_encoder::PrimitiveValType::Char, 4),
    };
    let align = if standalone {
        meta.success.width()
    } else {
        align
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
        let outer_tag = MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        let inner_tag = MemArg {
            offset: u64::from(meta.payload_offset),
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        };
        // Validate and reverse the inner tag only when the outer option is Some.
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load8U(outer_tag));
        body.instruction(&Instruction::I32Eqz);
        body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load8U(inner_tag));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32GtU);
        body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Unreachable);
        body.instruction(&Instruction::End);
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load8U(inner_tag));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Xor);
        body.instruction(&Instruction::I32Store8(inner_tag));
        body.instruction(&Instruction::End);
        // Both internal option tags use Some=0, None=1; canonical WIT uses
        // None=0, Some=1, so reverse the outer tag after the inner one.
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load8U(outer_tag));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Xor);
        body.instruction(&Instruction::I32Store8(outer_tag));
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
        // The private layout prefixes Error.code with an internal identity word.
        // Canonical `record { code: u32 }` has only the code word.
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::LocalGet(address_local));
        body.instruction(&Instruction::I32Load(MemArg {
            offset: payload + 4,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        }));
        body.instruction(&Instruction::I32Store(MemArg {
            offset: payload,
            align: 2,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        }));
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
        nested_option,
        module: module.finish(),
    }))
}
