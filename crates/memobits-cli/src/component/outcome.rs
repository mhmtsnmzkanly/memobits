//! Bounded canonical adapter for primitive root `Error` application outcomes.
use memobits_entry_abi::{Family, Metadata, Scalar};
use memobits_ir::{ParameterType, Primitive, Program, Type, TypeDefKind, TypeId};
use std::collections::HashSet;
use wasm_encoder::{
    CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection, ImportSection,
    Instruction, MemArg, MemoryType, Module, TypeSection, ValType,
};

const MAIN_IMPORT: u32 = 0;
const RELEASE_IMPORT: u32 = 1;
const RESERVE_IMPORT: u32 = 2;
const RELEASE_TYPE: u32 = 2;
const RESERVE_TYPE: u32 = 4;
const MAIN_ADAPTER: u32 = 1;

pub(super) struct ErrorField {
    pub name: String,
    pub scalar: Scalar,
    pub source_offset: u32,
    pub canonical_offset: u32,
    pub enum_cases: Option<String>,
}

impl ErrorField {
    fn variant_layout(&self) -> Option<memobits_entry_abi::VariantLayout> {
        self.enum_cases
            .as_deref()
            .and_then(|cases| self.scalar.variant_layout(cases))
    }

    fn source_width(&self) -> u32 {
        self.variant_layout()
            .map_or_else(|| self.scalar.width(), |layout| layout.size)
    }

    fn source_align(&self) -> u32 {
        self.variant_layout()
            .map_or_else(|| self.scalar.align(), |layout| layout.align)
    }

    fn canonical_width(&self) -> u32 {
        self.variant_layout().map_or_else(
            || self.scalar.canonical_width(),
            |layout| layout.canonical_size,
        )
    }
}

pub(super) struct Adapter {
    pub success: Option<wasm_encoder::PrimitiveValType>,
    pub optional: bool,
    pub standalone: bool,
    pub nested_option_depth: u8,
    pub error_type_name: String,
    pub error_wit_name: String,
    pub error_fields: Vec<ErrorField>,
    pub has_string_fields: bool,
    pub has_owned_fields: bool,
    pub has_list_string_fields: bool,
    pub has_reserve_fields: bool,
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
                let prefix = format!(
                    "{},{},{},{}",
                    field.name, field.scalar as u8, field.source_offset, field.canonical_offset
                );
                match field.enum_cases.as_deref() {
                    Some(cases) => format!("{prefix},{cases}"),
                    None => prefix,
                }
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
        || fields
            .iter()
            .any(|field| !supported_error_field(program, &field.ty, &mut HashSet::new()))
    {
        return Err(
            "component outcomes require primitive, String, nested record, or fixed-array Error fields"
                .into(),
        );
    }
    Ok(Some((false, Some(*error_id))))
}

fn supported_error_field(program: &Program, ty: &Type, visiting: &mut HashSet<TypeId>) -> bool {
    match ty {
        Type::String => true,
        Type::Primitive(primitive) => *primitive != Primitive::Unit,
        Type::Enum(_) => error_field_scalar(program, ty).is_some(),
        Type::List(_) => error_field_scalar(program, ty).is_some(),
        Type::Array { element, len } => {
            *len != 0 && supported_error_field(program, element, visiting)
        }
        Type::Struct(id) => {
            if !visiting.insert(*id) {
                return false;
            }
            let supported = program.types.get(id.0 as usize).is_some_and(|definition| {
                definition.error_ancestry.is_none()
                    && matches!(&definition.kind, TypeDefKind::Struct { fields }
                        if !fields.is_empty()
                            && fields.iter().all(|field| supported_error_field(program, &field.ty, visiting)))
                    && super::record_adapter::record(ty, program).is_ok()
            });
            visiting.remove(id);
            supported
        }
        _ => false,
    }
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

fn error_field_scalar(program: &Program, ty: &Type) -> Option<Scalar> {
    if let Type::List(element) = ty {
        error_field_scalar(program, element)?.as_list()
    } else if *ty == Type::String {
        Some(Scalar::String)
    } else if let Type::Enum(id) = ty {
        let TypeDefKind::Enum { variants } = &program.types.get(id.0 as usize)?.kind else {
            return None;
        };
        if variants.is_empty() {
            return None;
        }
        let has_payload = variants.iter().any(|variant| !variant.payload.is_empty());
        let mut payload = None;
        if has_payload
            && !variants
                .iter()
                .all(|variant| match variant.payload.as_slice() {
                    [] => true,
                    [Type::Primitive(primitive)] if *primitive != Primitive::Unit => {
                        let Some(scalar) = primitive_scalar(&Type::Primitive(*primitive)) else {
                            return false;
                        };
                        if payload.is_some_and(|known| known != scalar) {
                            return false;
                        }
                        payload = Some(scalar);
                        true
                    }
                    _ => false,
                })
        {
            return None;
        }
        Some(match (has_payload, variants.len()) {
            (false, 0..=256) => Scalar::Enum8,
            (false, 257..=65_536) => Scalar::Enum16,
            (false, _) => Scalar::Enum32,
            (true, 0..=256) => Scalar::Variant8,
            (true, 257..=65_536) => Scalar::Variant16,
            (true, _) => Scalar::Variant32,
        })
    } else {
        primitive_scalar(ty)
    }
}

fn expected_error_fields(
    program: &Program,
    error_id: TypeId,
) -> Result<Vec<ExpectedErrorField>, String> {
    fn walk(
        program: &Program,
        fields: &[super::record_adapter::Field],
        prefix: &str,
        canonical_base: u32,
        output: &mut Vec<(String, Scalar, u32, Option<Vec<String>>)>,
    ) -> Result<(), String> {
        for field in fields {
            let path = if prefix.is_empty() {
                field.name.clone()
            } else {
                format!("{prefix}.{}", field.name)
            };
            let canonical_offset = canonical_base
                .checked_add(field.canonical_offset)
                .ok_or("canonical Error field offset overflow")?;
            if field.children.is_empty() {
                let scalar = error_field_scalar(program, &field.ty)
                    .ok_or("unsupported nested Error field type")?;
                let cases = match &field.ty {
                    Type::Enum(id) => match &program.types[id.0 as usize].kind {
                        TypeDefKind::Enum { variants } => Some(
                            variants
                                .iter()
                                .map(|variant| match variant.payload.as_slice() {
                                    [Type::Primitive(primitive)] => format!(
                                        "{}:{}",
                                        variant.name,
                                        primitive_scalar(&Type::Primitive(*primitive)).unwrap()
                                            as u8
                                    ),
                                    _ => variant.name.clone(),
                                })
                                .collect::<Vec<_>>(),
                        ),
                        _ => None,
                    },
                    _ => None,
                };
                output.push((path, scalar, canonical_offset, cases));
            } else {
                walk(program, &field.children, &path, canonical_offset, output)?;
            }
        }
        Ok(())
    }
    let record = super::record_adapter::error_record(&Type::Struct(error_id), program)?;
    let mut fields = Vec::new();
    walk(program, &record.fields, "", 0, &mut fields)?;
    Ok(fields)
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
            enum_cases: None,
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
                enum_cases: field.enum_cases.map(str::to_owned),
            })
            .collect()
    };
    let has_string_fields = error_fields
        .iter()
        .any(|field| field.scalar == Scalar::String);
    let list_fields = error_fields
        .iter()
        .filter(|field| field.scalar.list_element().is_some())
        .collect::<Vec<_>>();
    let list_string_fields = error_fields
        .iter()
        .filter(|field| field.scalar == Scalar::ListString)
        .collect::<Vec<_>>();
    let recursive_list_fields = list_fields
        .iter()
        .copied()
        .filter(|field| field.scalar.list_depth() > 1)
        .collect::<Vec<_>>();
    let recursive_list_depth = recursive_list_fields
        .iter()
        .map(|field| field.scalar.list_depth())
        .max()
        .unwrap_or(0);
    let has_list_string_fields = list_fields
        .iter()
        .any(|field| field.scalar.list_leaf() == Some(Scalar::String));
    let has_reserve_fields = has_list_string_fields || recursive_list_depth > 0;
    let has_owned_fields = has_string_fields || !list_fields.is_empty();
    if !standalone && error_fields.is_empty() {
        return Err("component outcomes require supported Error fields".into());
    }
    if !standalone && error_type_name != "Error" && meta.error_fields.is_empty() {
        return Err("derived Error outcomes require field metadata".into());
    }
    if let Some(error_id) = error_type {
        let expected = expected_error_fields(program, error_id)?;
        if expected.len() != error_fields.len()
            || expected.iter().zip(&error_fields).any(|(source, adapter)| {
                source.0 != adapter.name
                    || source.1 != adapter.scalar
                    || source.2 != adapter.canonical_offset
                    || source.3.as_ref().map(|cases| cases.join("|")) != adapter.enum_cases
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
        Scalar::String => unreachable!("String is an Error field, not a success payload"),
        _ => unreachable!("List is an Error field, not a success payload"),
    };
    let align = if standalone {
        meta.success.width().max(1)
    } else {
        error_fields
            .iter()
            .map(ErrorField::source_align)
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
    let canonical_error_size = error_fields
        .iter()
        .map(|field| field.canonical_offset + field.canonical_width())
        .max()
        .unwrap_or(0);
    let canonical_result_size = align_up(
        u32::from(meta.payload_offset)
            .checked_add(canonical_error_size.max(meta.success.width()))
            .ok_or("canonical outcome layout overflow")?,
        align,
    )?;
    let string_fields = error_fields
        .iter()
        .filter(|field| field.scalar == Scalar::String)
        .collect::<Vec<_>>();
    let source_error_size = error_fields
        .iter()
        .map(|field| field.source_offset + field.source_width())
        .max()
        .unwrap_or(0);
    let source_result_size = align_up(
        u32::from(meta.payload_offset)
            .checked_add(source_error_size.max(meta.success.width()))
            .ok_or("source outcome layout overflow")?,
        align,
    )?;
    let cleanup_base = source_result_size.max(canonical_result_size);
    if has_string_fields
        && cleanup_base
            .checked_add((string_fields.len() as u32) * 4)
            .is_none_or(|end| end > meta.size)
    {
        return Err("canonical outcome cleanup data does not fit the result cell".into());
    }
    if has_owned_fields
        && cleanup_base
            .checked_add(
                ((string_fields.len() + list_fields.len() + list_string_fields.len()) as u32) * 4
                    + recursive_list_fields.len() as u32 * 8,
            )
            .is_none_or(|end| end > meta.size)
    {
        return Err("canonical outcome cleanup data does not fit the result cell".into());
    }

    let mut types = TypeSection::new();
    types
        .ty()
        .function(core_parameters.clone(), [ValType::I32, ValType::I32]);
    types.ty().function(core_parameters.clone(), [ValType::I32]);
    if has_owned_fields {
        types.ty().function([ValType::I32], []); // inner.release
        types.ty().function([ValType::I32], []); // post-return
    }
    if has_reserve_fields {
        types.ty().function([ValType::I32], [ValType::I32]); // inner.reserve
    }
    let copy_list_type = if recursive_list_depth > 0 {
        let index = types.len();
        types
            .ty()
            .function([ValType::I32, ValType::I32], [ValType::I32]);
        types
            .ty()
            .function([ValType::I32, ValType::I32, ValType::I32], []);
        types.ty().function([ValType::I32, ValType::I32], []);
        Some(index)
    } else {
        None
    };
    let mut imports = ImportSection::new();
    imports.import("inner", "main", EntityType::Function(0));
    imports.import("inner", "memory", EntityType::Memory(memory));
    if has_owned_fields {
        imports.import("inner", "release", EntityType::Function(RELEASE_TYPE));
    }
    if has_reserve_fields {
        imports.import("inner", "reserve", EntityType::Function(RESERVE_TYPE));
    }
    let mut functions = FunctionSection::new();
    functions.function(1);
    if has_owned_fields {
        functions.function(3);
    }
    if let Some(copy_list_type) = copy_list_type {
        for _ in 1..=recursive_list_depth {
            functions.function(copy_list_type);
            functions.function(copy_list_type + 1);
            functions.function(copy_list_type + 2);
        }
    }
    let mut exports = ExportSection::new();
    exports.export(
        "main",
        ExportKind::Func,
        MAIN_ADAPTER + u32::from(has_owned_fields) + u32::from(has_reserve_fields),
    );
    if has_owned_fields {
        exports.export(
            "post-return",
            ExportKind::Func,
            MAIN_ADAPTER + 1 + u32::from(has_owned_fields) + u32::from(has_reserve_fields),
        );
    }
    let mut body = Function::new([(6, ValType::I32)]);
    let list_pointer_local = size_local + 1;
    let list_length_local = size_local + 2;
    let list_index_local = size_local + 3;
    let list_block_local = size_local + 4;
    let main_adapter_index =
        MAIN_ADAPTER + u32::from(has_owned_fields) + u32::from(has_reserve_fields);
    let list_helpers_start = main_adapter_index + 1 + u32::from(has_owned_fields);
    for index in 0..parameters.len() {
        body.instruction(&Instruction::LocalGet(index as u32));
    }
    body.instruction(&Instruction::Call(MAIN_IMPORT));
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
        for (ordinal, field) in list_fields.iter().enumerate() {
            let source = payload + u64::from(field.source_offset) + 8;
            let cleanup =
                u64::from(cleanup_base + (string_fields.len() as u32 + ordinal as u32) * 4);
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::LocalGet(address_local));
            body.instruction(&Instruction::I32Load(MemArg {
                offset: source,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            body.instruction(&Instruction::I32Store(MemArg {
                offset: cleanup,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
        }
        let mut string_ordinal = 0u32;
        let mut list_string_ordinal = 0u32;
        for field in &error_fields {
            let source = payload + u64::from(field.source_offset);
            let destination = payload + u64::from(field.canonical_offset);
            if field.scalar == Scalar::String {
                // Preserve the guest allocation pointer in hidden tail space
                // until canonical post-return runs after the host reads it.
                let cleanup = u64::from(cleanup_base + string_ordinal * 4);
                body.instruction(&Instruction::LocalGet(address_local));
                body.instruction(&Instruction::LocalGet(address_local));
                body.instruction(&Instruction::I32Load(MemArg {
                    offset: source + 8,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
                body.instruction(&Instruction::I32Store(MemArg {
                    offset: cleanup,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
                for (src, dst) in [(source, destination), (source + 4, destination + 4)] {
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Load(MemArg {
                        offset: src,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: dst,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                }
                string_ordinal += 1;
                continue;
            }
            if field.scalar.list_element().is_some() {
                if field.scalar.list_depth() > 1 {
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Load(MemArg {
                        offset: source,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::LocalSet(list_pointer_local));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Load(MemArg {
                        offset: source + 4,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::LocalSet(list_length_local));
                    let recursive_ordinal = recursive_list_fields
                        .iter()
                        .position(|candidate| candidate.name == field.name)
                        .expect("recursive list field was classified")
                        as u32;
                    let preserved = cleanup_base
                        + ((string_fields.len() + list_fields.len() + list_string_fields.len())
                            as u32)
                            * 4
                        + recursive_ordinal * 8;
                    for (local, tail) in [
                        (list_pointer_local, preserved),
                        (list_length_local, preserved + 4),
                    ] {
                        body.instruction(&Instruction::LocalGet(address_local));
                        body.instruction(&Instruction::LocalGet(local));
                        body.instruction(&Instruction::I32Store(MemArg {
                            offset: u64::from(tail),
                            align: 2,
                            target: wasm_encoder::MemArgTarget::Memory(0),
                            ordering: None,
                        }));
                    }
                    let helper =
                        list_helpers_start + (u32::from(field.scalar.list_depth()) - 1) * 3;
                    body.instruction(&Instruction::LocalGet(list_pointer_local));
                    body.instruction(&Instruction::LocalGet(list_length_local));
                    body.instruction(&Instruction::Call(helper));
                    body.instruction(&Instruction::LocalSet(list_block_local));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::LocalGet(list_block_local));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: destination,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::LocalGet(list_length_local));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: destination + 4,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    continue;
                }
                if field.scalar == Scalar::ListString {
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Load(MemArg {
                        offset: source,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::LocalSet(list_pointer_local));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Load(MemArg {
                        offset: source + 4,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::LocalSet(list_length_local));
                    let cleanup = cleanup_base
                        + (string_fields.len() as u32
                            + list_fields.len() as u32
                            + list_string_ordinal)
                            * 4;
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Const(0));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: cleanup.into(),
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::LocalGet(list_length_local));
                    body.instruction(&Instruction::I32Eqz);
                    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Const(0));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: destination,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::Else);
                    body.instruction(&Instruction::LocalGet(list_length_local));
                    body.instruction(&Instruction::I32Const(0x1fff_ffff));
                    body.instruction(&Instruction::I32GtU);
                    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    body.instruction(&Instruction::Unreachable);
                    body.instruction(&Instruction::End);
                    body.instruction(&Instruction::LocalGet(list_length_local));
                    body.instruction(&Instruction::I32Const(8));
                    body.instruction(&Instruction::I32Mul);
                    body.instruction(&Instruction::Call(RESERVE_IMPORT));
                    body.instruction(&Instruction::LocalTee(list_block_local));
                    body.instruction(&Instruction::I32Eqz);
                    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
                    body.instruction(&Instruction::Unreachable);
                    body.instruction(&Instruction::End);
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::LocalGet(list_block_local));
                    body.instruction(&Instruction::I32Const(8));
                    body.instruction(&Instruction::I32Add);
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: destination,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::LocalGet(list_block_local));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: cleanup.into(),
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::I32Const(0));
                    body.instruction(&Instruction::LocalSet(list_index_local));
                    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
                    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
                    body.instruction(&Instruction::LocalGet(list_index_local));
                    body.instruction(&Instruction::LocalGet(list_length_local));
                    body.instruction(&Instruction::I32GeU);
                    body.instruction(&Instruction::BrIf(1));
                    for word in [0u64, 4] {
                        body.instruction(&Instruction::LocalGet(list_block_local));
                        body.instruction(&Instruction::I32Const(8));
                        body.instruction(&Instruction::I32Add);
                        body.instruction(&Instruction::LocalGet(list_index_local));
                        body.instruction(&Instruction::I32Const(8));
                        body.instruction(&Instruction::I32Mul);
                        body.instruction(&Instruction::I32Add);
                        body.instruction(&Instruction::LocalGet(list_pointer_local));
                        body.instruction(&Instruction::LocalGet(list_index_local));
                        body.instruction(&Instruction::I32Const(12));
                        body.instruction(&Instruction::I32Mul);
                        body.instruction(&Instruction::I32Add);
                        body.instruction(&Instruction::I32Load(MemArg {
                            offset: word,
                            align: 2,
                            target: wasm_encoder::MemArgTarget::Memory(0),
                            ordering: None,
                        }));
                        body.instruction(&Instruction::I32Store(MemArg {
                            offset: word,
                            align: 2,
                            target: wasm_encoder::MemArgTarget::Memory(0),
                            ordering: None,
                        }));
                    }
                    body.instruction(&Instruction::LocalGet(list_index_local));
                    body.instruction(&Instruction::I32Const(1));
                    body.instruction(&Instruction::I32Add);
                    body.instruction(&Instruction::LocalSet(list_index_local));
                    body.instruction(&Instruction::Br(0));
                    body.instruction(&Instruction::End);
                    body.instruction(&Instruction::End);
                    body.instruction(&Instruction::End);
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::LocalGet(list_length_local));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: destination + 4,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    list_string_ordinal += 1;
                    continue;
                }
                for (src, dst) in [(source, destination), (source + 4, destination + 4)] {
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::LocalGet(address_local));
                    body.instruction(&Instruction::I32Load(MemArg {
                        offset: src,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                    body.instruction(&Instruction::I32Store(MemArg {
                        offset: dst,
                        align: 2,
                        target: wasm_encoder::MemArgTarget::Memory(0),
                        ordering: None,
                    }));
                }
                continue;
            }
            if field.scalar.is_payload_enum() {
                let layout = field
                    .variant_layout()
                    .ok_or("invalid payload-enum Error field layout")?;
                let tag_load = match field.scalar.width() {
                    1 => Instruction::I32Load8U,
                    2 => Instruction::I32Load16U,
                    4 => Instruction::I32Load,
                    _ => unreachable!("variant tags are 1, 2, or 4 bytes"),
                };
                body.instruction(&Instruction::LocalGet(address_local));
                body.instruction(&Instruction::LocalGet(address_local));
                body.instruction(&tag_load(MemArg {
                    offset: source,
                    align: field.scalar.width().trailing_zeros(),
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
                body.instruction(&Instruction::I32Store(MemArg {
                    offset: destination,
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
                if let Some(payload_scalar) = layout.payload {
                    emit_scalar_copy(
                        &mut body,
                        address_local,
                        source + u64::from(layout.payload_offset),
                        destination + u64::from(layout.canonical_payload_offset),
                        payload_scalar,
                    );
                }
                continue;
            }
            let (load, store, align): ScalarAccess = match field.scalar {
                Scalar::Bool | Scalar::I8 | Scalar::U8 => {
                    (Instruction::I32Load8U, Instruction::I32Store8, 0)
                }
                Scalar::I16 | Scalar::U16 => (Instruction::I32Load16U, Instruction::I32Store16, 1),
                Scalar::I32 | Scalar::U32 | Scalar::F32 | Scalar::Char | Scalar::Enum32 => {
                    (Instruction::I32Load, Instruction::I32Store, 2)
                }
                Scalar::Enum8 => (Instruction::I32Load8U, Instruction::I32Store8, 0),
                Scalar::Enum16 => (Instruction::I32Load16U, Instruction::I32Store16, 1),
                Scalar::I64 | Scalar::U64 | Scalar::F64 => {
                    (Instruction::I64Load, Instruction::I64Store, 3)
                }
                _ => {
                    unreachable!("handled non-primitive Error fields above")
                }
            };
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
    if has_owned_fields {
        let mut post_return = Function::new([(3, ValType::I32)]);
        post_return.instruction(&Instruction::LocalGet(0));
        post_return.instruction(&Instruction::I32Load8U(MemArg {
            offset: 0,
            align: 0,
            target: wasm_encoder::MemArgTarget::Memory(0),
            ordering: None,
        }));
        post_return.instruction(&Instruction::I32Const(1));
        post_return.instruction(&Instruction::I32Eq);
        post_return.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        for ordinal in 0..string_fields.len() as u32 {
            let offset = cleanup_base + ordinal * 4;
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: u64::from(offset),
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: u64::from(offset),
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::Call(RELEASE_IMPORT));
            post_return.instruction(&Instruction::End);
        }
        for (recursive_ordinal, field) in recursive_list_fields.iter().enumerate() {
            let field_ordinal = list_fields
                .iter()
                .position(|candidate| candidate.name == field.name)
                .expect("recursive List field has a cleanup slot")
                as u32;
            let source_allocation = cleanup_base + (string_fields.len() as u32 + field_ordinal) * 4;
            let preserved = cleanup_base
                + ((string_fields.len() + list_fields.len() + list_string_fields.len()) as u32) * 4
                + recursive_ordinal as u32 * 8;
            let helper = list_helpers_start + (u32::from(field.scalar.list_depth()) - 1) * 3;
            for offset in [preserved, preserved + 4, source_allocation] {
                post_return.instruction(&Instruction::LocalGet(0));
                post_return.instruction(&Instruction::I32Load(MemArg {
                    offset: u64::from(offset),
                    align: 2,
                    target: wasm_encoder::MemArgTarget::Memory(0),
                    ordering: None,
                }));
            }
            post_return.instruction(&Instruction::Call(helper + 1));

            let canonical = u64::from(meta.payload_offset) + u64::from(field.canonical_offset);
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: canonical,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: canonical + 4,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::Call(helper + 2));
        }
        for (ordinal, field) in list_string_fields.iter().enumerate() {
            let source = u64::from(meta.payload_offset) + u64::from(field.source_offset);
            let pointer_local = 1;
            let length_local = 2;
            let index_local = 3;
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: source,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::LocalSet(pointer_local));
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: source + 4,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::LocalSet(length_local));
            post_return.instruction(&Instruction::I32Const(0));
            post_return.instruction(&Instruction::LocalSet(index_local));
            post_return.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
            post_return.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
            post_return.instruction(&Instruction::LocalGet(index_local));
            post_return.instruction(&Instruction::LocalGet(length_local));
            post_return.instruction(&Instruction::I32GeU);
            post_return.instruction(&Instruction::BrIf(1));
            post_return.instruction(&Instruction::LocalGet(pointer_local));
            post_return.instruction(&Instruction::LocalGet(index_local));
            post_return.instruction(&Instruction::I32Const(12));
            post_return.instruction(&Instruction::I32Mul);
            post_return.instruction(&Instruction::I32Add);
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: 8,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            post_return.instruction(&Instruction::LocalGet(pointer_local));
            post_return.instruction(&Instruction::LocalGet(index_local));
            post_return.instruction(&Instruction::I32Const(12));
            post_return.instruction(&Instruction::I32Mul);
            post_return.instruction(&Instruction::I32Add);
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: 8,
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::Call(RELEASE_IMPORT));
            post_return.instruction(&Instruction::End);
            post_return.instruction(&Instruction::LocalGet(index_local));
            post_return.instruction(&Instruction::I32Const(1));
            post_return.instruction(&Instruction::I32Add);
            post_return.instruction(&Instruction::LocalSet(index_local));
            post_return.instruction(&Instruction::Br(0));
            post_return.instruction(&Instruction::End);
            post_return.instruction(&Instruction::End);
            let cleanup = cleanup_base
                + (string_fields.len() as u32 + list_fields.len() as u32 + ordinal as u32) * 4;
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: u64::from(cleanup),
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: u64::from(cleanup),
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::Call(RELEASE_IMPORT));
            post_return.instruction(&Instruction::End);
        }
        for (ordinal, field) in list_fields.iter().enumerate() {
            if field.scalar.list_depth() > 1 {
                continue;
            }
            let offset = cleanup_base + (string_fields.len() as u32 + ordinal as u32) * 4;
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: u64::from(offset),
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
            post_return.instruction(&Instruction::LocalGet(0));
            post_return.instruction(&Instruction::I32Load(MemArg {
                offset: u64::from(offset),
                align: 2,
                target: wasm_encoder::MemArgTarget::Memory(0),
                ordering: None,
            }));
            post_return.instruction(&Instruction::Call(RELEASE_IMPORT));
            post_return.instruction(&Instruction::End);
        }
        post_return.instruction(&Instruction::End);
        post_return.instruction(&Instruction::End);
        code.function(&post_return);
    }
    if recursive_list_depth > 0 {
        for depth in 1..=recursive_list_depth {
            code.function(&copy_error_list(depth, list_helpers_start));
            code.function(&cleanup_source_error_list(depth, list_helpers_start));
            code.function(&cleanup_canonical_error_list(depth, list_helpers_start));
        }
    }
    module
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let module = module.finish();
    wasmparser::Validator::new()
        .validate_all(&module)
        .map_err(|error| format!("invalid outcome adapter: {error}"))?;
    Ok(Some(Adapter {
        success,
        optional,
        standalone,
        nested_option_depth,
        error_type_name,
        error_wit_name,
        error_fields,
        has_string_fields,
        has_owned_fields,
        has_list_string_fields,
        has_reserve_fields,
        module,
    }))
}

fn emit_scalar_copy(
    body: &mut Function,
    address_local: u32,
    source: u64,
    destination: u64,
    scalar: Scalar,
) {
    let (load, store, align): ScalarAccess = match scalar {
        Scalar::Bool | Scalar::I8 | Scalar::U8 => {
            (Instruction::I32Load8U, Instruction::I32Store8, 0)
        }
        Scalar::I16 | Scalar::U16 => (Instruction::I32Load16U, Instruction::I32Store16, 1),
        Scalar::I32 | Scalar::U32 | Scalar::F32 | Scalar::Char => {
            (Instruction::I32Load, Instruction::I32Store, 2)
        }
        Scalar::I64 | Scalar::U64 | Scalar::F64 => (Instruction::I64Load, Instruction::I64Store, 3),
        _ => unreachable!("payload enum cases must carry primitive scalars"),
    };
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

fn align_up(value: u32, align: u32) -> Result<u32, String> {
    value
        .checked_add(align - 1)
        .map(|value| value / align * align)
        .ok_or_else(|| "canonical outcome layout overflow".into())
}

fn list_memarg(offset: u64) -> MemArg {
    MemArg {
        offset,
        align: 2,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}

fn copy_error_list(depth: u8, helper_start: u32) -> Function {
    let index = 2;
    let block = 3;
    let mut body = Function::new([(2, ValType::I32)]);
    body.instruction(&Instruction::LocalGet(1));
    body.instruction(&Instruction::I32Eqz);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Result(
        ValType::I32,
    )));
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::Else);
    body.instruction(&Instruction::LocalGet(1));
    body.instruction(&Instruction::I32Const(0x1fff_ffff));
    body.instruction(&Instruction::I32GtU);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::LocalGet(1));
    body.instruction(&Instruction::I32Const(8));
    body.instruction(&Instruction::I32Mul);
    body.instruction(&Instruction::Call(RESERVE_IMPORT));
    body.instruction(&Instruction::LocalTee(block));
    body.instruction(&Instruction::I32Eqz);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Unreachable);
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(index));
    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::LocalGet(index));
    body.instruction(&Instruction::LocalGet(1));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));
    let helper = helper_start + u32::from(depth.saturating_sub(2)) * 3;
    if depth == 1 {
        for word in [0u64, 4] {
            body.instruction(&Instruction::LocalGet(block));
            body.instruction(&Instruction::I32Const(8));
            body.instruction(&Instruction::I32Add);
            body.instruction(&Instruction::LocalGet(index));
            body.instruction(&Instruction::I32Const(8));
            body.instruction(&Instruction::I32Mul);
            body.instruction(&Instruction::I32Add);
            body.instruction(&Instruction::LocalGet(0));
            body.instruction(&Instruction::LocalGet(index));
            body.instruction(&Instruction::I32Const(12));
            body.instruction(&Instruction::I32Mul);
            body.instruction(&Instruction::I32Add);
            body.instruction(&Instruction::I32Load(list_memarg(word)));
            body.instruction(&Instruction::I32Store(list_memarg(word)));
        }
    } else {
        body.instruction(&Instruction::LocalGet(block));
        body.instruction(&Instruction::I32Const(8));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(index));
        body.instruction(&Instruction::I32Const(8));
        body.instruction(&Instruction::I32Mul);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(0));
        body.instruction(&Instruction::LocalGet(index));
        body.instruction(&Instruction::I32Const(12));
        body.instruction(&Instruction::I32Mul);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::I32Load(list_memarg(0)));
        body.instruction(&Instruction::LocalGet(0));
        body.instruction(&Instruction::LocalGet(index));
        body.instruction(&Instruction::I32Const(12));
        body.instruction(&Instruction::I32Mul);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::I32Load(list_memarg(4)));
        body.instruction(&Instruction::Call(helper));
        body.instruction(&Instruction::I32Store(list_memarg(0)));
        body.instruction(&Instruction::LocalGet(block));
        body.instruction(&Instruction::I32Const(8));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(index));
        body.instruction(&Instruction::I32Const(8));
        body.instruction(&Instruction::I32Mul);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalGet(0));
        body.instruction(&Instruction::LocalGet(index));
        body.instruction(&Instruction::I32Const(12));
        body.instruction(&Instruction::I32Mul);
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::I32Load(list_memarg(4)));
        body.instruction(&Instruction::I32Store(list_memarg(4)));
    }
    body.instruction(&Instruction::LocalGet(index));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::LocalSet(index));
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::LocalGet(block));
    body.instruction(&Instruction::I32Const(8));
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::End);
    body
}

fn cleanup_source_error_list(depth: u8, helper_start: u32) -> Function {
    let index = 3;
    let mut body = Function::new([(1, ValType::I32)]);
    body.instruction(&Instruction::I32Const(0));
    body.instruction(&Instruction::LocalSet(index));
    body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::LocalGet(index));
    body.instruction(&Instruction::LocalGet(1));
    body.instruction(&Instruction::I32GeU);
    body.instruction(&Instruction::BrIf(1));
    let element_base = {
        let mut instructions = Vec::new();
        instructions.extend([
            Instruction::LocalGet(0),
            Instruction::LocalGet(index),
            Instruction::I32Const(12),
            Instruction::I32Mul,
            Instruction::I32Add,
        ]);
        instructions
    };
    if depth == 1 {
        for instruction in element_base.clone() {
            body.instruction(&instruction);
        }
        body.instruction(&Instruction::I32Load(list_memarg(8)));
        body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
        for instruction in element_base {
            body.instruction(&instruction);
        }
        body.instruction(&Instruction::I32Load(list_memarg(8)));
        body.instruction(&Instruction::Call(RELEASE_IMPORT));
        body.instruction(&Instruction::End);
    } else {
        let helper = helper_start + u32::from(depth - 2) * 3 + 1;
        for offset in [0u64, 4, 8] {
            for instruction in element_base.iter() {
                body.instruction(instruction);
            }
            body.instruction(&Instruction::I32Load(list_memarg(offset)));
        }
        body.instruction(&Instruction::Call(helper));
    }
    body.instruction(&Instruction::LocalGet(index));
    body.instruction(&Instruction::I32Const(1));
    body.instruction(&Instruction::I32Add);
    body.instruction(&Instruction::LocalSet(index));
    body.instruction(&Instruction::Br(0));
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::LocalGet(2));
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::LocalGet(2));
    body.instruction(&Instruction::Call(RELEASE_IMPORT));
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::End);
    body
}

fn cleanup_canonical_error_list(depth: u8, helper_start: u32) -> Function {
    let index = 2;
    let mut body = Function::new([(1, ValType::I32)]);
    body.instruction(&Instruction::LocalGet(0));
    body.instruction(&Instruction::I32Eqz);
    body.instruction(&Instruction::If(wasm_encoder::BlockType::Empty));
    body.instruction(&Instruction::Else);
    if depth > 1 {
        body.instruction(&Instruction::I32Const(0));
        body.instruction(&Instruction::LocalSet(index));
        body.instruction(&Instruction::Block(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::Loop(wasm_encoder::BlockType::Empty));
        body.instruction(&Instruction::LocalGet(index));
        body.instruction(&Instruction::LocalGet(1));
        body.instruction(&Instruction::I32GeU);
        body.instruction(&Instruction::BrIf(1));
        let helper = helper_start + u32::from(depth - 2) * 3 + 2;
        for (local, offset) in [(0, 0u64), (0, 4)] {
            body.instruction(&Instruction::LocalGet(local));
            body.instruction(&Instruction::LocalGet(index));
            body.instruction(&Instruction::I32Const(8));
            body.instruction(&Instruction::I32Mul);
            body.instruction(&Instruction::I32Add);
            body.instruction(&Instruction::I32Load(list_memarg(offset)));
        }
        body.instruction(&Instruction::Call(helper));
        body.instruction(&Instruction::LocalGet(index));
        body.instruction(&Instruction::I32Const(1));
        body.instruction(&Instruction::I32Add);
        body.instruction(&Instruction::LocalSet(index));
        body.instruction(&Instruction::Br(0));
        body.instruction(&Instruction::End);
        body.instruction(&Instruction::End);
    }
    body.instruction(&Instruction::LocalGet(0));
    body.instruction(&Instruction::I32Const(8));
    body.instruction(&Instruction::I32Sub);
    body.instruction(&Instruction::Call(RELEASE_IMPORT));
    body.instruction(&Instruction::End);
    body.instruction(&Instruction::End);
    body
}

/// `(name, scalar, offset, nested path)` of one expected error field.
type ExpectedErrorField = (String, Scalar, u32, Option<Vec<String>>);

/// Load and store constructors and the alignment exponent of one scalar.
type ScalarAccess = (
    fn(MemArg) -> Instruction<'static>,
    fn(MemArg) -> Instruction<'static>,
    u32,
);
