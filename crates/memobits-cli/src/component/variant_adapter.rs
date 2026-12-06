//! Canonical ABI adapter for public enums with primitive and owned payloads.

use memobits_ir::{Access, Function, Primitive, Program, Type, TypeDefKind};
use memobits_resolve::Resolution;
use wasm_encoder::{
    BlockType, CodeSection, EntityType, ExportKind, ExportSection, Function as WasmFunction,
    FunctionSection, ImportSection, Instruction as I, MemArg, MemoryType, Module, TypeSection,
    ValType,
};

const MAIN: u32 = 0;
const RELEASE: u32 = 1;
const RESERVE: u32 = 2;
const HEADER: i32 = 8;

#[derive(Clone)]
pub(super) struct Case {
    pub name: String,
    pub payload: Option<Primitive>,
    pub list_type: Option<Type>,
    pub record_type: Option<Type>,
    pub string_payload: bool,
    pub borrowed_option_depth: Option<u32>,
    pub offset: u32,
}

#[derive(Clone)]
pub(super) struct Enum {
    pub name: String,
    pub variants: Vec<Case>,
    pub tag_bytes: u32,
    pub size: u32,
    pub payload_type: Option<ValType>,
    pub string_payload: bool,
    pub list_payload: bool,
    pub list_type: Option<Type>,
    pub record_payload: bool,
    pub borrowed_option_payload: bool,
    pub record_layout: Option<super::record_adapter::Record>,
    pub has_payload: bool,
    pub canonical_payload_offset: u32,
    pub canonical_size: u32,
    pub canonical_align: u32,
    pub align: u32,
}

pub(super) struct Adapter {
    pub bytes: Vec<u8>,
    pub post_return: bool,
    pub realloc: bool,
}

#[derive(Clone, Copy)]
struct ListHelpers {
    copy: u32,
    release_input: u32,
    normalize_result: u32,
    cleanup_result: u32,
    type_start: u32,
}

pub(super) fn supports(ty: &Type) -> bool {
    matches!(ty, Type::Enum(_))
}

pub(super) fn is_nominal_enum(ty: &Type, program: &Program, resolution: &Resolution) -> bool {
    let Type::Enum(id) = ty else { return false };
    program.types.get(id.0 as usize).is_some_and(|definition| {
        let module = definition.path.module.join("::");
        resolution.modules.get(&module).is_some_and(|source| {
            source.syntax.items.iter().any(|item| {
                matches!(&item.kind,
                memobits_syntax::ItemKind::Type {
                    name,
                    definition: memobits_syntax::TypeDefinition::Enum(_),
                    ..
                } if name == &definition.path.name)
            })
        })
    })
}

pub(super) fn enumeration(
    ty: &Type,
    program: &Program,
    resolution: &Resolution,
) -> Result<Enum, String> {
    let Type::Enum(id) = ty else {
        return Err("expected an enum type".into());
    };
    let definition = program
        .types
        .get(id.0 as usize)
        .ok_or("enum type ID is out of range")?;
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return Err("Component variants currently support enums only".into());
    };
    if variants.is_empty() {
        return Err("Component enums must contain at least one case".into());
    }
    if variants.iter().any(|variant| variant.payload.len() > 1) {
        return Err(
            "Component enum cases currently support at most one primitive, String, supported List, or record payload".into(),
        );
    }
    let mut cases = Vec::with_capacity(variants.len());
    let mut payload_type = None;
    let mut string_payload = false;
    let mut list_payload = false;
    let mut common_list_type: Option<Type> = None;
    let mut record_payload = false;
    let mut borrowed_option_payload = false;
    let mut common_record_type: Option<Type> = None;
    let mut record_layout = None;
    let mut payload_shape: Option<(bool, bool, bool, bool, Option<ValType>)> = None;
    let mut payload_align = 1u32;
    for variant in variants {
        let payload_ty = variant.payload.first();
        let borrowed_option_depth =
            payload_ty.and_then(|ty| super::borrowed_string_option_depth(program, ty));
        let is_borrowed_option_payload = borrowed_option_depth.is_some();
        let is_string_payload = payload_ty == Some(&Type::String);
        let case_list_type = payload_ty
            .filter(|ty| matches!(ty, Type::List(_)))
            .filter(|ty| super::list_adapter::supports_list(ty))
            .cloned();
        if payload_ty.is_some_and(|ty| matches!(ty, Type::List(_))) && case_list_type.is_none() {
            return Err("Component enum List payloads must use supported primitive or String leaves through 16 levels".into());
        }
        let is_list_payload = case_list_type.is_some();
        if let Some(list_ty) = case_list_type.as_ref() {
            if common_list_type
                .as_ref()
                .is_some_and(|known| known != list_ty)
            {
                return Err("Component enum List payloads must use the same List type".into());
            }
            common_list_type = Some(list_ty.clone());
        }
        let case_record_type = payload_ty
            .filter(|ty| matches!(ty, Type::Struct(_)))
            .cloned();
        let case_record = if let Some(record_ty) = case_record_type.as_ref() {
            if !super::record_adapter::is_public(record_ty, program, resolution) {
                return Err(
                    "Component enum record payloads must be public, non-generic records".into(),
                );
            }
            let record = super::record_adapter::record(record_ty, program)?;
            if common_record_type
                .as_ref()
                .is_some_and(|known| known != record_ty)
            {
                return Err("Component enum record payloads must use the same record type".into());
            }
            common_record_type = Some(record_ty.clone());
            record_layout = Some(record.clone());
            payload_align = payload_align.max(record.align);
            Some(record)
        } else {
            None
        };
        let is_record_payload = case_record.is_some();
        let payload = payload_ty
            .filter(|_| !is_list_payload && !is_record_payload)
            .map(|ty| match ty {
                Type::Primitive(primitive) if *primitive != Primitive::Unit => Ok(*primitive),
                Type::String | Type::Enum(_) if is_borrowed_option_payload => Ok(Primitive::U32),
                Type::String => Ok(Primitive::U32),
                _ => Err("Component enum payloads currently support primitive values, String, or primitive Lists".to_string()),
            })
            .transpose()?;
        if let Some(primitive) =
            payload.or((is_list_payload || is_record_payload).then_some(Primitive::U32))
        {
            let flat = if is_record_payload {
                None
            } else if is_string_payload || is_list_payload || is_borrowed_option_payload {
                Some(ValType::I32)
            } else {
                Some(core_type(primitive))
            };
            let shape = (
                is_string_payload,
                is_list_payload,
                is_record_payload,
                is_borrowed_option_payload,
                flat,
            );
            if payload_shape.is_some_and(|known| known != shape) {
                return Err(
                    "Component enum payloads must use the same canonical value shape".into(),
                );
            }
            payload_shape = Some(shape);
            payload_type = flat;
            string_payload = is_string_payload;
            list_payload = is_list_payload;
            record_payload = is_record_payload;
            borrowed_option_payload = is_borrowed_option_payload;
            let (size, align) = if is_borrowed_option_payload {
                (borrowed_option_depth.unwrap() * 4 + 4, 4)
            } else if is_string_payload || is_list_payload {
                (12, 4)
            } else {
                layout(primitive)
            };
            payload_align = payload_align.max(align);
            cases.push(Case {
                name: variant.name.clone(),
                payload: (!is_string_payload && !is_list_payload && !is_record_payload)
                    .then_some(primitive),
                list_type: case_list_type,
                record_type: case_record_type,
                string_payload: is_string_payload,
                borrowed_option_depth,
                offset: size,
            });
        } else {
            cases.push(Case {
                name: variant.name.clone(),
                payload: None,
                list_type: None,
                record_type: None,
                string_payload: false,
                borrowed_option_depth: None,
                offset: 0,
            });
        }
    }
    let tag_bytes = if variants.len() <= 256 {
        1
    } else if variants.len() <= 65_536 {
        2
    } else {
        4
    };
    let payload_offset =
        align_up(tag_bytes, payload_align).ok_or("enum layout exceeds the Wasm address space")?;
    let mut size = tag_bytes;
    for case in &mut cases {
        if case.payload.is_some()
            || case.string_payload
            || case.list_type.is_some()
            || case.record_type.is_some()
            || case.borrowed_option_depth.is_some()
        {
            case.offset = payload_offset;
            size = size.max(
                payload_offset
                    .checked_add(if case.string_payload || case.list_type.is_some() {
                        12
                    } else if let Some(depth) = case.borrowed_option_depth {
                        depth * 4 + 4
                    } else if case.record_type.is_some() {
                        let record = record_layout.as_ref().unwrap();
                        record.size
                    } else {
                        layout(case.payload.unwrap()).0
                    })
                    .ok_or("enum layout exceeds the Wasm address space")?,
            );
        }
    }
    let align = tag_bytes.max(payload_align);
    size = align_up(size, align).ok_or("enum layout exceeds the Wasm address space")?;
    if definition
        .path
        .module
        .first()
        .is_some_and(|part| part.starts_with('\0'))
    {
        return Err("Component enum types must be public, non-generic declarations".into());
    }
    let module = definition.path.module.join("::");
    let visible = resolution.modules.get(&module).is_some_and(|source| {
        source.syntax.items.iter().any(|item| matches!(&item.kind,
            memobits_syntax::ItemKind::Type { public: true, name, generic_parameters, definition: memobits_syntax::TypeDefinition::Enum(_), .. }
                if name == &definition.path.name && generic_parameters.is_empty()))
    });
    if !visible {
        return Err("Component enum types must be public, non-generic declarations".into());
    }
    let canonical_payload_align = record_layout.as_ref().map_or(payload_align, |record| {
        record.canonical_align.max(payload_align)
    });
    let has_payload = payload_shape.is_some();
    let canonical_payload_offset = if has_payload {
        align_up(4, canonical_payload_align).ok_or("enum layout exceeds the Wasm address space")?
    } else {
        0
    };
    let canonical_size = if has_payload {
        let extent = cases
            .iter()
            .filter_map(|case| {
                (case.payload.is_some()
                    || case.string_payload
                    || case.list_type.is_some()
                    || case.record_type.is_some()
                    || case.borrowed_option_depth.is_some())
                .then(|| {
                    canonical_payload_offset
                        + if case.string_payload || case.list_type.is_some() {
                            8
                        } else if let Some(depth) = case.borrowed_option_depth {
                            depth * 4 + 8
                        } else if case.record_type.is_some() {
                            let record = record_layout.as_ref().unwrap();
                            record.canonical_size
                        } else {
                            layout(case.payload.unwrap()).0
                        }
                })
            })
            .max()
            .unwrap_or(4);
        align_up(extent, canonical_payload_align.max(4))
            .ok_or("enum layout exceeds the Wasm address space")?
    } else {
        0
    };
    let canonical_align = if has_payload {
        canonical_payload_align.max(4)
    } else {
        tag_bytes
    };
    Ok(Enum {
        name: definition.path.name.clone(),
        variants: cases,
        tag_bytes,
        size,
        payload_type,
        string_payload,
        list_payload,
        list_type: common_list_type,
        record_payload,
        borrowed_option_payload,
        record_layout,
        has_payload,
        canonical_payload_offset,
        canonical_size,
        canonical_align,
        align,
    })
}

pub(super) fn encode(
    function: &Function,
    program: &Program,
    resolution: &Resolution,
    memory: MemoryType,
) -> Result<Adapter, String> {
    let borrowed_result_source = function.signature.borrowed_result_source;
    if function
        .signature
        .parameters
        .iter()
        .enumerate()
        .any(|(index, parameter)| {
            parameter.access != Access::Owned
                && !(borrowed_result_source == Some(index) && parameter.ty == Type::String)
        })
    {
        return Err("Component enum parameters must be owned, except for the declared borrowed String result source".into());
    }
    let parameters = function
        .signature
        .parameters
        .iter()
        .enumerate()
        .map(|(index, parameter)| match &parameter.ty {
            Type::Enum(_) => enumeration(&parameter.ty, program, resolution).map(Some),
            Type::Primitive(Primitive::Unit) => Err("Component parameters cannot use Unit".into()),
            Type::Primitive(_) => Ok(None),
            Type::String if borrowed_result_source == Some(index) => Ok(None),
            _ => Err("Component enum adapters support primitive, enum, and the borrowed result source String parameter".into()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result_enum = match function.signature.result.as_ref() {
        Type::Enum(_) => Some(enumeration(
            &function.signature.result,
            program,
            resolution,
        )?),
        Type::Primitive(_) => None,
        _ => return Err("Component enum adapters support primitive and enum results only".into()),
    };
    let has_source_string = borrowed_result_source.is_some();
    let realloc = has_source_string
        || parameters.iter().flatten().any(|enumeration| {
            enumeration.string_payload
                || enumeration.list_payload
                || (enumeration.record_payload
                    && (record_has_string(enumeration) || record_has_lists(enumeration)))
        });
    let has_recursive_lists = parameters.iter().flatten().any(|enumeration| {
        enumeration.list_payload || (enumeration.record_payload && record_has_lists(enumeration))
    }) || result_enum.as_ref().is_some_and(|enumeration| {
        enumeration.list_payload || (enumeration.record_payload && record_has_lists(enumeration))
    });
    let mut inner_parameters = function
        .signature
        .parameters
        .iter()
        .map(|parameter| match parameter.ty {
            Type::Enum(_) | Type::String => Ok(ValType::I32),
            Type::Primitive(primitive) => Ok(core_type(primitive)),
            _ => Err("unsupported Component enum parameter".into()),
        })
        .collect::<Result<Vec<_>, String>>()?;
    if result_enum.is_some() {
        inner_parameters.push(ValType::I32);
    }
    if has_source_string {
        inner_parameters.push(ValType::I32);
    }
    let inner_results = match function.signature.result.as_ref() {
        Type::Enum(_) | Type::Primitive(Primitive::Unit) => Vec::new(),
        Type::Primitive(primitive) => vec![core_type(*primitive)],
        _ => unreachable!(),
    };
    let post_return = result_enum
        .as_ref()
        .is_some_and(|enumeration| enumeration.has_payload);
    let post_return_function = 4 + u32::from(realloc);
    let helpers = has_recursive_lists.then_some(ListHelpers {
        copy: post_return_function + u32::from(post_return),
        release_input: post_return_function + u32::from(post_return) + 1,
        normalize_result: post_return_function + u32::from(post_return) + 2,
        cleanup_result: post_return_function + u32::from(post_return) + 3,
        type_start: 4 + u32::from(realloc) + u32::from(post_return),
    });
    let mut flat_parameters = Vec::new();
    for (index, parameter) in function.signature.parameters.iter().enumerate() {
        if let Some(enumeration) = &parameters[index] {
            flat_parameters.push(ValType::I32);
            if enumeration.record_payload {
                flat_parameters.extend(record_flat_types(enumeration));
            } else if enumeration.payload_type.is_some() {
                flat_parameters.push(enumeration.payload_type.unwrap());
                if enumeration.string_payload || enumeration.list_payload {
                    flat_parameters.push(ValType::I32);
                }
            }
        } else if parameter.ty == Type::String {
            flat_parameters.extend([ValType::I32; 2]);
        } else if let Type::Primitive(primitive) = parameter.ty {
            flat_parameters.push(core_type(primitive));
        }
    }
    let flat_results = if result_enum.is_some() {
        vec![ValType::I32]
    } else {
        match function.signature.result.as_ref() {
            Type::Primitive(Primitive::Unit) => Vec::new(),
            Type::Primitive(primitive) => vec![core_type(*primitive)],
            _ => unreachable!(),
        }
    };
    let mut types = TypeSection::new();
    types.ty().function(inner_parameters, inner_results);
    types.ty().function([ValType::I32], []);
    types.ty().function([ValType::I32], [ValType::I32]);
    types.ty().function(flat_parameters, flat_results);
    if realloc {
        types.ty().function([ValType::I32; 4], [ValType::I32]); // cabi_realloc
    }
    if post_return {
        types.ty().function([ValType::I32], []);
    }
    if has_recursive_lists {
        types.ty().function([ValType::I32; 6], []);
        types.ty().function([ValType::I32; 5], []);
        types.ty().function([ValType::I32; 4], []);
        types.ty().function([ValType::I32; 5], []);
    }
    let mut module = Module::new();
    module.section(&types);
    let mut imports = ImportSection::new();
    imports.import("inner", "memory", EntityType::Memory(memory));
    imports.import("inner", "main", EntityType::Function(0));
    imports.import("inner", "release", EntityType::Function(1));
    imports.import("inner", "reserve", EntityType::Function(2));
    module.section(&imports);
    let mut functions = FunctionSection::new();
    functions.function(3);
    if realloc {
        functions.function(4);
    }
    if post_return {
        functions.function(post_return_function);
    }
    if let Some(helpers) = helpers {
        for offset in 0..4 {
            functions.function(helpers.type_start + offset);
        }
    }
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("main", ExportKind::Func, 3);
    if realloc {
        exports.export("cabi_realloc", ExportKind::Func, 4);
    }
    if post_return {
        exports.export("post-return", ExportKind::Func, post_return_function);
    }
    module.section(&exports);
    let mut code = CodeSection::new();
    code.function(&body(function, &parameters, result_enum.as_ref(), helpers)?);
    if realloc {
        code.function(&realloc_body());
    }
    if post_return {
        let mut release_result = WasmFunction::new([(1, ValType::I32)]);
        if let Some(enumeration) = result_enum.as_ref().filter(|e| {
            e.string_payload || e.list_payload || e.record_payload || e.borrowed_option_payload
        }) {
            for (index, case) in enumeration.variants.iter().enumerate() {
                if !case.string_payload
                    && case.list_type.is_none()
                    && case.record_type.is_none()
                    && case.borrowed_option_depth.is_none()
                {
                    continue;
                }
                release_result
                    .instructions()
                    .local_get(0)
                    .i32_load(memarg(0, 2))
                    .i32_const(index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty);
                if case.record_type.is_some() {
                    for field in record_fields(enumeration) {
                        let offset = enumeration.canonical_payload_offset + field.canonical_offset;
                        match field.ty {
                            Type::String => {
                                release_result
                                    .instructions()
                                    .local_get(0)
                                    .i32_load(memarg(u64::from(offset), 2))
                                    .local_tee(1)
                                    .if_(BlockType::Empty)
                                    .local_get(1)
                                    .i32_const(HEADER)
                                    .i32_sub()
                                    .call(RELEASE)
                                    .end();
                            }
                            Type::List(element) => {
                                let (depth, _width, strings) = list_shape(&Type::List(element));
                                release_result
                                    .instructions()
                                    .local_get(0)
                                    .i32_load(memarg(u64::from(offset), 2))
                                    .local_get(0)
                                    .i32_load(memarg(u64::from(offset + 4), 2))
                                    .i32_const(depth)
                                    .i32_const(strings)
                                    .i32_const(1)
                                    .call(
                                        helpers
                                            .expect("recursive List helpers are present")
                                            .cleanup_result,
                                    );
                            }
                            _ => {}
                        }
                    }
                    release_result.instruction(&I::End);
                    continue;
                }
                if let Some(depth) = case.borrowed_option_depth {
                    for level in 0..depth {
                        release_result
                            .instructions()
                            .local_get(0)
                            .i32_load8_u(memarg(
                                u64::from(enumeration.canonical_payload_offset + level * 4),
                                0,
                            ))
                            .if_(BlockType::Empty);
                    }
                    release_result
                        .instructions()
                        .local_get(0)
                        .i32_load(memarg(
                            u64::from(enumeration.canonical_payload_offset + depth * 4),
                            2,
                        ))
                        .if_(BlockType::Empty)
                        .local_get(0)
                        .i32_load(memarg(
                            u64::from(enumeration.canonical_payload_offset + depth * 4),
                            2,
                        ))
                        .i32_const(HEADER)
                        .i32_sub()
                        .call(RELEASE)
                        .end();
                    for _ in 0..depth {
                        release_result.instruction(&I::End);
                    }
                    release_result.instruction(&I::End);
                    continue;
                }
                if let Some(list_ty) = case.list_type.as_ref() {
                    let (depth, _width, strings) = list_shape(list_ty);
                    release_result
                        .instructions()
                        .local_get(0)
                        .i32_load(memarg(u64::from(enumeration.canonical_payload_offset), 2))
                        .local_get(0)
                        .i32_load(memarg(
                            u64::from(enumeration.canonical_payload_offset + 4),
                            2,
                        ))
                        .i32_const(depth)
                        .i32_const(strings)
                        .i32_const(1)
                        .call(
                            helpers
                                .expect("recursive List helpers are present")
                                .cleanup_result,
                        )
                        .end();
                    continue;
                }
                release_result
                    .instructions()
                    .local_get(0)
                    .i32_load(memarg(u64::from(enumeration.canonical_payload_offset), 2))
                    .local_tee(1)
                    .if_(BlockType::Empty)
                    .local_get(1)
                    .i32_const(HEADER)
                    .i32_sub()
                    .call(RELEASE)
                    .end()
                    .end();
            }
        }
        release_result
            .instructions()
            .local_get(0)
            .i32_const(HEADER)
            .i32_sub()
            .call(RELEASE)
            .end();
        code.function(&release_result);
    }
    if let Some(helpers) = helpers {
        code.function(&super::list_adapter::recursive_copy_list_body(helpers.copy));
        code.function(&super::list_adapter::recursive_release_input_body(
            helpers.release_input,
        ));
        code.function(&super::list_adapter::recursive_normalize_result_body(
            helpers.normalize_result,
        ));
        code.function(&super::list_adapter::recursive_cleanup_result_body(
            helpers.cleanup_result,
        ));
    }
    module.section(&code);
    let bytes = module.finish();
    wasmparser::Validator::new()
        .validate_all(&bytes)
        .map_err(|error| format!("invalid enum adapter core module: {error}"))?;
    Ok(Adapter {
        bytes,
        post_return,
        realloc,
    })
}

fn body(
    function: &Function,
    parameters: &[Option<Enum>],
    result_enum: Option<&Enum>,
    helpers: Option<ListHelpers>,
) -> Result<WasmFunction, String> {
    let borrowed_result_source = function.signature.borrowed_result_source;
    let has_source_string = borrowed_result_source.is_some();
    let mut flat_starts = Vec::with_capacity(parameters.len());
    let mut flat_count = 0u32;
    for (index, parameter) in parameters.iter().enumerate() {
        flat_starts.push(flat_count);
        flat_count += parameter.as_ref().map_or_else(
            || u32::from(function.signature.parameters[index].ty == Type::String) + 1,
            |enumeration| {
                if enumeration.record_payload {
                    1 + enumeration.record_layout.as_ref().unwrap().flat_count
                } else {
                    1 + u32::from(enumeration.payload_type.is_some())
                        + u32::from(enumeration.string_payload || enumeration.list_payload)
                }
            },
        );
    }
    let enum_count = parameters
        .iter()
        .filter(|parameter| parameter.is_some())
        .count() as u32;
    let block_base = flat_count;
    let result_block = block_base + enum_count;
    let mut next_local = result_block + u32::from(result_enum.is_some());
    let result_tag_local = next_local;
    if result_enum.is_some() {
        next_local += 1;
    }
    let result_payload_local = next_local;
    if result_enum
        .and_then(|enumeration| enumeration.payload_type)
        .is_some_and(|_| {
            !result_enum.unwrap().string_payload
                && !result_enum.unwrap().list_payload
                && !result_enum.unwrap().borrowed_option_payload
        })
    {
        next_local += 1;
    }
    let result_string_pointer_local = next_local;
    if result_enum.is_some_and(|enumeration| {
        enumeration.string_payload
            || enumeration.list_payload
            || enumeration.borrowed_option_payload
    }) {
        next_local += 1;
    }
    let result_string_length_local = next_local;
    if result_enum.is_some_and(|enumeration| {
        enumeration.string_payload
            || enumeration.list_payload
            || enumeration.borrowed_option_payload
    }) {
        next_local += 1;
    }
    let result_area_local = next_local;
    let indirect_enum_result = result_enum.is_some_and(|enumeration| enumeration.has_payload);
    if indirect_enum_result {
        next_local += 1;
    }
    let string_block_local = next_local;
    let has_string_parameters = has_source_string
        || parameters.iter().flatten().any(|enumeration| {
            enumeration.string_payload
                || (enumeration.record_payload && record_has_string(enumeration))
        });
    if has_string_parameters {
        next_local += 1;
    }
    let source_descriptor_block_local = next_local;
    if has_source_string {
        next_local += 1;
    }
    let view_descriptor_block_local = next_local;
    let borrowed_option_count = result_enum.as_ref().map_or(0, |enumeration| {
        enumeration
            .variants
            .iter()
            .filter(|case| case.borrowed_option_depth.is_some())
            .count() as u32
    });
    if has_source_string {
        next_local += 1;
    }
    let scalar_result = result_enum.is_none()
        && !matches!(
            function.signature.result.as_ref(),
            Type::Primitive(Primitive::Unit)
        );
    let scalar_result_local = next_local;
    if scalar_result {
        next_local += 1;
    }
    let mut locals = Vec::new();
    if enum_count > 0 {
        locals.push((enum_count, ValType::I32));
    }
    if result_enum.is_some() {
        locals.push((2, ValType::I32));
    }
    if result_enum
        .and_then(|enumeration| enumeration.payload_type)
        .is_some_and(|_| {
            !result_enum.unwrap().string_payload
                && !result_enum.unwrap().list_payload
                && !result_enum.unwrap().borrowed_option_payload
        })
    {
        locals.push((1, result_enum.unwrap().payload_type.unwrap()));
    }
    if result_enum.is_some_and(|enumeration| {
        enumeration.string_payload
            || enumeration.list_payload
            || enumeration.borrowed_option_payload
    }) {
        locals.push((2, ValType::I32));
    }
    if indirect_enum_result {
        locals.push((1, ValType::I32));
    }
    if has_string_parameters {
        locals.push((1, ValType::I32));
    }
    if has_source_string {
        locals.push((2, ValType::I32));
    }
    if scalar_result {
        let Type::Primitive(primitive) = function.signature.result.as_ref() else {
            unreachable!()
        };
        locals.push((1, core_type(*primitive)));
    }
    let mut output = WasmFunction::new(locals);
    if let Some(source_index) = borrowed_result_source {
        if borrowed_option_count == 0 {
            return Err(
                "a borrowed String Component enum result must contain a borrowed Option payload"
                    .into(),
            );
        }
        reserve(&mut output, source_descriptor_block_local, 12);
        let source_flat = flat_starts[source_index];
        output
            .instructions()
            .local_get(source_flat + 1)
            .if_(BlockType::Result(ValType::I32))
            .local_get(source_flat + 1)
            .call(RESERVE)
            .else_()
            .i32_const(0)
            .end()
            .local_set(string_block_local)
            .local_get(source_descriptor_block_local)
            .i32_const(HEADER)
            .i32_add()
            .local_get(string_block_local)
            .if_(BlockType::Result(ValType::I32))
            .local_get(string_block_local)
            .i32_const(HEADER)
            .i32_add()
            .else_()
            .i32_const(0)
            .end()
            .i32_store(memarg(0, 2))
            .local_get(source_descriptor_block_local)
            .i32_const(HEADER + 4)
            .i32_add()
            .local_get(source_flat + 1)
            .i32_store(memarg(0, 2))
            .local_get(source_descriptor_block_local)
            .i32_const(HEADER + 8)
            .i32_add()
            .local_get(string_block_local)
            .i32_store(memarg(0, 2))
            .local_get(source_flat + 1)
            .if_(BlockType::Empty)
            .local_get(string_block_local)
            .i32_const(HEADER)
            .i32_add()
            .local_get(source_flat)
            .local_get(source_flat + 1)
            .memory_copy(0, 0)
            .end();
        reserve(
            &mut output,
            view_descriptor_block_local,
            i32::try_from(borrowed_option_count * 12)
                .map_err(|_| "borrowed view descriptor storage exceeds the Component limit")?,
        );
    }
    let mut ordinal = 0;
    for (parameter_index, enumeration) in parameters.iter().enumerate() {
        let Some(enumeration) = enumeration else {
            continue;
        };
        let block_local = block_base + ordinal;
        ordinal += 1;
        reserve(&mut output, block_local, enumeration.size as i32);
        output
            .instructions()
            .local_get(block_local)
            .i32_const(HEADER)
            .i32_add()
            .local_get(flat_starts[parameter_index]);
        store_tag(&mut output, enumeration.tag_bytes);
        if enumeration.record_payload {
            let fields = super::record_adapter::flattened_fields(
                enumeration.record_layout.as_ref().unwrap(),
            );
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                if case.record_type.is_none() {
                    continue;
                }
                output
                    .instructions()
                    .local_get(flat_starts[parameter_index])
                    .i32_const(case_index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty);
                for field in &fields {
                    let guest_field = HEADER + case.offset as i32 + field.guest_offset as i32;
                    let flat_field = flat_starts[parameter_index] + 1 + field.flat_offset;
                    match &field.ty {
                        Type::Primitive(primitive) => {
                            output
                                .instructions()
                                .local_get(block_local)
                                .i32_const(guest_field)
                                .i32_add()
                                .local_get(flat_field);
                            store_primitive(&mut output, *primitive);
                        }
                        Type::String => {
                            let pointer = flat_field;
                            let length = pointer + 1;
                            output
                                .instructions()
                                .local_get(length)
                                .if_(BlockType::Result(ValType::I32))
                                .local_get(length)
                                .call(RESERVE)
                                .else_()
                                .i32_const(0)
                                .end()
                                .local_set(string_block_local)
                                .local_get(length)
                                .if_(BlockType::Empty)
                                .local_get(string_block_local)
                                .i32_eqz()
                                .if_(BlockType::Empty)
                                .unreachable()
                                .end()
                                .local_get(string_block_local)
                                .i32_const(HEADER)
                                .i32_add()
                                .local_get(pointer)
                                .local_get(length)
                                .memory_copy(0, 0)
                                .end()
                                .local_get(block_local)
                                .i32_const(guest_field)
                                .i32_add()
                                .local_get(string_block_local)
                                .if_(BlockType::Result(ValType::I32))
                                .local_get(string_block_local)
                                .i32_const(HEADER)
                                .i32_add()
                                .else_()
                                .i32_const(0)
                                .end()
                                .i32_store(memarg(0, 2))
                                .local_get(block_local)
                                .i32_const(guest_field + 4)
                                .i32_add()
                                .local_get(length)
                                .i32_store(memarg(0, 2))
                                .local_get(block_local)
                                .i32_const(guest_field + 8)
                                .i32_add()
                                .local_get(string_block_local)
                                .i32_store(memarg(0, 2));
                        }
                        Type::List(list_element) => {
                            let list_ty = Type::List(list_element.clone());
                            let (depth, width, strings) = list_shape(&list_ty);
                            output
                                .instructions()
                                .local_get(flat_field)
                                .local_get(flat_field + 1)
                                .i32_const(depth)
                                .i32_const(width)
                                .i32_const(strings)
                                .local_get(block_local)
                                .i32_const(guest_field)
                                .i32_add()
                                .call(helpers.expect("recursive List helpers are present").copy);
                        }
                        _ => unreachable!("record fields were validated by the record adapter"),
                    }
                }
                output.instruction(&I::End);
            }
        } else if enumeration.list_payload {
            let case = enumeration
                .variants
                .iter()
                .find(|case| case.list_type.is_some())
                .unwrap();
            let pointer = flat_starts[parameter_index] + 1;
            let length = pointer + 1;
            let (depth, width, strings) = list_shape(case.list_type.as_ref().unwrap());
            output
                .instructions()
                .local_get(pointer)
                .local_get(length)
                .i32_const(depth)
                .i32_const(width)
                .i32_const(strings)
                .local_get(block_local)
                .i32_const(HEADER + case.offset as i32)
                .i32_add()
                .call(helpers.expect("recursive List helpers are present").copy);
        } else if enumeration.string_payload {
            let pointer = flat_starts[parameter_index] + 1;
            let length = pointer + 1;
            output
                .instructions()
                .local_get(length)
                .if_(BlockType::Result(ValType::I32))
                .local_get(length)
                .call(RESERVE)
                .else_()
                .i32_const(0)
                .end()
                .local_set(string_block_local)
                .local_get(length)
                .if_(BlockType::Empty)
                .local_get(string_block_local)
                .i32_eqz()
                .if_(BlockType::Empty)
                .unreachable()
                .end()
                .local_get(string_block_local)
                .i32_const(HEADER)
                .i32_add()
                .local_get(pointer)
                .local_get(length)
                .memory_copy(0, 0)
                .end()
                .local_get(block_local)
                .i32_const(
                    HEADER
                        + enumeration
                            .variants
                            .iter()
                            .find(|case| case.string_payload)
                            .unwrap()
                            .offset as i32,
                )
                .i32_add()
                .local_get(string_block_local)
                .if_(BlockType::Result(ValType::I32))
                .local_get(string_block_local)
                .i32_const(HEADER)
                .i32_add()
                .else_()
                .i32_const(0)
                .end()
                .i32_store(memarg(0, 2))
                .local_get(block_local)
                .i32_const(
                    HEADER
                        + enumeration
                            .variants
                            .iter()
                            .find(|case| case.string_payload)
                            .unwrap()
                            .offset as i32
                        + 4,
                )
                .i32_add()
                .local_get(length)
                .i32_store(memarg(0, 2))
                .local_get(block_local)
                .i32_const(
                    HEADER
                        + enumeration
                            .variants
                            .iter()
                            .find(|case| case.string_payload)
                            .unwrap()
                            .offset as i32
                        + 8,
                )
                .i32_add()
                .local_get(string_block_local)
                .i32_store(memarg(0, 2));
        } else if enumeration.payload_type.is_some() {
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                let Some(primitive) = case.payload else {
                    continue;
                };
                output
                    .instructions()
                    .local_get(flat_starts[parameter_index])
                    .i32_const(case_index as i32);
                output.instruction(&I::I32Eq);
                output.instruction(&I::If(BlockType::Empty));
                output
                    .instructions()
                    .local_get(block_local)
                    .i32_const(HEADER + case.offset as i32)
                    .i32_add()
                    .local_get(flat_starts[parameter_index] + 1);
                store_primitive(&mut output, primitive);
                output.instruction(&I::End);
            }
        }
    }
    if let Some(enumeration) = result_enum {
        reserve(&mut output, result_block, enumeration.size as i32);
    }
    ordinal = 0;
    for (index, enumeration) in parameters.iter().enumerate() {
        if enumeration.is_some() {
            output
                .instructions()
                .local_get(block_base + ordinal)
                .i32_const(HEADER)
                .i32_add();
            ordinal += 1;
        } else if function.signature.parameters[index].ty == Type::String {
            output
                .instructions()
                .local_get(source_descriptor_block_local)
                .i32_const(HEADER)
                .i32_add();
        } else {
            output.instruction(&I::LocalGet(flat_starts[index]));
        }
    }
    if result_enum.is_some() {
        output
            .instructions()
            .local_get(result_block)
            .i32_const(HEADER)
            .i32_add();
    }
    if has_source_string {
        output
            .instructions()
            .local_get(view_descriptor_block_local)
            .i32_const(HEADER)
            .i32_add();
    }
    output.instruction(&I::Call(MAIN));
    if let Some(enumeration) = result_enum {
        output
            .instructions()
            .local_get(result_block)
            .i32_const(HEADER)
            .i32_add();
        load_tag(&mut output, enumeration.tag_bytes);
        output.instruction(&I::LocalSet(result_tag_local));
        if enumeration.string_payload || enumeration.list_payload {
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                if !case.string_payload && case.list_type.is_none() {
                    continue;
                }
                output
                    .instructions()
                    .local_get(result_tag_local)
                    .i32_const(case_index as i32);
                output.instruction(&I::I32Eq);
                output.instruction(&I::If(BlockType::Empty));
                output
                    .instructions()
                    .local_get(result_block)
                    .i32_const(HEADER + case.offset as i32)
                    .i32_add()
                    .i32_load(memarg(0, 2))
                    .local_set(result_string_pointer_local)
                    .local_get(result_block)
                    .i32_const(HEADER + case.offset as i32 + 4)
                    .i32_add()
                    .i32_load(memarg(0, 2))
                    .local_set(result_string_length_local);
                output.instruction(&I::End);
            }
        } else if !enumeration.borrowed_option_payload {
            if let Some(payload_type) = enumeration.payload_type {
                zero(&mut output, payload_type);
                output.instruction(&I::LocalSet(result_payload_local));
                for (case_index, case) in enumeration.variants.iter().enumerate() {
                    let Some(primitive) = case.payload else {
                        continue;
                    };
                    output
                        .instructions()
                        .local_get(result_tag_local)
                        .i32_const(case_index as i32);
                    output.instruction(&I::I32Eq);
                    output.instruction(&I::If(BlockType::Empty));
                    output
                        .instructions()
                        .local_get(result_block)
                        .i32_const(HEADER + case.offset as i32)
                        .i32_add();
                    load_primitive(&mut output, primitive);
                    output.instruction(&I::LocalSet(result_payload_local));
                    output.instruction(&I::End);
                }
            }
        }
    } else if scalar_result {
        output.instruction(&I::LocalSet(scalar_result_local));
    }
    for (parameter_index, enumeration) in parameters.iter().enumerate() {
        let Some(enumeration) = enumeration.as_ref() else {
            continue;
        };
        if enumeration.record_payload {
            let fields = record_fields(enumeration);
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                if case.record_type.is_none() {
                    continue;
                }
                output
                    .instructions()
                    .local_get(flat_starts[parameter_index])
                    .i32_const(case_index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty);
                for field in &fields {
                    let pointer = flat_starts[parameter_index] + 1 + field.flat_offset;
                    match &field.ty {
                        Type::String => {
                            output
                                .instructions()
                                .local_get(pointer)
                                .if_(BlockType::Empty)
                                .local_get(pointer)
                                .i32_const(HEADER)
                                .i32_sub()
                                .call(RELEASE)
                                .end();
                        }
                        Type::List(element) => {
                            let (depth, _width, strings) = list_shape(&Type::List(element.clone()));
                            output
                                .instructions()
                                .local_get(pointer)
                                .local_get(pointer + 1)
                                .i32_const(depth)
                                .i32_const(strings)
                                .i32_const(1)
                                .call(
                                    helpers
                                        .expect("recursive List helpers are present")
                                        .release_input,
                                );
                        }
                        _ => {}
                    }
                }
                output.instruction(&I::End);
            }
            continue;
        }
        if !enumeration.string_payload && !enumeration.list_payload {
            continue;
        }
        let pointer = flat_starts[parameter_index] + 1;
        if enumeration.list_payload {
            let list_ty = enumeration.list_type.as_ref().unwrap();
            let (depth, _width, strings) = list_shape(list_ty);
            output
                .instructions()
                .local_get(pointer)
                .local_get(pointer + 1)
                .i32_const(depth)
                .i32_const(strings)
                .i32_const(1)
                .call(
                    helpers
                        .expect("recursive List helpers are present")
                        .release_input,
                );
        } else {
            output
                .instructions()
                .local_get(pointer)
                .if_(BlockType::Empty)
                .local_get(pointer)
                .i32_const(HEADER)
                .i32_sub()
                .call(RELEASE)
                .end();
        }
    }
    ordinal = 0;
    for (parameter_index, enumeration) in parameters.iter().enumerate() {
        let Some(enumeration) = enumeration.as_ref() else {
            continue;
        };
        let block_local = block_base + ordinal;
        ordinal += 1;
        if !enumeration.record_payload {
            continue;
        }
        let fields = record_fields(enumeration);
        for (case_index, case) in enumeration.variants.iter().enumerate() {
            if case.record_type.is_none() {
                continue;
            }
            output
                .instructions()
                .local_get(flat_starts[parameter_index])
                .i32_const(case_index as i32)
                .i32_eq()
                .if_(BlockType::Empty);
            for field in &fields {
                let guest_field = HEADER + case.offset as i32 + field.guest_offset as i32;
                match &field.ty {
                    Type::String => {
                        output
                            .instructions()
                            .local_get(block_local)
                            .i32_const(guest_field + 8)
                            .i32_add()
                            .i32_load(memarg(0, 2))
                            .if_(BlockType::Empty)
                            .local_get(block_local)
                            .i32_const(guest_field + 8)
                            .i32_add()
                            .i32_load(memarg(0, 2))
                            .call(RELEASE)
                            .end();
                    }
                    Type::List(element) => {
                        let (depth, _width, strings) = list_shape(&Type::List(element.clone()));
                        output
                            .instructions()
                            .local_get(block_local)
                            .i32_const(guest_field)
                            .i32_add()
                            .i32_load(memarg(0, 2))
                            .local_get(block_local)
                            .i32_const(guest_field + 4)
                            .i32_add()
                            .i32_load(memarg(0, 2))
                            .i32_const(depth)
                            .i32_const(strings)
                            .i32_const(1)
                            .call(
                                helpers
                                    .expect("recursive List helpers are present")
                                    .cleanup_result,
                            );
                    }
                    _ => {}
                }
            }
            output.instruction(&I::End);
        }
    }
    ordinal = 0;
    for _ in parameters.iter().flatten() {
        output
            .instructions()
            .local_get(block_base + ordinal)
            .call(RELEASE);
        ordinal += 1;
    }
    if result_enum.is_some_and(|enumeration| {
        !enumeration.list_payload
            && !enumeration.record_payload
            && !enumeration.borrowed_option_payload
    }) {
        output.instructions().local_get(result_block).call(RELEASE);
    }
    if result_enum.is_some() {
        if let Some(enumeration) = result_enum.filter(|enumeration| enumeration.has_payload) {
            reserve(
                &mut output,
                result_area_local,
                enumeration.canonical_size as i32,
            );
            output
                .instructions()
                .local_get(result_area_local)
                .i32_const(HEADER)
                .i32_add();
            output.instruction(&I::LocalGet(result_tag_local));
            output.instruction(&I::I32Store(memarg(0, 2)));
            if enumeration.borrowed_option_payload {
                let mut view_ordinal = 0u32;
                for (case_index, case) in enumeration.variants.iter().enumerate() {
                    let Some(depth) = case.borrowed_option_depth else {
                        continue;
                    };
                    output
                        .instructions()
                        .local_get(result_tag_local)
                        .i32_const(case_index as i32)
                        .i32_eq()
                        .if_(BlockType::Empty);
                    let guest_option = HEADER + case.offset as i32;
                    let canonical_option = HEADER + enumeration.canonical_payload_offset as i32;
                    output
                        .instructions()
                        .local_get(result_area_local)
                        .i32_const(canonical_option + (depth * 4) as i32)
                        .i32_add()
                        .i32_const(0)
                        .i32_store(memarg(0, 2))
                        .local_get(result_area_local)
                        .i32_const(canonical_option + (depth * 4) as i32 + 4)
                        .i32_add()
                        .i32_const(0)
                        .i32_store(memarg(0, 2));
                    for level in 0..depth {
                        let offset = (level * 4) as i32;
                        output
                            .instructions()
                            .local_get(result_block)
                            .i32_const(guest_option + offset)
                            .i32_add()
                            .i32_load8_u(memarg(0, 0))
                            .i32_eqz()
                            .local_set(result_tag_local)
                            .local_get(result_area_local)
                            .i32_const(canonical_option + offset)
                            .i32_add()
                            .local_get(result_tag_local)
                            .i32_store8(memarg(0, 0))
                            .local_get(result_tag_local)
                            .if_(BlockType::Empty);
                    }
                    let descriptor_offset = (depth * 4) as i32;
                    output
                        .instructions()
                        .local_get(result_block)
                        .i32_const(guest_option + descriptor_offset)
                        .i32_add()
                        .i32_load(memarg(0, 2))
                        .local_tee(result_string_pointer_local)
                        .i32_load(memarg(0, 2))
                        .local_set(result_string_pointer_local)
                        .local_get(result_block)
                        .i32_const(guest_option + descriptor_offset)
                        .i32_add()
                        .i32_load(memarg(0, 2))
                        .i32_load(memarg(4, 2))
                        .local_set(result_string_length_local)
                        .local_get(result_string_length_local)
                        .if_(BlockType::Result(ValType::I32))
                        .local_get(result_string_length_local)
                        .call(RESERVE)
                        .else_()
                        .i32_const(0)
                        .end()
                        .local_set(string_block_local)
                        .local_get(result_string_length_local)
                        .if_(BlockType::Empty)
                        .local_get(string_block_local)
                        .i32_const(HEADER)
                        .i32_add()
                        .local_get(result_string_pointer_local)
                        .local_get(result_string_length_local)
                        .memory_copy(0, 0)
                        .end()
                        .local_get(result_area_local)
                        .i32_const(canonical_option + descriptor_offset)
                        .i32_add()
                        .local_get(string_block_local)
                        .if_(BlockType::Result(ValType::I32))
                        .local_get(string_block_local)
                        .i32_const(HEADER)
                        .i32_add()
                        .else_()
                        .i32_const(0)
                        .end()
                        .i32_store(memarg(0, 2))
                        .local_get(result_area_local)
                        .i32_const(canonical_option + descriptor_offset + 4)
                        .i32_add()
                        .local_get(result_string_length_local)
                        .i32_store(memarg(0, 2));
                    for _ in 0..depth {
                        output.instruction(&I::End);
                    }
                    output.instruction(&I::End);
                    view_ordinal += 1;
                }
                let _ = view_ordinal;
            } else if enumeration.record_payload {
                let fields = super::record_adapter::flattened_fields(
                    enumeration.record_layout.as_ref().unwrap(),
                );
                for (case_index, case) in enumeration.variants.iter().enumerate() {
                    if case.record_type.is_none() {
                        continue;
                    }
                    output
                        .instructions()
                        .local_get(result_tag_local)
                        .i32_const(case_index as i32)
                        .i32_eq()
                        .if_(BlockType::Empty);
                    for field in &fields {
                        let guest_field = HEADER + case.offset as i32 + field.guest_offset as i32;
                        let canonical_field = HEADER
                            + enumeration.canonical_payload_offset as i32
                            + field.canonical_offset as i32;
                        match &field.ty {
                            Type::Primitive(primitive) => {
                                output
                                    .instructions()
                                    .local_get(result_area_local)
                                    .i32_const(canonical_field)
                                    .i32_add()
                                    .local_get(result_block)
                                    .i32_const(guest_field)
                                    .i32_add();
                                load_primitive(&mut output, *primitive);
                                store_primitive(&mut output, *primitive);
                            }
                            Type::String => {
                                output
                                    .instructions()
                                    .local_get(result_area_local)
                                    .i32_const(canonical_field)
                                    .i32_add()
                                    .local_get(result_block)
                                    .i32_const(guest_field)
                                    .i32_add()
                                    .i32_load(memarg(0, 2))
                                    .i32_store(memarg(0, 2))
                                    .local_get(result_area_local)
                                    .i32_const(canonical_field + 4)
                                    .i32_add()
                                    .local_get(result_block)
                                    .i32_const(guest_field + 4)
                                    .i32_add()
                                    .i32_load(memarg(0, 2))
                                    .i32_store(memarg(0, 2));
                            }
                            Type::List(element) => {
                                let (depth, _width, strings) =
                                    list_shape(&Type::List(element.clone()));
                                output
                                    .instructions()
                                    .local_get(result_block)
                                    .i32_const(guest_field)
                                    .i32_add()
                                    .i32_const(depth)
                                    .i32_const(strings)
                                    .local_get(result_area_local)
                                    .i32_const(canonical_field)
                                    .i32_add()
                                    .call(
                                        helpers
                                            .expect("recursive List helpers are present")
                                            .normalize_result,
                                    );
                            }
                            _ => unreachable!("record fields were validated by the record adapter"),
                        }
                    }
                    output.instruction(&I::End);
                }
                output.instructions().local_get(result_block).call(RELEASE);
            } else if enumeration.string_payload {
                output
                    .instructions()
                    .local_get(result_area_local)
                    .i32_const(HEADER + enumeration.canonical_payload_offset as i32)
                    .i32_add()
                    .local_get(result_string_pointer_local)
                    .i32_store(memarg(0, 2))
                    .local_get(result_area_local)
                    .i32_const(HEADER + enumeration.canonical_payload_offset as i32 + 4)
                    .i32_add()
                    .local_get(result_string_length_local)
                    .i32_store(memarg(0, 2));
            } else if enumeration.list_payload {
                for (case_index, case) in enumeration.variants.iter().enumerate() {
                    let Some(list_ty) = case.list_type.as_ref() else {
                        continue;
                    };
                    let (depth, _width, strings) = list_shape(list_ty);
                    output
                        .instructions()
                        .local_get(result_tag_local)
                        .i32_const(case_index as i32)
                        .i32_eq()
                        .if_(BlockType::Empty)
                        .local_get(result_block)
                        .i32_const(HEADER + case.offset as i32)
                        .i32_add()
                        .i32_const(depth)
                        .i32_const(strings)
                        .local_get(result_area_local)
                        .i32_const(HEADER + enumeration.canonical_payload_offset as i32)
                        .i32_add()
                        .call(
                            helpers
                                .expect("recursive List helpers are present")
                                .normalize_result,
                        )
                        .end();
                }
                output.instructions().local_get(result_block).call(RELEASE);
            } else {
                // The active case determines the canonical payload width.
                for (case_index, case) in enumeration.variants.iter().enumerate() {
                    let Some(primitive) = case.payload else {
                        continue;
                    };
                    output
                        .instructions()
                        .local_get(result_tag_local)
                        .i32_const(case_index as i32);
                    output.instruction(&I::I32Eq);
                    output.instruction(&I::If(BlockType::Empty));
                    output
                        .instructions()
                        .local_get(result_area_local)
                        .i32_const(HEADER + enumeration.canonical_payload_offset as i32)
                        .i32_add()
                        .local_get(result_payload_local);
                    store_primitive(&mut output, primitive);
                    output.instruction(&I::End);
                }
            }
            if enumeration.borrowed_option_payload {
                output
                    .instructions()
                    .local_get(result_block)
                    .call(RELEASE)
                    .local_get(view_descriptor_block_local)
                    .call(RELEASE)
                    .local_get(source_descriptor_block_local)
                    .i32_const(HEADER + 8)
                    .i32_add()
                    .i32_load(memarg(0, 2))
                    .if_(BlockType::Empty)
                    .local_get(source_descriptor_block_local)
                    .i32_const(HEADER + 8)
                    .i32_add()
                    .i32_load(memarg(0, 2))
                    .call(RELEASE)
                    .end()
                    .local_get(source_descriptor_block_local)
                    .call(RELEASE);
            }
            output
                .instructions()
                .local_get(result_area_local)
                .i32_const(HEADER)
                .i32_add();
        } else {
            output.instruction(&I::LocalGet(result_tag_local));
        }
    } else if scalar_result {
        output.instruction(&I::LocalGet(scalar_result_local));
    }
    output.instruction(&I::End);
    let _ = next_local;
    Ok(output)
}

fn reserve(body: &mut WasmFunction, local: u32, bytes: i32) {
    body.instructions()
        .i32_const(bytes)
        .call(RESERVE)
        .local_tee(local)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end();
}

fn realloc_body() -> WasmFunction {
    const OLD_PTR: u32 = 0;
    const OLD_SIZE: u32 = 1;
    const ALIGN: u32 = 2;
    const NEW_SIZE: u32 = 3;
    const BLOCK: u32 = 4;
    const NEW_PTR: u32 = 5;
    const COPY_LEN: u32 = 6;
    let mut body = WasmFunction::new([(3, ValType::I32)]);
    body.instructions()
        .local_get(ALIGN)
        .i32_eqz()
        .local_get(ALIGN)
        .i32_const(8)
        .i32_gt_u()
        .i32_or()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(NEW_SIZE)
        .i32_eqz()
        .if_(BlockType::Result(ValType::I32))
        .local_get(OLD_PTR)
        .if_(BlockType::Empty)
        .local_get(OLD_PTR)
        .i32_const(HEADER)
        .i32_sub()
        .call(RELEASE)
        .end()
        .i32_const(0)
        .else_()
        .local_get(NEW_SIZE)
        .call(RESERVE)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .local_set(NEW_PTR)
        .local_get(OLD_SIZE)
        .local_get(NEW_SIZE)
        .i32_lt_u()
        .if_(BlockType::Result(ValType::I32))
        .local_get(OLD_SIZE)
        .else_()
        .local_get(NEW_SIZE)
        .end()
        .local_set(COPY_LEN)
        .local_get(OLD_PTR)
        .i32_eqz()
        .if_(BlockType::Empty)
        .else_()
        .local_get(NEW_PTR)
        .local_get(OLD_PTR)
        .local_get(COPY_LEN)
        .memory_copy(0, 0)
        .local_get(OLD_PTR)
        .i32_const(HEADER)
        .i32_sub()
        .call(RELEASE)
        .end()
        .local_get(NEW_PTR)
        .end()
        .end();
    body
}

fn store_tag(body: &mut WasmFunction, bytes: u32) {
    match bytes {
        1 => body.instruction(&I::I32Store8(memarg(0, 0))),
        2 => body.instruction(&I::I32Store16(memarg(0, 1))),
        _ => body.instruction(&I::I32Store(memarg(0, 2))),
    };
}
fn load_tag(body: &mut WasmFunction, bytes: u32) {
    match bytes {
        1 => body.instruction(&I::I32Load8U(memarg(0, 0))),
        2 => body.instruction(&I::I32Load16U(memarg(0, 1))),
        _ => body.instruction(&I::I32Load(memarg(0, 2))),
    };
}
fn store_primitive(body: &mut WasmFunction, primitive: Primitive) {
    match primitive {
        Primitive::Bool | Primitive::I8 | Primitive::U8 => {
            body.instruction(&I::I32Store8(memarg(0, 0)))
        }
        Primitive::I16 | Primitive::U16 => body.instruction(&I::I32Store16(memarg(0, 1))),
        Primitive::I32 | Primitive::U32 | Primitive::Char => {
            body.instruction(&I::I32Store(memarg(0, 2)))
        }
        Primitive::F32 => body.instruction(&I::F32Store(memarg(0, 2))),
        Primitive::I64 | Primitive::U64 => body.instruction(&I::I64Store(memarg(0, 3))),
        Primitive::F64 => body.instruction(&I::F64Store(memarg(0, 3))),
        Primitive::Unit => unreachable!(),
    };
}
fn load_primitive(body: &mut WasmFunction, primitive: Primitive) {
    match primitive {
        Primitive::Bool | Primitive::U8 => body.instruction(&I::I32Load8U(memarg(0, 0))),
        Primitive::I8 => body.instruction(&I::I32Load8S(memarg(0, 0))),
        Primitive::U16 => body.instruction(&I::I32Load16U(memarg(0, 1))),
        Primitive::I16 => body.instruction(&I::I32Load16S(memarg(0, 1))),
        Primitive::I32 | Primitive::U32 | Primitive::Char => {
            body.instruction(&I::I32Load(memarg(0, 2)))
        }
        Primitive::F32 => body.instruction(&I::F32Load(memarg(0, 2))),
        Primitive::I64 | Primitive::U64 => body.instruction(&I::I64Load(memarg(0, 3))),
        Primitive::F64 => body.instruction(&I::F64Load(memarg(0, 3))),
        Primitive::Unit => unreachable!(),
    };
}
fn zero(body: &mut WasmFunction, ty: ValType) {
    match ty {
        ValType::I32 => {
            body.instruction(&I::I32Const(0));
        }
        ValType::I64 => {
            body.instruction(&I::I64Const(0));
        }
        ValType::F32 => {
            body.instruction(&I::F32Const(0.0.into()));
        }
        ValType::F64 => {
            body.instruction(&I::F64Const(0.0.into()));
        }
        _ => unreachable!(),
    }
}
fn core_type(primitive: Primitive) -> ValType {
    match primitive {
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
        Primitive::Unit => unreachable!(),
    }
}
fn list_shape(ty: &Type) -> (i32, i32, i32) {
    let mut depth = 0;
    let mut leaf = ty;
    while let Type::List(element) = leaf {
        depth += 1;
        leaf = element;
    }
    let (width, strings) = match leaf {
        Type::Primitive(primitive) => (layout(*primitive).0 as i32, 0),
        Type::String => (0, 1),
        _ => unreachable!("enum List payloads are validated before adapter generation"),
    };
    (depth, width, strings)
}
fn record_flat_types(enumeration: &Enum) -> Vec<ValType> {
    let mut flat = Vec::new();
    for field in
        super::record_adapter::flattened_fields(enumeration.record_layout.as_ref().unwrap())
    {
        match field.ty {
            Type::Primitive(primitive) => flat.push(core_type(primitive)),
            Type::String | Type::List(_) => flat.extend([ValType::I32, ValType::I32]),
            _ => unreachable!("record enum payloads are validated by the record adapter"),
        }
    }
    flat
}

pub(super) fn flat_types(enumeration: &Enum) -> Vec<ValType> {
    let mut flat = vec![ValType::I32];
    if enumeration.record_payload {
        flat.extend(record_flat_types(enumeration));
    } else if let Some(payload) = enumeration.payload_type {
        flat.push(payload);
        if enumeration.string_payload || enumeration.list_payload {
            flat.push(ValType::I32);
        }
    }
    flat
}
fn record_fields(enumeration: &Enum) -> Vec<super::record_adapter::Field> {
    super::record_adapter::flattened_fields(enumeration.record_layout.as_ref().unwrap())
}
fn record_has_string(enumeration: &Enum) -> bool {
    record_fields(enumeration)
        .iter()
        .any(|field| field.ty == Type::String)
}
fn record_has_lists(enumeration: &Enum) -> bool {
    record_fields(enumeration)
        .iter()
        .any(|field| matches!(field.ty, Type::List(_)))
}
fn layout(primitive: Primitive) -> (u32, u32) {
    match primitive {
        Primitive::Bool | Primitive::I8 | Primitive::U8 => (1, 1),
        Primitive::I16 | Primitive::U16 => (2, 2),
        Primitive::I32 | Primitive::U32 | Primitive::Char | Primitive::F32 => (4, 4),
        Primitive::I64 | Primitive::U64 | Primitive::F64 => (8, 8),
        Primitive::Unit => unreachable!(),
    }
}
fn align_up(value: u32, align: u32) -> Option<u32> {
    value
        .checked_add(align - 1)
        .map(|value| value & !(align - 1))
}
fn memarg(offset: u64, align: u32) -> MemArg {
    MemArg {
        offset,
        align,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}
