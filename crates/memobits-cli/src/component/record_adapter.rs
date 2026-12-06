//! Canonical ABI adapter for public records with primitive and owned fields.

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
const ADAPTER: u32 = 3;
const REALLOC: u32 = 4;
const HEADER: i32 = 8;

#[derive(Clone, Copy)]
struct StringListHelpers {
    copy: u32,
    release_input: u32,
    normalize_result: u32,
    cleanup_result: u32,
}

#[derive(Clone, Copy)]
struct RecursiveListHelpers {
    copy: u32,
    release_input: u32,
    normalize_result: u32,
    cleanup_result: u32,
}

#[derive(Clone)]
pub(super) struct Field {
    pub name: String,
    pub ty: Type,
    pub guest_offset: u32,
    pub canonical_offset: u32,
    pub flat_offset: u32,
    pub(super) children: Vec<Field>,
    pub(super) enum_layout: Option<Box<super::variant_adapter::Enum>>,
    pub(super) borrowed_option_depth: Option<u32>,
}

#[derive(Clone)]
pub(super) struct Record {
    pub name: String,
    pub fields: Vec<Field>,
    pub size: u32,
    pub canonical_size: u32,
    pub flat_count: u32,
    pub(super) align: u32,
    pub(super) canonical_align: u32,
}

pub(super) struct Adapter {
    pub bytes: Vec<u8>,
    pub post_return: bool,
    pub realloc: bool,
}

pub(super) fn supports(ty: &Type) -> bool {
    matches!(ty, Type::Struct(_) | Type::Array { .. })
}

pub(super) fn record(ty: &Type, program: &Program) -> Result<Record, String> {
    record_inner(ty, program, None, false)
}

pub(super) fn error_record(ty: &Type, program: &Program) -> Result<Record, String> {
    record_inner(ty, program, None, true)
}

pub(super) fn record_with_resolution(
    ty: &Type,
    program: &Program,
    resolution: &Resolution,
) -> Result<Record, String> {
    record_inner(ty, program, Some(resolution), false)
}

fn record_inner(
    ty: &Type,
    program: &Program,
    resolution: Option<&Resolution>,
    allow_unit_enums: bool,
) -> Result<Record, String> {
    if let Type::Array { element, len } = ty {
        if *len == 0 {
            return Err("Component fixed arrays must have a non-zero length".into());
        }
        let (element_size, element_align, canonical_element_size, canonical_element_align, flat_width, children, enum_layout) =
            match element.as_ref() {
                Type::Primitive(primitive) if *primitive != Primitive::Unit => {
                    let (size, align) = layout(*primitive);
                    (size, align, size, align, 1, Vec::new(), None)
                }
                Type::String => (12, 4, 8, 4, 2, Vec::new(), None),
                Type::List(list_element)
                    if is_supported_list_element(list_element) && list_depth(element) <= 16 =>
                {
                    (12, 4, 8, 4, 2, Vec::new(), None)
                }
                Type::Enum(_) if borrowed_string_option_depth(program, element).is_some() => {
                    let depth = borrowed_string_option_depth(program, element).unwrap();
                    (
                        depth * 4 + 4,
                        4,
                        depth * 4 + 8,
                        4,
                        depth + 2,
                        Vec::new(),
                        None,
                    )
                }
                Type::Enum(id) if allow_unit_enums && is_error_enum(program, *id) => {
                    let (size, align, canonical_size, canonical_align) =
                        error_enum_layout(program, *id)?;
                    (size, align, canonical_size, canonical_align, 1, Vec::new(), None)
                }
                Type::Enum(_) => {
                    let resolution = resolution.ok_or(
                        "Component payload enum arrays require resolved public enum metadata",
                    )?;
                    let enumeration = super::variant_adapter::enumeration(
                        element,
                        program,
                        resolution,
                    )?;
                    let canonical_size = if enumeration.has_payload {
                        enumeration.canonical_size
                    } else {
                        enumeration.tag_bytes
                    };
                    let flat_width =
                        super::variant_adapter::flat_types(&enumeration).len() as u32;
                    (
                        enumeration.size,
                        enumeration.align,
                        canonical_size,
                        enumeration.canonical_align,
                        flat_width,
                        Vec::new(),
                        Some(Box::new(enumeration)),
                    )
                }
                Type::Struct(_) => {
                    let nested = record_inner(element, program, resolution, allow_unit_enums)?;
                    (
                        nested.size,
                        nested.align,
                        nested.canonical_size,
                        nested.canonical_align,
                        nested.flat_count,
                        nested.fields,
                        None,
                    )
                }
                Type::Array { .. } => {
                    let nested = record_inner(element, program, resolution, allow_unit_enums)?;
                    (
                        nested.size,
                        nested.align,
                        nested.canonical_size,
                        nested.canonical_align,
                        nested.flat_count,
                        nested.fields,
                        None,
                    )
                }
                Type::Primitive(Primitive::Unit) => {
                    return Err("Component fixed arrays cannot contain Unit".into())
                }
                _ => {
                    return Err(
                        "Component fixed arrays support primitive, String, supported List, and nested fixed array elements only".into(),
                    )
                }
            };
        let total_size = element_size
            .checked_mul(*len)
            .ok_or("fixed array layout exceeds the Wasm address space")?;
        let canonical_size = canonical_element_size
            .checked_mul(*len)
            .ok_or("fixed array layout exceeds the Wasm address space")?;
        let flat_count = flat_width
            .checked_mul(*len)
            .ok_or("fixed array flattening exceeds the canonical ABI limit")?;
        let fields = (0..*len)
            .map(|index| {
                Ok(Field {
                    name: index.to_string(),
                    ty: (**element).clone(),
                    guest_offset: index
                        .checked_mul(element_size)
                        .ok_or("fixed array layout exceeds the Wasm address space")?,
                    canonical_offset: index
                        .checked_mul(canonical_element_size)
                        .ok_or("fixed array layout exceeds the Wasm address space")?,
                    flat_offset: index
                        .checked_mul(flat_width)
                        .ok_or("fixed array flattening exceeds the canonical ABI limit")?,
                    children: children.clone(),
                    enum_layout: enum_layout.clone(),
                    borrowed_option_depth: borrowed_string_option_depth(program, element),
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        return Ok(Record {
            name: "FixedArray".into(),
            fields,
            size: total_size,
            canonical_size,
            flat_count,
            align: element_align,
            canonical_align: canonical_element_align,
        });
    }
    let Type::Struct(id) = ty else {
        return Err("expected a record type".into());
    };
    let definition = program
        .types
        .get(id.0 as usize)
        .ok_or("record type ID is out of range")?;
    let TypeDefKind::Struct { fields } = &definition.kind else {
        return Err("Component records currently support structs only".into());
    };
    if fields.is_empty() {
        return Err("Component records must contain at least one field".into());
    }
    let mut offset = 0u32;
    let mut canonical_offset = 0u32;
    let mut record_align = 1u32;
    let mut canonical_align = 1u32;
    let mut flat_offset = 0u32;
    let mut output = Vec::with_capacity(fields.len());
    for field in fields {
        if matches!(field.ty, Type::List(_)) && list_depth(&field.ty) > 16 {
            return Err("Component record List fields support at most 16 nesting levels".into());
        }
        let (guest_size, guest_align, canonical_size, canonical_align_for_field, _flat_width, children) =
            match &field.ty {
                Type::Primitive(primitive) if *primitive != Primitive::Unit => {
                    let (size, align) = layout(*primitive);
                    (size, align, size, align, 1, Vec::new())
                }
                Type::Primitive(Primitive::Unit) => {
                    return Err("Component records cannot contain Unit fields".into())
                }
                Type::String => (12, 4, 8, 4, 2, Vec::new()),
                Type::List(element)
                    if is_supported_list_element(element) && list_depth(&field.ty) <= 16 =>
                {
                    (12, 4, 8, 4, 2, Vec::new())
                }
                Type::Enum(_) if borrowed_string_option_depth(program, &field.ty).is_some() => {
                    let depth = borrowed_string_option_depth(program, &field.ty).unwrap();
                    (
                        depth * 4 + 4,
                        4,
                        depth * 4 + 8,
                        4,
                        depth + 2,
                        Vec::new(),
                    )
                }
                Type::Enum(id) if allow_unit_enums && is_error_enum(program, *id) => {
                    let (size, align, canonical_size, canonical_align) =
                        error_enum_layout(program, *id)?;
                    (size, align, canonical_size, canonical_align, 1, Vec::new())
                }
                Type::Struct(_) | Type::Array { .. } => {
                    let nested = record_inner(&field.ty, program, resolution, allow_unit_enums)?;
                    (
                        nested.size,
                        nested.align,
                        nested.canonical_size,
                        nested.canonical_align,
                        nested.flat_count,
                        nested.fields,
                    )
                }
                _ => {
                    return Err("Component records currently support primitive, String, and primitive or String List fields only".into())
                }
            };
        let (_, align) = (guest_size, guest_align);
        offset = align_up(offset, align).ok_or("record layout exceeds the Wasm address space")?;
        canonical_offset = align_up(canonical_offset, canonical_align_for_field)
            .ok_or("record layout exceeds the Wasm address space")?;
        output.push(Field {
            name: field.name.clone(),
            ty: field.ty.clone(),
            guest_offset: offset,
            canonical_offset,
            flat_offset,
            children,
            enum_layout: None,
            borrowed_option_depth: borrowed_string_option_depth(program, &field.ty),
        });
        offset = offset
            .checked_add(guest_size)
            .ok_or("record layout exceeds the Wasm address space")?;
        record_align = record_align.max(align);
        canonical_offset = canonical_offset
            .checked_add(canonical_size)
            .ok_or("record layout exceeds the Wasm address space")?;
        canonical_align = canonical_align.max(canonical_align_for_field);
        flat_offset += _flat_width;
    }
    let size =
        align_up(offset, record_align).ok_or("record layout exceeds the Wasm address space")?;
    let canonical_size = align_up(canonical_offset, canonical_align)
        .ok_or("record layout exceeds the Wasm address space")?;
    Ok(Record {
        name: definition.path.name.clone(),
        fields: output,
        size,
        canonical_size,
        flat_count: flat_offset,
        align: record_align,
        canonical_align,
    })
}

pub(super) fn flattened_fields(record: &Record) -> Vec<Field> {
    fn walk(
        fields: &[Field],
        guest_base: u32,
        canonical_base: u32,
        flat_base: u32,
        output: &mut Vec<Field>,
    ) {
        for field in fields {
            let guest_offset = guest_base + field.guest_offset;
            let canonical_offset = canonical_base + field.canonical_offset;
            let flat_offset = flat_base + field.flat_offset;
            if field.children.is_empty() {
                output.push(Field {
                    name: field.name.clone(),
                    ty: field.ty.clone(),
                    guest_offset,
                    canonical_offset,
                    flat_offset,
                    children: Vec::new(),
                    enum_layout: field.enum_layout.clone(),
                    borrowed_option_depth: field.borrowed_option_depth,
                });
            } else {
                walk(
                    &field.children,
                    guest_offset,
                    canonical_offset,
                    flat_offset,
                    output,
                );
            }
        }
    }

    let mut output = Vec::new();
    walk(&record.fields, 0, 0, 0, &mut output);
    output
}

fn is_supported_list_element(ty: &Type) -> bool {
    *ty == Type::String
        || matches!(ty, Type::List(element) if is_supported_list_element(element))
        || matches!(
            ty,
            Type::Primitive(
                Primitive::Bool
                    | Primitive::Char
                    | Primitive::I8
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
        )
}

fn list_depth(ty: &Type) -> usize {
    let mut current = ty;
    let mut depth = 0;
    while let Type::List(element) = current {
        current = element;
        depth += 1;
    }
    depth
}

fn list_leaf(ty: &Type) -> &Type {
    let mut current = ty;
    while let Type::List(element) = current {
        current = element;
    }
    current
}

fn list_shape(ty: &Type) -> (i32, i32, i32) {
    let leaf = list_leaf(ty);
    let width = match leaf {
        Type::Primitive(primitive) => layout(*primitive).0 as i32,
        Type::String => 0,
        _ => unreachable!("supported Lists have primitive or String leaves"),
    };
    (
        list_depth(ty) as i32,
        width,
        i32::from(*leaf == Type::String),
    )
}

fn is_recursive_list(ty: &Type) -> bool {
    list_depth(ty) >= 2 && list_depth(ty) <= 16 && is_supported_list_element(ty)
}

fn is_string_list(ty: &Type) -> bool {
    matches!(ty, Type::List(element) if **element == Type::String)
}

fn field_list_type(field: &Field) -> Option<&Type> {
    if matches!(field.ty, Type::List(_)) {
        Some(&field.ty)
    } else {
        field
            .enum_layout
            .as_ref()
            .and_then(|enumeration| enumeration.list_type.as_ref())
    }
}

fn enum_record_fields(field: &Field) -> Vec<Field> {
    field
        .enum_layout
        .as_ref()
        .and_then(|enumeration| enumeration.record_layout.as_ref())
        .map(flattened_fields)
        .unwrap_or_default()
}

fn field_has_string(field: &Field) -> bool {
    field.ty == Type::String
        || field
            .enum_layout
            .as_ref()
            .is_some_and(|enumeration| enumeration.string_payload)
        || enum_record_fields(field)
            .iter()
            .any(|nested| nested.ty == Type::String)
}

fn field_has_borrowed_option(field: &Field) -> bool {
    field.borrowed_option_depth.is_some()
}

fn borrowed_string_option_depth(program: &Program, ty: &Type) -> Option<u32> {
    let Type::Enum(id) = ty else { return None };
    let definition = program.types.get(id.0 as usize)?;
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return None;
    };
    let [some, none] = variants.as_slice() else {
        return None;
    };
    if some.name != "Some" || none.name != "None" || !none.payload.is_empty() {
        return None;
    }
    match some.payload.as_slice() {
        [Type::Reference {
            access: Access::Borrow,
            inner,
        }] if **inner == Type::String => Some(1),
        [nested] => borrowed_string_option_depth(program, nested).map(|depth| depth + 1),
        _ => None,
    }
}

fn field_has_list(field: &Field) -> bool {
    field_list_type(field).is_some()
        || enum_record_fields(field)
            .iter()
            .any(|nested| matches!(nested.ty, Type::List(_)))
}

fn field_list_types(field: &Field) -> Vec<Type> {
    let mut types = field_list_type(field)
        .cloned()
        .into_iter()
        .collect::<Vec<_>>();
    types.extend(
        enum_record_fields(field)
            .into_iter()
            .filter(|nested| matches!(nested.ty, Type::List(_)))
            .map(|nested| nested.ty),
    );
    types
}

pub(super) fn is_public(ty: &Type, program: &Program, resolution: &Resolution) -> bool {
    let Type::Struct(id) = ty else {
        return false;
    };
    let Some(definition) = program.types.get(id.0 as usize) else {
        return false;
    };
    if definition
        .path
        .module
        .first()
        .is_some_and(|part| part.starts_with('\0'))
    {
        return false;
    }
    let module = definition.path.module.join("::");
    resolution.modules.get(&module).is_some_and(|source| {
        source.syntax.items.iter().any(|item| {
            matches!(&item.kind,
                memobits_syntax::ItemKind::Type {
                    public: true,
                    name,
                    generic_parameters,
                    definition: memobits_syntax::TypeDefinition::Struct(fields),
                    ..
                } if name == &definition.path.name
                    && generic_parameters.is_empty()
                    && fields.iter().all(|field| field.public)
            )
        })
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
        return Err("Component record parameters must be owned".into());
    }
    let parameters = function
        .signature
        .parameters
        .iter()
        .map(|parameter| match parameter.ty {
            Type::Array { .. } => {
                record_with_resolution(&parameter.ty, program, resolution).map(Some)
            }
            Type::Struct(_) if is_public(&parameter.ty, program, resolution) => {
                record(&parameter.ty, program).map(Some)
            }
            Type::Struct(_) => Err(
                "Component record types and all their fields must be public, non-generic structs"
                    .into(),
            ),
            Type::Primitive(primitive) if primitive == Primitive::Unit => {
                Err("Component parameters cannot use Unit".into())
            }
            Type::String => Ok(None),
            Type::Primitive(_) => Ok(None),
            _ => {
                Err("Component record adapters support primitive and record signatures only".into())
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result_record =
        match function.signature.result.as_ref() {
            Type::Array { .. } => Some(record_with_resolution(
                &function.signature.result,
                program,
                resolution,
            )?),
            Type::Struct(_) if is_public(&function.signature.result, program, resolution) => {
                Some(record(&function.signature.result, program)?)
            }
            Type::Struct(_) => return Err(
                "Component record types and all their fields must be public, non-generic structs"
                    .into(),
            ),
            Type::Primitive(_) => None,
            _ => {
                return Err(
                    "Component record adapters support primitive and record results only".into(),
                );
            }
        };
    let indirect_result = result_record
        .as_ref()
        .is_some_and(|record| record.flat_count > 1);
    let parameter_fields = parameters
        .iter()
        .map(|record| record.as_ref().map(flattened_fields).unwrap_or_default())
        .collect::<Vec<_>>();
    let result_fields = result_record
        .as_ref()
        .map(flattened_fields)
        .unwrap_or_default();
    let borrowed_option_count = result_fields
        .iter()
        .filter(|field| field_has_borrowed_option(field))
        .count();
    if borrowed_option_count > 0 && borrowed_result_source.is_none() {
        return Err("a borrowed String result in a Component aggregate requires an explicit source parameter".into());
    }
    if borrowed_result_source.is_some() && borrowed_option_count == 0 {
        return Err(
            "a borrowed String Component result must be nested in a supported aggregate field"
                .into(),
        );
    }
    let result_has_strings = result_fields
        .iter()
        .any(|field| field_has_string(field) || field_has_borrowed_option(field));
    let result_has_lists = result_fields.iter().any(field_has_list);
    let has_owned_parameters = parameter_fields
        .iter()
        .flatten()
        .any(|field| field_has_string(field) || field_has_list(field));
    let has_realloc = has_owned_parameters || result_has_lists || borrowed_option_count != 0;
    let all_fields = parameter_fields
        .iter()
        .flatten()
        .chain(result_fields.iter())
        .collect::<Vec<_>>();
    let has_string_list_fields = all_fields
        .iter()
        .flat_map(|field| field_list_types(field))
        .any(|ty| is_string_list(&ty));
    let has_recursive_list_fields = all_fields
        .iter()
        .flat_map(|field| field_list_types(field))
        .any(|ty| is_recursive_list(&ty));

    let mut core_parameters = function
        .signature
        .parameters
        .iter()
        .map(|parameter| match parameter.ty {
            Type::Struct(_) | Type::Array { .. } | Type::String => Ok(ValType::I32),
            Type::Primitive(primitive) => Ok(core_type(primitive)),
            _ => Err("unsupported Component record parameter".into()),
        })
        .collect::<Result<Vec<_>, String>>()?;
    if result_record.is_some() {
        core_parameters.push(ValType::I32);
    }
    if borrowed_result_source.is_some() {
        core_parameters.push(ValType::I32);
    }
    let core_results = match function.signature.result.as_ref() {
        Type::Struct(_) | Type::Array { .. } | Type::Primitive(Primitive::Unit) => Vec::new(),
        Type::Primitive(primitive) => vec![core_type(*primitive)],
        _ => return Err("unsupported Component record result".into()),
    };

    let mut flat_parameters = Vec::new();
    let mut flat_starts = Vec::with_capacity(parameters.len());
    for (index, parameter) in function.signature.parameters.iter().enumerate() {
        flat_starts.push(flat_parameters.len() as u32);
        if parameters[index].is_some() {
            for field in &parameter_fields[index] {
                if field.ty == Type::String || matches!(field.ty, Type::List(_)) {
                    flat_parameters.extend([ValType::I32, ValType::I32]);
                } else if let Type::Primitive(primitive) = field.ty {
                    flat_parameters.push(core_type(primitive));
                } else if field.enum_layout.is_some() {
                    flat_parameters.extend(super::variant_adapter::flat_types(
                        field.enum_layout.as_ref().unwrap(),
                    ));
                }
            }
        } else if parameter.ty == Type::String {
            flat_parameters.extend([ValType::I32; 2]);
        } else if let Type::Primitive(primitive) = parameter.ty {
            flat_parameters.push(core_type(primitive));
        }
    }
    let flat_results = if result_record.is_some() {
        if indirect_result {
            vec![ValType::I32]
        } else {
            vec![core_type_type(&result_fields[0].ty)?]
        }
    } else {
        match function.signature.result.as_ref() {
            Type::Primitive(Primitive::Unit) => Vec::new(),
            Type::Primitive(primitive) => vec![core_type(*primitive)],
            _ => unreachable!(),
        }
    };
    let mut types = TypeSection::new();
    types.ty().function(core_parameters, core_results);
    types.ty().function([ValType::I32], []); // release
    types.ty().function([ValType::I32], [ValType::I32]); // reserve
    types.ty().function(flat_parameters.clone(), flat_results);
    if has_realloc {
        types.ty().function([ValType::I32; 4], [ValType::I32]); // cabi_realloc
    }
    if indirect_result {
        types.ty().function([ValType::I32], []); // post-return
    }
    if has_string_list_fields {
        types.ty().function([ValType::I32; 3], []); // copy canonical List<String> input
        types.ty().function([ValType::I32; 2], []); // release canonical List<String> input
        types.ty().function([ValType::I32; 2], []); // normalize List<String> result
        types.ty().function([ValType::I32; 2], []); // clean List<String> result
    }
    if has_recursive_list_fields {
        types.ty().function([ValType::I32; 6], []); // recursive guest List copy
        types.ty().function([ValType::I32; 5], []); // recursive canonical input release
        types.ty().function([ValType::I32; 4], []); // recursive result normalization
        types.ty().function([ValType::I32; 5], []); // recursive canonical result cleanup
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
    if has_realloc {
        functions.function(4);
    }
    if indirect_result {
        functions.function(4 + u32::from(has_realloc));
    }
    let string_list_helpers = has_string_list_fields.then(|| {
        let base = ADAPTER + 1 + u32::from(has_realloc) + u32::from(indirect_result);
        StringListHelpers {
            copy: base,
            release_input: base + 1,
            normalize_result: base + 2,
            cleanup_result: base + 3,
        }
    });
    if let Some(helpers) = string_list_helpers {
        for index in 0..4 {
            functions.function(4 + u32::from(has_realloc) + u32::from(indirect_result) + index);
        }
        debug_assert_eq!(
            helpers.copy,
            ADAPTER + 1 + u32::from(has_realloc) + u32::from(indirect_result)
        );
    }
    let recursive_list_helpers = has_recursive_list_fields.then(|| {
        let base = ADAPTER
            + 1
            + u32::from(has_realloc)
            + u32::from(indirect_result)
            + 4 * u32::from(has_string_list_fields);
        RecursiveListHelpers {
            copy: base,
            release_input: base + 1,
            normalize_result: base + 2,
            cleanup_result: base + 3,
        }
    });
    if let Some(helpers) = recursive_list_helpers {
        let start = 4
            + u32::from(has_realloc)
            + u32::from(indirect_result)
            + 4 * u32::from(has_string_list_fields);
        for index in 0..4 {
            functions.function(start + index);
        }
        debug_assert_eq!(helpers.copy, ADAPTER + start - 3);
    }
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export("memory", ExportKind::Memory, 0);
    exports.export("main", ExportKind::Func, ADAPTER);
    if has_realloc {
        exports.export("cabi_realloc", ExportKind::Func, ADAPTER + 1);
    }
    if indirect_result {
        exports.export(
            "post-return",
            ExportKind::Func,
            ADAPTER + 1 + u32::from(has_realloc),
        );
    }
    module.section(&exports);
    let mut code = CodeSection::new();
    code.function(&body(
        function,
        program,
        &parameters,
        result_record.as_ref(),
        &flat_starts,
        string_list_helpers,
        recursive_list_helpers,
    )?);
    if has_realloc {
        code.function(&realloc_body());
    }
    if indirect_result {
        let mut post = WasmFunction::new([]);
        if result_has_strings || result_has_lists {
            for field in result_fields.iter().filter(|field| {
                field.ty == Type::String
                    || matches!(field.ty, Type::List(_))
                    || field_has_borrowed_option(field)
            }) {
                if let Some(depth) = field.borrowed_option_depth {
                    for level in 0..depth {
                        post.instructions()
                            .local_get(0)
                            .i32_load8_u(memarg(field.canonical_offset + level * 4))
                            .if_(BlockType::Empty);
                    }
                    post.instructions()
                        .local_get(0)
                        .i32_load(memarg(field.canonical_offset + depth * 4))
                        .if_(BlockType::Empty)
                        .local_get(0)
                        .i32_load(memarg(field.canonical_offset + depth * 4))
                        .i32_const(4)
                        .i32_sub()
                        .i32_load(memarg(0))
                        .call(RELEASE)
                        .end();
                    for _ in 0..depth {
                        post.instruction(&I::End);
                    }
                    continue;
                }
                if is_string_list(&field.ty) {
                    let helpers = string_list_helpers.expect("List<String> result helpers");
                    post.instructions()
                        .local_get(0)
                        .i32_load(memarg(field.canonical_offset))
                        .local_get(0)
                        .i32_load(memarg(field.canonical_offset + 4))
                        .call(helpers.cleanup_result);
                    continue;
                }
                if is_recursive_list(&field.ty) {
                    let helpers = recursive_list_helpers.expect("recursive List result helpers");
                    post.instructions()
                        .local_get(0)
                        .i32_load(memarg(field.canonical_offset))
                        .local_get(0)
                        .i32_load(memarg(field.canonical_offset + 4))
                        .i32_const(list_depth(&field.ty) as i32)
                        .i32_const(i32::from(list_leaf(&field.ty) == &Type::String))
                        .i32_const(1)
                        .call(helpers.cleanup_result);
                    continue;
                }
                post.instructions()
                    .local_get(0)
                    .i32_load(memarg(field.canonical_offset))
                    .if_(BlockType::Empty)
                    .local_get(0)
                    .i32_load(memarg(field.canonical_offset));
                if matches!(field.ty, Type::List(_)) {
                    post.instructions()
                        .i32_const(4)
                        .i32_sub()
                        .i32_load(memarg(0));
                } else {
                    post.instructions().i32_const(HEADER).i32_sub();
                }
                post.instructions().call(RELEASE).end();
            }
        }
        for field in result_fields.iter().filter(|field| {
            field
                .enum_layout
                .as_ref()
                .is_some_and(|enumeration| enumeration.string_payload || enumeration.list_payload)
        }) {
            let enumeration = field.enum_layout.as_deref().unwrap();
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                let Some(list_ty) = case.list_type.as_ref() else {
                    if !case.string_payload {
                        continue;
                    }
                    let payload_offset =
                        field.canonical_offset + enumeration.canonical_payload_offset;
                    post.instructions()
                        .local_get(0)
                        .i32_load(memarg(field.canonical_offset))
                        .i32_const(case_index as i32)
                        .i32_eq()
                        .if_(BlockType::Empty)
                        .local_get(0)
                        .i32_load(memarg(payload_offset))
                        .if_(BlockType::Empty)
                        .local_get(0)
                        .i32_load(memarg(payload_offset))
                        .i32_const(HEADER)
                        .i32_sub()
                        .call(RELEASE)
                        .end()
                        .end();
                    continue;
                };
                let payload_offset = field.canonical_offset + enumeration.canonical_payload_offset;
                post.instructions()
                    .local_get(0)
                    .i32_load(memarg(field.canonical_offset))
                    .i32_const(case_index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty);
                if is_recursive_list(list_ty) {
                    let helpers =
                        recursive_list_helpers.expect("recursive enum List cleanup helper");
                    let (depth, _width, strings) = list_shape(list_ty);
                    post.instructions()
                        .local_get(0)
                        .i32_load(memarg(payload_offset))
                        .local_get(0)
                        .i32_load(memarg(payload_offset + 4))
                        .i32_const(depth)
                        .i32_const(strings)
                        .i32_const(1)
                        .call(helpers.cleanup_result);
                } else if is_string_list(list_ty) {
                    let helpers = string_list_helpers.expect("List<String> enum cleanup helper");
                    post.instructions()
                        .local_get(0)
                        .i32_load(memarg(payload_offset))
                        .local_get(0)
                        .i32_load(memarg(payload_offset + 4))
                        .call(helpers.cleanup_result);
                } else {
                    post.instructions()
                        .local_get(0)
                        .i32_load(memarg(payload_offset))
                        .if_(BlockType::Empty)
                        .local_get(0)
                        .i32_load(memarg(payload_offset))
                        .i32_const(4)
                        .i32_sub()
                        .i32_load(memarg(0))
                        .call(RELEASE)
                        .end();
                }
                post.instruction(&I::End);
            }
        }
        for field in result_fields.iter().filter(|field| {
            field
                .enum_layout
                .as_ref()
                .is_some_and(|enumeration| enumeration.record_payload)
        }) {
            let enumeration = field.enum_layout.as_deref().unwrap();
            let payload_fields = enum_record_fields(field);
            let canonical_payload = field.canonical_offset + enumeration.canonical_payload_offset;
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                if case.record_type.is_none() {
                    continue;
                }
                post.instructions()
                    .local_get(0)
                    .i32_load(memarg(field.canonical_offset))
                    .i32_const(case_index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty);
                for payload_field in &payload_fields {
                    let canonical_offset = canonical_payload + payload_field.canonical_offset;
                    match &payload_field.ty {
                        Type::String => {
                            post.instructions()
                                .local_get(0)
                                .i32_load(memarg(canonical_offset))
                                .if_(BlockType::Empty)
                                .local_get(0)
                                .i32_load(memarg(canonical_offset))
                                .i32_const(HEADER)
                                .i32_sub()
                                .call(RELEASE)
                                .end();
                        }
                        Type::List(_) => {
                            let list_ty = &payload_field.ty;
                            if is_recursive_list(list_ty) {
                                let helpers = recursive_list_helpers
                                    .expect("recursive enum record List cleanup helper");
                                let (depth, _width, strings) = list_shape(list_ty);
                                post.instructions()
                                    .local_get(0)
                                    .i32_load(memarg(canonical_offset))
                                    .local_get(0)
                                    .i32_load(memarg(canonical_offset + 4))
                                    .i32_const(depth)
                                    .i32_const(strings)
                                    .i32_const(1)
                                    .call(helpers.cleanup_result);
                            } else if is_string_list(list_ty) {
                                let helpers = string_list_helpers
                                    .expect("List<String> enum record cleanup helper");
                                post.instructions()
                                    .local_get(0)
                                    .i32_load(memarg(canonical_offset))
                                    .local_get(0)
                                    .i32_load(memarg(canonical_offset + 4))
                                    .call(helpers.cleanup_result);
                            } else {
                                post.instructions()
                                    .local_get(0)
                                    .i32_load(memarg(canonical_offset))
                                    .if_(BlockType::Empty)
                                    .local_get(0)
                                    .i32_load(memarg(canonical_offset))
                                    .i32_const(4)
                                    .i32_sub()
                                    .i32_load(memarg(0))
                                    .call(RELEASE)
                                    .end();
                            }
                        }
                        _ => {}
                    }
                }
                post.instruction(&I::End);
            }
        }
        post.instructions()
            .local_get(0)
            .i32_const(
                result_record
                    .as_ref()
                    .expect("indirect record result")
                    .canonical_size as i32,
            )
            .i32_add()
            .i32_load(memarg(0))
            .call(RELEASE)
            .end();
        code.function(&post);
    }
    if let Some(helpers) = string_list_helpers {
        code.function(&copy_string_list_body());
        code.function(&release_string_list_input_body());
        code.function(&normalize_string_list_result_body());
        code.function(&cleanup_string_list_result_body());
        let _ = helpers;
    }
    if let Some(helpers) = recursive_list_helpers {
        code.function(&super::list_adapter::recursive_copy_list_body(helpers.copy));
        code.function(&super::list_adapter::recursive_release_input_record_body(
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
        .map_err(|error| format!("invalid record adapter core module: {error}"))?;
    Ok(Adapter {
        bytes,
        post_return: indirect_result,
        realloc: has_realloc,
    })
}

fn copy_string_list_body() -> WasmFunction {
    const SOURCE: u32 = 0;
    const LENGTH: u32 = 1;
    const DESCRIPTOR: u32 = 2;
    const BLOCK: u32 = 3;
    const INDEX: u32 = 4;
    const STRING_POINTER: u32 = 5;
    const STRING_LENGTH: u32 = 6;
    const STRING_BLOCK: u32 = 7;
    const WIDE: u32 = 8;
    const BYTES: i64 = 0x7fff_fff7;
    let mut body = WasmFunction::new([(5, ValType::I32), (1, ValType::I64)]);
    body.instructions()
        .local_get(LENGTH)
        .i64_extend_i32_u()
        .i64_const(12)
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(BYTES)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(WIDE)
        .i64_eqz()
        .if_(BlockType::Result(ValType::I32))
        .i32_const(0)
        .else_()
        .local_get(WIDE)
        .i32_wrap_i64()
        .call(RESERVE)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .end()
        .local_set(BLOCK)
        .local_get(DESCRIPTOR)
        .local_get(BLOCK)
        .if_(BlockType::Result(ValType::I32))
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(DESCRIPTOR)
        .i32_const(4)
        .i32_add()
        .local_get(LENGTH)
        .i32_store(memarg(0))
        .local_get(DESCRIPTOR)
        .i32_const(8)
        .i32_add()
        .local_get(BLOCK)
        .i32_store(memarg(0))
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(STRING_POINTER)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(STRING_LENGTH)
        .local_get(STRING_LENGTH)
        .call(RESERVE)
        .local_tee(STRING_BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(STRING_LENGTH)
        .if_(BlockType::Empty)
        .local_get(STRING_BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .local_get(STRING_POINTER)
        .local_get(STRING_LENGTH)
        .memory_copy(0, 0)
        .end()
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .local_get(INDEX)
        .i32_const(12)
        .i32_mul()
        .i32_add()
        .local_get(STRING_BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .i32_store(memarg(0))
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .local_get(INDEX)
        .i32_const(12)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(STRING_LENGTH)
        .i32_store(memarg(0))
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .local_get(INDEX)
        .i32_const(12)
        .i32_mul()
        .i32_add()
        .i32_const(8)
        .i32_add()
        .local_get(STRING_BLOCK)
        .i32_store(memarg(0))
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .end();
    body
}

fn release_string_list_input_body() -> WasmFunction {
    const SOURCE: u32 = 0;
    const LENGTH: u32 = 1;
    const INDEX: u32 = 2;
    const STRING_POINTER: u32 = 3;
    let mut body = WasmFunction::new([(2, ValType::I32)]);
    body.instructions()
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(SOURCE)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(STRING_POINTER)
        .if_(BlockType::Empty)
        .local_get(STRING_POINTER)
        .i32_const(4)
        .i32_sub()
        .i32_load(memarg(0))
        .call(RELEASE)
        .end()
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .local_get(SOURCE)
        .if_(BlockType::Empty)
        .local_get(SOURCE)
        .i32_const(4)
        .i32_sub()
        .i32_load(memarg(0))
        .call(RELEASE)
        .end()
        .end();
    body
}

fn normalize_string_list_result_body() -> WasmFunction {
    const DESCRIPTOR: u32 = 0;
    const OUTPUT: u32 = 1;
    const DATA: u32 = 2;
    const LENGTH: u32 = 3;
    const BLOCK: u32 = 4;
    const INDEX: u32 = 5;
    const WIDE: u32 = 9;
    const STRING_POINTER: u32 = 7;
    const STRING_LENGTH: u32 = 8;
    let mut body = WasmFunction::new([(7, ValType::I32), (1, ValType::I64)]);
    body.instructions()
        .local_get(DESCRIPTOR)
        .i32_load(memarg(0))
        .local_set(DATA)
        .local_get(DESCRIPTOR)
        .i32_load(memarg(4))
        .local_set(LENGTH)
        .local_get(LENGTH)
        .i64_extend_i32_u()
        .i64_const(8)
        .i64_mul()
        .local_tee(WIDE)
        .i64_const(0x7fff_fff7)
        .i64_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(WIDE)
        .i64_eqz()
        .if_(BlockType::Result(ValType::I32))
        .i32_const(0)
        .else_()
        .local_get(WIDE)
        .i32_wrap_i64()
        .call(RESERVE)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .end()
        .local_set(BLOCK)
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(12)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_set(STRING_POINTER)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(12)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(4))
        .local_set(STRING_LENGTH)
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .local_get(STRING_POINTER)
        .i32_store(memarg(0))
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_const(4)
        .i32_add()
        .local_get(STRING_LENGTH)
        .i32_store(memarg(0))
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .local_get(DESCRIPTOR)
        .i32_load(memarg(8))
        .if_(BlockType::Empty)
        .local_get(DESCRIPTOR)
        .i32_load(memarg(8))
        .call(RELEASE)
        .end()
        .local_get(OUTPUT)
        .local_get(BLOCK)
        .if_(BlockType::Result(ValType::I32))
        .local_get(BLOCK)
        .i32_const(HEADER)
        .i32_add()
        .else_()
        .i32_const(0)
        .end()
        .i32_store(memarg(0))
        .local_get(OUTPUT)
        .i32_const(4)
        .i32_add()
        .local_get(LENGTH)
        .i32_store(memarg(0))
        .end();
    body
}

fn cleanup_string_list_result_body() -> WasmFunction {
    const DATA: u32 = 0;
    const LENGTH: u32 = 1;
    const INDEX: u32 = 2;
    const STRING_POINTER: u32 = 3;
    let mut body = WasmFunction::new([(2, ValType::I32)]);
    body.instructions()
        .i32_const(0)
        .local_set(INDEX)
        .block(BlockType::Empty)
        .loop_(BlockType::Empty)
        .local_get(INDEX)
        .local_get(LENGTH)
        .i32_ge_u()
        .br_if(1)
        .local_get(DATA)
        .local_get(INDEX)
        .i32_const(8)
        .i32_mul()
        .i32_add()
        .i32_load(memarg(0))
        .local_tee(STRING_POINTER)
        .if_(BlockType::Empty)
        .local_get(STRING_POINTER)
        .i32_const(HEADER)
        .i32_sub()
        .call(RELEASE)
        .end()
        .local_get(INDEX)
        .i32_const(1)
        .i32_add()
        .local_set(INDEX)
        .br(0)
        .end()
        .end()
        .local_get(DATA)
        .if_(BlockType::Empty)
        .local_get(DATA)
        .i32_const(HEADER)
        .i32_sub()
        .call(RELEASE)
        .end()
        .end();
    body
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
        .local_get(ALIGN)
        .local_get(ALIGN)
        .i32_const(1)
        .i32_sub()
        .i32_and()
        .i32_eqz()
        .i32_eqz()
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
        .i32_const(4)
        .i32_sub()
        .i32_load(memarg(0))
        .call(RELEASE)
        .end()
        .i32_const(0)
        .else_()
        .local_get(NEW_SIZE)
        .i32_const(2_147_483_627)
        .i32_gt_u()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(NEW_SIZE)
        .i32_const(20)
        .i32_add()
        .call(RESERVE)
        .local_tee(BLOCK)
        .i32_eqz()
        .if_(BlockType::Empty)
        .unreachable()
        .end()
        .local_get(BLOCK)
        .i32_const(12)
        .i32_add()
        .local_get(ALIGN)
        .i32_const(1)
        .i32_sub()
        .i32_add()
        .local_get(ALIGN)
        .i32_const(1)
        .i32_sub()
        .i32_const(-1)
        .i32_xor()
        .i32_and()
        .local_set(NEW_PTR)
        .local_get(NEW_PTR)
        .i32_const(4)
        .i32_sub()
        .local_get(BLOCK)
        .i32_store(memarg(0))
        // `memory.grow` may invalidate source addresses only by moving the backing
        // store, while Wasm addresses remain stable; copy before releasing old.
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
        .i32_const(4)
        .i32_sub()
        .i32_load(memarg(0))
        .call(RELEASE)
        .end()
        .local_get(NEW_PTR)
        .end()
        .end();
    body
}

fn body(
    function: &Function,
    program: &Program,
    parameters: &[Option<Record>],
    result_record: Option<&Record>,
    flat_starts: &[u32],
    string_list_helpers: Option<StringListHelpers>,
    recursive_list_helpers: Option<RecursiveListHelpers>,
) -> Result<WasmFunction, String> {
    let parameter_fields = parameters
        .iter()
        .map(|record| record.as_ref().map(flattened_fields).unwrap_or_default())
        .collect::<Vec<_>>();
    let result_fields = result_record.map(flattened_fields).unwrap_or_default();
    let borrowed_option_count = result_fields
        .iter()
        .filter(|field| field_has_borrowed_option(field))
        .count() as u32;
    let flat_count = function
        .signature
        .parameters
        .iter()
        .enumerate()
        .map(|(index, _)| {
            parameters[index].as_ref().map_or_else(
                || {
                    if function.signature.parameters[index].ty == Type::String {
                        2
                    } else {
                        1
                    }
                },
                |record| record.flat_count,
            )
        })
        .sum::<u32>();
    let parameter_blocks = parameters.iter().filter(|record| record.is_some()).count() as u32;
    let indirect_result = result_record.is_some_and(|record| record.flat_count > 1);
    let borrowed_result_source = function.signature.borrowed_result_source;
    let has_source_string = borrowed_result_source.is_some();
    let has_string_parameters =
        parameter_fields.iter().flatten().any(field_has_string) || has_source_string;
    let has_list_parameters = parameter_fields.iter().flatten().any(field_has_list);
    let has_list_results = result_fields.iter().any(field_has_list);
    let has_enum_payloads = parameter_fields
        .iter()
        .flatten()
        .chain(result_fields.iter())
        .any(|field| {
            field
                .enum_layout
                .as_ref()
                .is_some_and(|layout| layout.has_payload)
        });
    let mut next_local = flat_count;
    let parameter_block_base = next_local;
    next_local += parameter_blocks;
    let source_descriptor_local = next_local;
    if has_source_string {
        next_local += 1;
    }
    let view_descriptor_local = next_local;
    if has_source_string {
        next_local += 1;
    }
    let result_block_local = next_local;
    if result_record.is_some() {
        next_local += 1;
    }
    let output_block_local = next_local;
    if indirect_result {
        next_local += 1;
    }
    let output_data_local = next_local;
    if indirect_result {
        next_local += 1;
    }
    let result_local = next_local;
    let scalar_result = !indirect_result
        && !matches!(
            function.signature.result.as_ref(),
            Type::Primitive(Primitive::Unit)
        );
    if scalar_result {
        next_local += 1;
    }
    let owned_block_local = next_local;
    if has_string_parameters || has_list_parameters || has_list_results {
        next_local += 1;
    }
    let list_bytes_local = next_local;
    if has_list_parameters || has_list_results {
        next_local += 1;
    }
    let enum_tag_local = next_local;
    if has_enum_payloads {
        next_local += 1;
    }
    let borrowed_source_pointer_local = next_local;
    if has_source_string {
        next_local += 1;
    }
    let borrowed_source_length_local = next_local;
    if has_source_string {
        next_local += 1;
    }
    let borrowed_tag_local = next_local;
    if has_source_string {
        next_local += 1;
    }
    let borrowed_string_pointer_local = next_local;
    if has_source_string {
        next_local += 1;
    }
    let _local_count = next_local;
    let mut locals = Vec::new();
    if parameter_blocks > 0 {
        locals.push((parameter_blocks, ValType::I32));
    }
    if has_source_string {
        locals.push((2, ValType::I32));
    }
    if result_record.is_some() {
        locals.push((1, ValType::I32));
    }
    if indirect_result {
        locals.push((2, ValType::I32));
    }
    if scalar_result {
        let ty = if result_record.is_some() {
            core_type_type(&result_fields[0].ty)?
        } else {
            match function.signature.result.as_ref() {
                Type::Primitive(primitive) => core_type(*primitive),
                _ => unreachable!(),
            }
        };
        locals.push((1, ty));
    }
    if has_string_parameters || has_list_parameters || has_list_results {
        locals.push((1, ValType::I32));
    }
    if has_list_parameters || has_list_results {
        locals.push((1, ValType::I64));
    }
    if has_enum_payloads {
        locals.push((1, ValType::I32));
    }
    if has_source_string {
        locals.push((4, ValType::I32));
    }
    let mut output = WasmFunction::new(locals);
    if let Some(source_index) = borrowed_result_source {
        let view_descriptor_bytes = borrowed_option_count
            .checked_mul(12)
            .and_then(|bytes| i32::try_from(bytes).ok())
            .ok_or("borrowed view descriptor storage exceeds the canonical ABI limit")?;
        reserve(&mut output, source_descriptor_local, 12);
        let source_pointer = flat_starts[source_index];
        output
            .instructions()
            .local_get(source_pointer)
            .local_set(borrowed_source_pointer_local)
            .local_get(source_pointer + 1)
            .local_set(borrowed_source_length_local)
            .local_get(borrowed_source_length_local)
            .if_(BlockType::Result(ValType::I32))
            .local_get(borrowed_source_length_local)
            .call(RESERVE)
            .else_()
            .i32_const(0)
            .end()
            .local_set(owned_block_local)
            .local_get(borrowed_source_length_local)
            .i32_eqz()
            .i32_eqz()
            .local_get(owned_block_local)
            .i32_eqz()
            .i32_and()
            .if_(BlockType::Empty)
            .unreachable()
            .end()
            .local_get(borrowed_source_length_local)
            .if_(BlockType::Empty)
            .local_get(owned_block_local)
            .i32_const(HEADER)
            .i32_add()
            .local_get(borrowed_source_pointer_local)
            .local_get(borrowed_source_length_local)
            .memory_copy(0, 0)
            .end();
        output
            .instructions()
            .local_get(source_descriptor_local)
            .i32_const(HEADER)
            .i32_add()
            .local_get(owned_block_local)
            .if_(BlockType::Result(ValType::I32))
            .local_get(owned_block_local)
            .i32_const(HEADER)
            .i32_add()
            .else_()
            .i32_const(0)
            .end()
            .i32_store(memarg(0))
            .local_get(source_descriptor_local)
            .i32_const(HEADER + 4)
            .i32_add()
            .local_get(borrowed_source_length_local)
            .i32_store(memarg(0))
            .local_get(source_descriptor_local)
            .i32_const(HEADER + 8)
            .i32_add()
            .local_get(owned_block_local)
            .i32_store(memarg(0));
        reserve(&mut output, view_descriptor_local, view_descriptor_bytes);
        for ordinal in 0..borrowed_option_count {
            for offset in [0, 4, 8] {
                output
                    .instructions()
                    .local_get(view_descriptor_local)
                    .i32_const(HEADER + (ordinal * 12) as i32 + offset)
                    .i32_add()
                    .i32_const(0)
                    .i32_store(memarg(0));
            }
        }
    }
    let mut ordinal = 0u32;
    for (index, record) in parameters.iter().enumerate() {
        let Some(record) = record else { continue };
        let local = parameter_block_base + ordinal;
        ordinal += 1;
        reserve(&mut output, local, record.size as i32);
        for field in &parameter_fields[index] {
            if let Type::Primitive(primitive) = field.ty {
                output
                    .instructions()
                    .local_get(local)
                    .i32_const(HEADER)
                    .i32_add()
                    .local_get(flat_starts[index] + field.flat_offset);
                store(&mut output, primitive, field.guest_offset);
            } else if let Some(enumeration) = field.enum_layout.as_deref() {
                let tag = flat_starts[index] + field.flat_offset;
                if enumeration.has_payload {
                    output
                        .instructions()
                        .local_get(tag)
                        .local_set(enum_tag_local)
                        .local_get(local)
                        .i32_const(HEADER)
                        .i32_add()
                        .local_get(enum_tag_local);
                } else {
                    output
                        .instructions()
                        .local_get(local)
                        .i32_const(HEADER)
                        .i32_add()
                        .local_get(tag);
                }
                store_enum_tag(&mut output, field.guest_offset, enumeration.tag_bytes);
                for (variant_index, case) in enumeration.variants.iter().enumerate() {
                    if let Some(primitive) = case.payload {
                        output
                            .instructions()
                            .local_get(enum_tag_local)
                            .i32_const(variant_index as i32)
                            .i32_eq()
                            .if_(BlockType::Empty)
                            .local_get(local)
                            .i32_const(HEADER)
                            .i32_add()
                            .local_get(tag + 1);
                        store(&mut output, primitive, field.guest_offset + case.offset);
                        output.instruction(&I::End);
                    }
                }
                for (variant_index, case) in enumeration.variants.iter().enumerate() {
                    if !case.string_payload {
                        continue;
                    }
                    let pointer = tag + 1;
                    let length = tag + 2;
                    let payload = field.guest_offset + case.offset;
                    output
                        .instructions()
                        .local_get(enum_tag_local)
                        .i32_const(variant_index as i32)
                        .i32_eq()
                        .if_(BlockType::Empty)
                        .local_get(length)
                        .call(RESERVE)
                        .local_set(owned_block_local)
                        .local_get(length)
                        .i32_eqz()
                        .i32_eqz()
                        .local_get(owned_block_local)
                        .i32_eqz()
                        .i32_and()
                        .if_(BlockType::Empty)
                        .unreachable()
                        .end()
                        .local_get(length)
                        .if_(BlockType::Empty)
                        .local_get(owned_block_local)
                        .i32_const(HEADER)
                        .i32_add()
                        .local_get(pointer)
                        .local_get(length)
                        .memory_copy(0, 0)
                        .end()
                        .local_get(local)
                        .i32_const(HEADER + payload as i32)
                        .i32_add()
                        .local_get(owned_block_local)
                        .if_(BlockType::Result(ValType::I32))
                        .local_get(owned_block_local)
                        .i32_const(HEADER)
                        .i32_add()
                        .else_()
                        .i32_const(0)
                        .end()
                        .i32_store(memarg(0))
                        .local_get(local)
                        .i32_const(HEADER + payload as i32 + 4)
                        .i32_add()
                        .local_get(length)
                        .i32_store(memarg(0))
                        .local_get(local)
                        .i32_const(HEADER + payload as i32 + 8)
                        .i32_add()
                        .local_get(owned_block_local)
                        .i32_store(memarg(0))
                        .end();
                }
                for (variant_index, case) in enumeration.variants.iter().enumerate() {
                    let Some(list_ty) = case.list_type.as_ref() else {
                        continue;
                    };
                    let destination = field.guest_offset + case.offset;
                    output
                        .instructions()
                        .local_get(enum_tag_local)
                        .i32_const(variant_index as i32)
                        .i32_eq()
                        .if_(BlockType::Empty);
                    if is_recursive_list(list_ty) {
                        let helpers =
                            recursive_list_helpers.expect("recursive enum List input helpers");
                        let (depth, width, strings) = list_shape(list_ty);
                        output
                            .instructions()
                            .local_get(tag + 1)
                            .local_get(tag + 2)
                            .i32_const(depth)
                            .i32_const(width)
                            .i32_const(strings)
                            .local_get(local)
                            .i32_const(HEADER + destination as i32)
                            .i32_add()
                            .call(helpers.copy);
                    } else if is_string_list(list_ty) {
                        let helpers = string_list_helpers.expect("List<String> enum input helpers");
                        output
                            .instructions()
                            .local_get(tag + 1)
                            .local_get(tag + 2)
                            .local_get(local)
                            .i32_const(HEADER + destination as i32)
                            .i32_add()
                            .call(helpers.copy);
                    } else {
                        let Type::List(element) = list_ty else {
                            unreachable!("enum list payload is a List")
                        };
                        let Type::Primitive(primitive) = element.as_ref() else {
                            unreachable!("non-recursive enum Lists contain primitive elements")
                        };
                        let (width, _) = layout(*primitive);
                        output
                            .instructions()
                            .local_get(tag + 2)
                            .i64_extend_i32_u()
                            .i64_const(i64::from(width))
                            .i64_mul()
                            .local_tee(list_bytes_local)
                            .i64_const(0x7fff_fff7)
                            .i64_gt_u()
                            .if_(BlockType::Empty)
                            .unreachable()
                            .end()
                            .local_get(list_bytes_local)
                            .i64_eqz()
                            .if_(BlockType::Result(ValType::I32))
                            .i32_const(0)
                            .else_()
                            .local_get(list_bytes_local)
                            .i32_wrap_i64()
                            .call(RESERVE)
                            .end()
                            .local_set(owned_block_local)
                            .local_get(list_bytes_local)
                            .i64_eqz()
                            .i32_eqz()
                            .local_get(owned_block_local)
                            .i32_eqz()
                            .i32_and()
                            .if_(BlockType::Empty)
                            .unreachable()
                            .end()
                            .local_get(list_bytes_local)
                            .i64_eqz()
                            .if_(BlockType::Empty)
                            .else_()
                            .local_get(owned_block_local)
                            .i32_const(HEADER)
                            .i32_add()
                            .local_get(tag + 1)
                            .local_get(list_bytes_local)
                            .i32_wrap_i64()
                            .memory_copy(0, 0)
                            .end()
                            .local_get(local)
                            .i32_const(HEADER + destination as i32)
                            .i32_add()
                            .local_get(owned_block_local)
                            .if_(BlockType::Result(ValType::I32))
                            .local_get(owned_block_local)
                            .i32_const(HEADER)
                            .i32_add()
                            .else_()
                            .i32_const(0)
                            .end()
                            .i32_store(memarg(0))
                            .local_get(local)
                            .i32_const(HEADER + destination as i32 + 4)
                            .i32_add()
                            .local_get(tag + 2)
                            .i32_store(memarg(0))
                            .local_get(local)
                            .i32_const(HEADER + destination as i32 + 8)
                            .i32_add()
                            .local_get(owned_block_local)
                            .i32_store(memarg(0));
                    }
                    output.instruction(&I::End);
                }
                if enumeration.record_payload {
                    let payload_fields = super::record_adapter::flattened_fields(
                        enumeration.record_layout.as_ref().unwrap(),
                    );
                    for (variant_index, case) in enumeration.variants.iter().enumerate() {
                        if case.record_type.is_none() {
                            continue;
                        }
                        output
                            .instructions()
                            .local_get(enum_tag_local)
                            .i32_const(variant_index as i32)
                            .i32_eq()
                            .if_(BlockType::Empty);
                        for payload_field in &payload_fields {
                            let guest_offset =
                                field.guest_offset + case.offset + payload_field.guest_offset;
                            let flat_offset = tag + 1 + payload_field.flat_offset;
                            match &payload_field.ty {
                                Type::Primitive(primitive) => {
                                    output
                                        .instructions()
                                        .local_get(local)
                                        .i32_const(HEADER + guest_offset as i32)
                                        .i32_add()
                                        .local_get(flat_offset);
                                    store(&mut output, *primitive, 0);
                                }
                                Type::String => {
                                    let length = flat_offset + 1;
                                    output
                                        .instructions()
                                        .local_get(length)
                                        .call(RESERVE)
                                        .local_set(owned_block_local)
                                        .local_get(length)
                                        .i32_eqz()
                                        .i32_eqz()
                                        .local_get(owned_block_local)
                                        .i32_eqz()
                                        .i32_and()
                                        .if_(BlockType::Empty)
                                        .unreachable()
                                        .end()
                                        .local_get(length)
                                        .if_(BlockType::Empty)
                                        .local_get(owned_block_local)
                                        .i32_const(HEADER)
                                        .i32_add()
                                        .local_get(flat_offset)
                                        .local_get(length)
                                        .memory_copy(0, 0)
                                        .end()
                                        .local_get(local)
                                        .i32_const(HEADER + guest_offset as i32)
                                        .i32_add()
                                        .local_get(owned_block_local)
                                        .if_(BlockType::Result(ValType::I32))
                                        .local_get(owned_block_local)
                                        .i32_const(HEADER)
                                        .i32_add()
                                        .else_()
                                        .i32_const(0)
                                        .end()
                                        .i32_store(memarg(0))
                                        .local_get(local)
                                        .i32_const(HEADER + guest_offset as i32 + 4)
                                        .i32_add()
                                        .local_get(length)
                                        .i32_store(memarg(0))
                                        .local_get(local)
                                        .i32_const(HEADER + guest_offset as i32 + 8)
                                        .i32_add()
                                        .local_get(owned_block_local)
                                        .i32_store(memarg(0));
                                }
                                Type::List(_) => {
                                    let list_ty = &payload_field.ty;
                                    let pointer = flat_offset;
                                    let length = pointer + 1;
                                    let destination = HEADER + guest_offset as i32;
                                    if is_recursive_list(list_ty) {
                                        let helpers = recursive_list_helpers
                                            .expect("recursive enum record List input helper");
                                        let (depth, width, strings) = list_shape(list_ty);
                                        output
                                            .instructions()
                                            .local_get(pointer)
                                            .local_get(length)
                                            .i32_const(depth)
                                            .i32_const(width)
                                            .i32_const(strings)
                                            .local_get(local)
                                            .i32_const(destination)
                                            .i32_add()
                                            .call(helpers.copy);
                                    } else if is_string_list(list_ty) {
                                        let helpers = string_list_helpers
                                            .expect("List<String> enum record input helper");
                                        output
                                            .instructions()
                                            .local_get(pointer)
                                            .local_get(length)
                                            .local_get(local)
                                            .i32_const(destination)
                                            .i32_add()
                                            .call(helpers.copy);
                                    } else {
                                        let Type::List(element) = list_ty else {
                                            unreachable!()
                                        };
                                        let Type::Primitive(primitive) = element.as_ref() else {
                                            unreachable!("primitive List payload field")
                                        };
                                        let (width, _) = layout(*primitive);
                                        output
                                            .instructions()
                                            .local_get(length)
                                            .i64_extend_i32_u()
                                            .i64_const(i64::from(width))
                                            .i64_mul()
                                            .local_tee(list_bytes_local)
                                            .i64_const(0x7fff_fff7)
                                            .i64_gt_u()
                                            .if_(BlockType::Empty)
                                            .unreachable()
                                            .end()
                                            .local_get(list_bytes_local)
                                            .i64_eqz()
                                            .if_(BlockType::Result(ValType::I32))
                                            .i32_const(0)
                                            .else_()
                                            .local_get(list_bytes_local)
                                            .i32_wrap_i64()
                                            .call(RESERVE)
                                            .end()
                                            .local_set(owned_block_local)
                                            .local_get(list_bytes_local)
                                            .i64_eqz()
                                            .if_(BlockType::Empty)
                                            .else_()
                                            .local_get(owned_block_local)
                                            .i32_const(HEADER)
                                            .i32_add()
                                            .local_get(pointer)
                                            .local_get(list_bytes_local)
                                            .i32_wrap_i64()
                                            .memory_copy(0, 0)
                                            .end()
                                            .local_get(local)
                                            .i32_const(destination)
                                            .i32_add()
                                            .local_get(owned_block_local)
                                            .if_(BlockType::Result(ValType::I32))
                                            .local_get(owned_block_local)
                                            .i32_const(HEADER)
                                            .i32_add()
                                            .else_()
                                            .i32_const(0)
                                            .end()
                                            .i32_store(memarg(0))
                                            .local_get(local)
                                            .i32_const(destination + 4)
                                            .i32_add()
                                            .local_get(length)
                                            .i32_store(memarg(0))
                                            .local_get(local)
                                            .i32_const(destination + 8)
                                            .i32_add()
                                            .local_get(owned_block_local)
                                            .i32_store(memarg(0));
                                    }
                                }
                                _ => unreachable!("enum record fields were validated"),
                            }
                        }
                        output.instruction(&I::End);
                    }
                }
            } else if field.ty == Type::String {
                let pointer = flat_starts[index] + field.flat_offset;
                let length = pointer + 1;
                output
                    .instructions()
                    .local_get(length)
                    .call(RESERVE)
                    .local_set(owned_block_local)
                    .local_get(length)
                    .i32_eqz()
                    .i32_eqz()
                    .local_get(owned_block_local)
                    .i32_eqz()
                    .i32_and()
                    .if_(BlockType::Empty)
                    .unreachable()
                    .end()
                    .local_get(length)
                    .if_(BlockType::Empty)
                    .local_get(owned_block_local)
                    .i32_const(HEADER)
                    .i32_add()
                    .local_get(pointer)
                    .local_get(length)
                    .memory_copy(0, 0)
                    .end()
                    .local_get(local)
                    .i32_const(HEADER)
                    .i32_add()
                    .i32_const(field.guest_offset as i32)
                    .i32_add()
                    .local_get(owned_block_local)
                    .i32_const(HEADER)
                    .i32_add()
                    .i32_store(memarg(0))
                    .local_get(local)
                    .i32_const(HEADER)
                    .i32_add()
                    .i32_const(field.guest_offset as i32)
                    .i32_add()
                    .i32_const(4)
                    .i32_add()
                    .local_get(length)
                    .i32_store(memarg(0))
                    .local_get(local)
                    .i32_const(HEADER)
                    .i32_add()
                    .i32_const(field.guest_offset as i32)
                    .i32_add()
                    .i32_const(8)
                    .i32_add()
                    .local_get(owned_block_local)
                    .i32_store(memarg(0));
            } else if let Type::List(element) = &field.ty {
                let pointer = flat_starts[index] + field.flat_offset;
                let length = pointer + 1;
                if is_recursive_list(&field.ty) {
                    let helpers = recursive_list_helpers.expect("recursive List input helpers");
                    let width = match list_leaf(&field.ty) {
                        Type::Primitive(primitive) => layout(*primitive).0,
                        Type::String => 0,
                        _ => unreachable!("nested Lists require primitive or String leaves"),
                    };
                    output
                        .instructions()
                        .local_get(pointer)
                        .local_get(length)
                        .i32_const(list_depth(&field.ty) as i32)
                        .i32_const(width as i32)
                        .i32_const(i32::from(list_leaf(&field.ty) == &Type::String))
                        .local_get(local)
                        .i32_const(HEADER + field.guest_offset as i32)
                        .i32_add()
                        .call(helpers.copy);
                    continue;
                }
                if **element == Type::String {
                    let helpers = string_list_helpers.expect("List<String> adapter helpers");
                    output
                        .instructions()
                        .local_get(pointer)
                        .local_get(length)
                        .local_get(local)
                        .i32_const(HEADER + field.guest_offset as i32)
                        .i32_add()
                        .call(helpers.copy);
                    continue;
                }
                let Type::Primitive(primitive) = element.as_ref() else {
                    unreachable!("record validation only admits primitive or String List fields")
                };
                let (width, _) = layout(*primitive);
                output
                    .instructions()
                    .local_get(length)
                    .i64_extend_i32_u()
                    .i64_const(i64::from(width))
                    .i64_mul()
                    .local_tee(list_bytes_local)
                    .i64_const(0x7fff_fff7)
                    .i64_gt_u()
                    .if_(BlockType::Empty)
                    .unreachable()
                    .end()
                    .local_get(list_bytes_local)
                    .i64_eqz()
                    .if_(BlockType::Result(ValType::I32))
                    .i32_const(0)
                    .else_()
                    .local_get(list_bytes_local)
                    .i32_wrap_i64()
                    .call(RESERVE)
                    .end()
                    .local_set(owned_block_local)
                    .local_get(list_bytes_local)
                    .i64_eqz()
                    .i32_eqz()
                    .local_get(owned_block_local)
                    .i32_eqz()
                    .i32_and()
                    .if_(BlockType::Empty)
                    .unreachable()
                    .end()
                    .local_get(list_bytes_local)
                    .i64_eqz()
                    .i32_eqz()
                    .if_(BlockType::Empty)
                    .local_get(owned_block_local)
                    .i32_const(HEADER)
                    .i32_add()
                    .local_get(pointer)
                    .local_get(list_bytes_local)
                    .i32_wrap_i64()
                    .memory_copy(0, 0)
                    .end()
                    .local_get(local)
                    .i32_const(HEADER)
                    .i32_add()
                    .i32_const(field.guest_offset as i32)
                    .i32_add()
                    .local_get(owned_block_local)
                    .if_(BlockType::Result(ValType::I32))
                    .local_get(owned_block_local)
                    .i32_const(HEADER)
                    .i32_add()
                    .else_()
                    .i32_const(0)
                    .end()
                    .i32_store(memarg(0))
                    .local_get(local)
                    .i32_const(HEADER)
                    .i32_add()
                    .i32_const(field.guest_offset as i32)
                    .i32_add()
                    .i32_const(4)
                    .i32_add()
                    .local_get(length)
                    .i32_store(memarg(0))
                    .local_get(local)
                    .i32_const(HEADER)
                    .i32_add()
                    .i32_const(field.guest_offset as i32)
                    .i32_add()
                    .i32_const(8)
                    .i32_add()
                    .local_get(owned_block_local)
                    .i32_store(memarg(0));
            }
        }
    }
    if let Some(record) = result_record {
        reserve(&mut output, result_block_local, record.size as i32);
    }
    let mut ordinal = 0u32;
    for (index, record) in parameters.iter().enumerate() {
        if record.is_some() {
            output
                .instructions()
                .local_get(parameter_block_base + ordinal)
                .i32_const(HEADER)
                .i32_add();
            ordinal += 1;
        } else if function.signature.parameters[index].ty == Type::String {
            output
                .instructions()
                .local_get(source_descriptor_local)
                .i32_const(HEADER)
                .i32_add();
        } else {
            output.instruction(&I::LocalGet(flat_starts[index]));
        }
    }
    if result_record.is_some() {
        output
            .instructions()
            .local_get(result_block_local)
            .i32_const(HEADER)
            .i32_add();
    }
    if has_source_string {
        output
            .instructions()
            .local_get(view_descriptor_local)
            .i32_const(HEADER)
            .i32_add();
    }
    output.instruction(&I::Call(MAIN));
    if let Some(record) = result_record {
        if !indirect_result {
            let field = &result_fields[0];
            output
                .instructions()
                .local_get(result_block_local)
                .i32_const(HEADER)
                .i32_add();
            match field.ty {
                Type::Primitive(primitive) => load(&mut output, primitive, field.guest_offset),
                Type::Enum(id) => {
                    let TypeDefKind::Enum { variants } = &program.types[id.0 as usize].kind else {
                        unreachable!("array enum shape was validated")
                    };
                    let tag_bytes = if variants.len() <= 256 {
                        1
                    } else if variants.len() <= 65_536 {
                        2
                    } else {
                        4
                    };
                    load_enum_tag(&mut output, field.guest_offset, tag_bytes);
                }
                _ => unreachable!("fixed array scalar result shape was validated"),
            }
            output.instruction(&I::LocalSet(result_local));
        } else {
            let allocation_size = record
                .canonical_size
                .checked_add(16)
                .ok_or("record result allocation exceeds the Wasm address space")?;
            reserve(&mut output, output_block_local, allocation_size as i32);
            output
                .instructions()
                .local_get(output_block_local)
                .i32_const(HEADER)
                .i32_add()
                .i32_const(7)
                .i32_add()
                .i32_const(-8)
                .i32_and()
                .local_set(output_data_local);
            let mut borrowed_view_ordinal = 0u32;
            for field in &result_fields {
                if let Type::Primitive(primitive) = field.ty {
                    output
                        .instructions()
                        .local_get(output_data_local)
                        .local_get(result_block_local)
                        .i32_const(HEADER)
                        .i32_add();
                    load(&mut output, primitive, field.guest_offset);
                    store(&mut output, primitive, field.canonical_offset);
                } else if let Some(depth) = field.borrowed_option_depth {
                    let view_descriptor_offset = borrowed_view_ordinal * 12;
                    borrowed_view_ordinal += 1;
                    for offset in (0..depth + 2).map(|slot| slot * 4) {
                        output
                            .instructions()
                            .local_get(output_data_local)
                            .i32_const((field.canonical_offset + offset) as i32)
                            .i32_add()
                            .i32_const(0)
                            .i32_store(memarg(0));
                    }
                    for level in 0..depth {
                        output
                            .instructions()
                            .local_get(result_block_local)
                            .i32_const((HEADER as u32 + field.guest_offset + level * 4) as i32)
                            .i32_add()
                            .i32_load8_u(memarg(0))
                            .i32_eqz()
                            .local_set(borrowed_tag_local)
                            .local_get(output_data_local)
                            .i32_const((field.canonical_offset + level * 4) as i32)
                            .i32_add()
                            .local_get(borrowed_tag_local)
                            .i32_store(memarg(0))
                            .local_get(borrowed_tag_local)
                            .if_(BlockType::Empty);
                    }
                    output
                        .instructions()
                        .local_get(view_descriptor_local)
                        .i32_const(HEADER + view_descriptor_offset as i32)
                        .i32_add()
                        .i32_load(memarg(0))
                        .local_set(borrowed_source_pointer_local)
                        .local_get(view_descriptor_local)
                        .i32_const(HEADER + view_descriptor_offset as i32 + 4)
                        .i32_add()
                        .i32_load(memarg(0))
                        .local_set(borrowed_source_length_local)
                        .i32_const(0)
                        .i32_const(0)
                        .i32_const(1)
                        .local_get(borrowed_source_length_local)
                        .call(REALLOC)
                        .local_set(borrowed_string_pointer_local)
                        .local_get(borrowed_source_length_local)
                        .if_(BlockType::Empty)
                        .local_get(borrowed_string_pointer_local)
                        .local_get(borrowed_source_pointer_local)
                        .local_get(borrowed_source_length_local)
                        .memory_copy(0, 0)
                        .end()
                        .local_get(output_data_local)
                        .i32_const((field.canonical_offset + depth * 4) as i32)
                        .i32_add()
                        .local_get(borrowed_string_pointer_local)
                        .i32_store(memarg(0))
                        .local_get(output_data_local)
                        .i32_const((field.canonical_offset + (depth + 1) * 4) as i32)
                        .i32_add()
                        .local_get(borrowed_source_length_local)
                        .i32_store(memarg(0));
                    for _ in 0..depth {
                        output.instruction(&I::End);
                    }
                } else if let Type::Enum(id) = field.ty {
                    let enumeration = field.enum_layout.as_deref().unwrap_or_else(|| {
                        let _ = id;
                        unreachable!("fixed-array enum metadata was validated")
                    });
                    output
                        .instructions()
                        .local_get(output_data_local)
                        .i32_const(field.canonical_offset as i32)
                        .i32_add()
                        .local_get(result_block_local)
                        .i32_const(HEADER)
                        .i32_add();
                    load_enum_tag(&mut output, field.guest_offset, enumeration.tag_bytes);
                    if enumeration.has_payload {
                        output.instruction(&I::LocalTee(enum_tag_local));
                    }
                    output.instruction(&I::I32Store(memarg(0)));
                    for (variant_index, case) in enumeration.variants.iter().enumerate() {
                        if let Some(primitive) = case.payload {
                            output
                                .instructions()
                                .local_get(enum_tag_local)
                                .i32_const(variant_index as i32)
                                .i32_eq()
                                .if_(BlockType::Empty)
                                .local_get(output_data_local)
                                .i32_const(
                                    (field.canonical_offset + enumeration.canonical_payload_offset)
                                        as i32,
                                )
                                .i32_add()
                                .local_get(result_block_local)
                                .i32_const(HEADER)
                                .i32_add();
                            load(&mut output, primitive, field.guest_offset + case.offset);
                            store(&mut output, primitive, 0);
                            output.instruction(&I::End);
                        }
                    }
                    for (variant_index, case) in enumeration.variants.iter().enumerate() {
                        if !case.string_payload {
                            continue;
                        }
                        output
                            .instructions()
                            .local_get(enum_tag_local)
                            .i32_const(variant_index as i32)
                            .i32_eq()
                            .if_(BlockType::Empty)
                            .local_get(output_data_local)
                            .i32_const(
                                (field.canonical_offset + enumeration.canonical_payload_offset)
                                    as i32,
                            )
                            .i32_add()
                            .local_get(result_block_local)
                            .i32_const(HEADER + (field.guest_offset + case.offset) as i32)
                            .i32_add()
                            .i32_load(memarg(0))
                            .i32_store(memarg(0))
                            .local_get(output_data_local)
                            .i32_const(
                                (field.canonical_offset + enumeration.canonical_payload_offset + 4)
                                    as i32,
                            )
                            .i32_add()
                            .local_get(result_block_local)
                            .i32_const(HEADER + (field.guest_offset + case.offset + 4) as i32)
                            .i32_add()
                            .i32_load(memarg(0))
                            .i32_store(memarg(0))
                            .end();
                    }
                    for (variant_index, case) in enumeration.variants.iter().enumerate() {
                        let Some(list_ty) = case.list_type.as_ref() else {
                            continue;
                        };
                        let guest_descriptor = (field.guest_offset + case.offset) as i32 + HEADER;
                        let canonical_payload =
                            field.canonical_offset + enumeration.canonical_payload_offset;
                        output
                            .instructions()
                            .local_get(enum_tag_local)
                            .i32_const(variant_index as i32)
                            .i32_eq()
                            .if_(BlockType::Empty);
                        if is_recursive_list(list_ty) {
                            let helpers =
                                recursive_list_helpers.expect("recursive enum List result helper");
                            let (depth, _width, strings) = list_shape(list_ty);
                            output
                                .instructions()
                                .local_get(result_block_local)
                                .i32_const(guest_descriptor as i32)
                                .i32_add()
                                .i32_const(depth)
                                .i32_const(strings)
                                .local_get(output_data_local)
                                .i32_const(canonical_payload as i32)
                                .i32_add()
                                .call(helpers.normalize_result);
                        } else if is_string_list(list_ty) {
                            let helpers =
                                string_list_helpers.expect("List<String> enum result helper");
                            output
                                .instructions()
                                .local_get(result_block_local)
                                .i32_const(guest_descriptor as i32)
                                .i32_add()
                                .local_get(output_data_local)
                                .i32_const(canonical_payload as i32)
                                .i32_add()
                                .call(helpers.normalize_result);
                        } else {
                            let Type::List(element) = list_ty else {
                                unreachable!("enum list payload is a List")
                            };
                            let Type::Primitive(primitive) = element.as_ref() else {
                                unreachable!("non-recursive enum Lists contain primitive elements")
                            };
                            let (width, align) = layout(*primitive);
                            output
                                .instructions()
                                .local_get(result_block_local)
                                .i32_const((guest_descriptor + 4) as i32)
                                .i32_add()
                                .i32_load(memarg(0))
                                .i64_extend_i32_u()
                                .i64_const(i64::from(width))
                                .i64_mul()
                                .local_tee(list_bytes_local)
                                .i64_const(0x7fff_fff7)
                                .i64_gt_u()
                                .if_(BlockType::Empty)
                                .unreachable()
                                .end()
                                .local_get(list_bytes_local)
                                .i64_eqz()
                                .if_(BlockType::Result(ValType::I32))
                                .i32_const(0)
                                .else_()
                                .i32_const(0)
                                .i32_const(0)
                                .i32_const(align as i32)
                                .local_get(list_bytes_local)
                                .i32_wrap_i64()
                                .call(REALLOC)
                                .end()
                                .local_set(owned_block_local);
                            output
                                .instructions()
                                .local_get(list_bytes_local)
                                .i64_eqz()
                                .i32_eqz()
                                .local_get(owned_block_local)
                                .i32_eqz()
                                .i32_and()
                                .if_(BlockType::Empty)
                                .unreachable()
                                .end()
                                .local_get(list_bytes_local)
                                .i64_eqz()
                                .if_(BlockType::Empty)
                                .else_()
                                .local_get(owned_block_local)
                                .local_get(result_block_local)
                                .i32_const(guest_descriptor as i32)
                                .i32_add()
                                .i32_load(memarg(0))
                                .local_get(list_bytes_local)
                                .i32_wrap_i64()
                                .memory_copy(0, 0)
                                .end()
                                .local_get(output_data_local)
                                .i32_const(canonical_payload as i32)
                                .i32_add()
                                .local_get(owned_block_local)
                                .i32_store(memarg(0))
                                .local_get(output_data_local)
                                .i32_const((canonical_payload + 4) as i32)
                                .i32_add()
                                .local_get(result_block_local)
                                .i32_const((guest_descriptor + 4) as i32)
                                .i32_add()
                                .i32_load(memarg(0))
                                .i32_store(memarg(0))
                                .local_get(result_block_local)
                                .i32_const((guest_descriptor + 8) as i32)
                                .i32_add()
                                .i32_load(memarg(0))
                                .if_(BlockType::Empty)
                                .local_get(result_block_local)
                                .i32_const((guest_descriptor + 8) as i32)
                                .i32_add()
                                .i32_load(memarg(0))
                                .call(RELEASE)
                                .end();
                        }
                        output.instruction(&I::End);
                    }
                    if enumeration.record_payload {
                        let payload_fields = enum_record_fields(field);
                        for (variant_index, case) in enumeration.variants.iter().enumerate() {
                            if case.record_type.is_none() {
                                continue;
                            }
                            let guest_base = field.guest_offset + case.offset;
                            let canonical_base =
                                field.canonical_offset + enumeration.canonical_payload_offset;
                            output
                                .instructions()
                                .local_get(enum_tag_local)
                                .i32_const(variant_index as i32)
                                .i32_eq()
                                .if_(BlockType::Empty);
                            for payload_field in &payload_fields {
                                let guest_offset = guest_base + payload_field.guest_offset;
                                let canonical_offset =
                                    canonical_base + payload_field.canonical_offset;
                                match &payload_field.ty {
                                    Type::Primitive(primitive) => {
                                        output
                                            .instructions()
                                            .local_get(output_data_local)
                                            .i32_const(canonical_offset as i32)
                                            .i32_add()
                                            .local_get(result_block_local)
                                            .i32_const(HEADER + guest_offset as i32)
                                            .i32_add();
                                        load(&mut output, *primitive, 0);
                                        store(&mut output, *primitive, 0);
                                    }
                                    Type::String => {
                                        output
                                            .instructions()
                                            .local_get(output_data_local)
                                            .i32_const(canonical_offset as i32)
                                            .i32_add()
                                            .local_get(result_block_local)
                                            .i32_const(HEADER + guest_offset as i32)
                                            .i32_add()
                                            .i32_load(memarg(0))
                                            .i32_store(memarg(0))
                                            .local_get(output_data_local)
                                            .i32_const((canonical_offset + 4) as i32)
                                            .i32_add()
                                            .local_get(result_block_local)
                                            .i32_const(HEADER + guest_offset as i32 + 4)
                                            .i32_add()
                                            .i32_load(memarg(0))
                                            .i32_store(memarg(0));
                                    }
                                    Type::List(_) => {
                                        let list_ty = &payload_field.ty;
                                        let guest_descriptor = HEADER as u32 + guest_offset;
                                        if is_recursive_list(list_ty) {
                                            let helpers = recursive_list_helpers
                                                .expect("recursive enum record List result helper");
                                            let (depth, _width, strings) = list_shape(list_ty);
                                            output
                                                .instructions()
                                                .local_get(result_block_local)
                                                .i32_const(guest_descriptor as i32)
                                                .i32_add()
                                                .i32_const(depth)
                                                .i32_const(strings)
                                                .local_get(output_data_local)
                                                .i32_const(canonical_offset as i32)
                                                .i32_add()
                                                .call(helpers.normalize_result);
                                        } else if is_string_list(list_ty) {
                                            let helpers = string_list_helpers
                                                .expect("List<String> enum record result helper");
                                            output
                                                .instructions()
                                                .local_get(result_block_local)
                                                .i32_const(guest_descriptor as i32)
                                                .i32_add()
                                                .local_get(output_data_local)
                                                .i32_const(canonical_offset as i32)
                                                .i32_add()
                                                .call(helpers.normalize_result);
                                        } else {
                                            let Type::List(element) = list_ty else {
                                                unreachable!()
                                            };
                                            let Type::Primitive(primitive) = element.as_ref()
                                            else {
                                                unreachable!("primitive List payload field")
                                            };
                                            let (width, align) = layout(*primitive);
                                            output
                                                .instructions()
                                                .local_get(result_block_local)
                                                .i32_const((guest_descriptor + 4) as i32)
                                                .i32_add()
                                                .i32_load(memarg(0))
                                                .i64_extend_i32_u()
                                                .i64_const(i64::from(width))
                                                .i64_mul()
                                                .local_tee(list_bytes_local)
                                                .i64_const(0x7fff_fff7)
                                                .i64_gt_u()
                                                .if_(BlockType::Empty)
                                                .unreachable()
                                                .end()
                                                .local_get(list_bytes_local)
                                                .i64_eqz()
                                                .if_(BlockType::Result(ValType::I32))
                                                .i32_const(0)
                                                .else_()
                                                .i32_const(0)
                                                .i32_const(0)
                                                .i32_const(align as i32)
                                                .local_get(list_bytes_local)
                                                .i32_wrap_i64()
                                                .call(REALLOC)
                                                .end()
                                                .local_set(owned_block_local);
                                            output
                                                .instructions()
                                                .local_get(list_bytes_local)
                                                .i64_eqz()
                                                .i32_eqz()
                                                .local_get(owned_block_local)
                                                .i32_eqz()
                                                .i32_and()
                                                .if_(BlockType::Empty)
                                                .unreachable()
                                                .end()
                                                .local_get(list_bytes_local)
                                                .i64_eqz()
                                                .if_(BlockType::Empty)
                                                .else_()
                                                .local_get(owned_block_local)
                                                .local_get(result_block_local)
                                                .i32_const(guest_descriptor as i32)
                                                .i32_add()
                                                .i32_load(memarg(0))
                                                .local_get(list_bytes_local)
                                                .i32_wrap_i64()
                                                .memory_copy(0, 0)
                                                .end()
                                                .local_get(output_data_local)
                                                .i32_const(canonical_offset as i32)
                                                .i32_add()
                                                .local_get(owned_block_local)
                                                .i32_store(memarg(0))
                                                .local_get(output_data_local)
                                                .i32_const((canonical_offset + 4) as i32)
                                                .i32_add()
                                                .local_get(result_block_local)
                                                .i32_const((guest_descriptor + 4) as i32)
                                                .i32_add()
                                                .i32_load(memarg(0))
                                                .i32_store(memarg(0))
                                                .local_get(result_block_local)
                                                .i32_const((guest_descriptor + 8) as i32)
                                                .i32_add()
                                                .i32_load(memarg(0))
                                                .if_(BlockType::Empty)
                                                .local_get(result_block_local)
                                                .i32_const((guest_descriptor + 8) as i32)
                                                .i32_add()
                                                .i32_load(memarg(0))
                                                .call(RELEASE)
                                                .end();
                                        }
                                    }
                                    _ => unreachable!("enum record fields were validated"),
                                }
                            }
                            output.instruction(&I::End);
                        }
                    }
                } else if field.ty == Type::String {
                    output
                        .instructions()
                        .local_get(output_data_local)
                        .i32_const(field.canonical_offset as i32)
                        .i32_add()
                        .local_get(result_block_local)
                        .i32_const(HEADER)
                        .i32_add()
                        .i32_const(field.guest_offset as i32)
                        .i32_add()
                        .i32_load(memarg(0))
                        .i32_store(memarg(0))
                        .local_get(output_data_local)
                        .i32_const(field.canonical_offset as i32)
                        .i32_add()
                        .i32_const(4)
                        .i32_add()
                        .local_get(result_block_local)
                        .i32_const(HEADER)
                        .i32_add()
                        .i32_const(field.guest_offset as i32)
                        .i32_add()
                        .i32_load(memarg(4))
                        .i32_store(memarg(0));
                } else if let Type::List(element) = &field.ty {
                    if is_recursive_list(&field.ty) {
                        let helpers =
                            recursive_list_helpers.expect("recursive List result helpers");
                        output
                            .instructions()
                            .local_get(result_block_local)
                            .i32_const(HEADER + field.guest_offset as i32)
                            .i32_add()
                            .i32_const(list_depth(&field.ty) as i32)
                            .i32_const(i32::from(list_leaf(&field.ty) == &Type::String))
                            .local_get(output_data_local)
                            .i32_const(field.canonical_offset as i32)
                            .i32_add()
                            .call(helpers.normalize_result);
                        continue;
                    }
                    if **element == Type::String {
                        let helpers = string_list_helpers.expect("List<String> adapter helpers");
                        output
                            .instructions()
                            .local_get(result_block_local)
                            .i32_const(HEADER + field.guest_offset as i32)
                            .i32_add()
                            .local_get(output_data_local)
                            .i32_const(field.canonical_offset as i32)
                            .i32_add()
                            .call(helpers.normalize_result);
                        continue;
                    }
                    let Type::Primitive(primitive) = element.as_ref() else {
                        unreachable!("record validation only admits primitive List fields")
                    };
                    let (width, align) = layout(*primitive);
                    output
                        .instructions()
                        .local_get(result_block_local)
                        .i32_const(HEADER + field.guest_offset as i32 + 4)
                        .i32_add()
                        .i32_load(memarg(0))
                        .i64_extend_i32_u()
                        .i64_const(i64::from(width))
                        .i64_mul()
                        .local_tee(list_bytes_local)
                        .i64_const(0x7fff_fff7)
                        .i64_gt_u()
                        .if_(BlockType::Empty)
                        .unreachable()
                        .end()
                        .local_get(list_bytes_local)
                        .i64_eqz()
                        .if_(BlockType::Result(ValType::I32))
                        .i32_const(0)
                        .else_()
                        .i32_const(0)
                        .i32_const(0)
                        .i32_const(align as i32)
                        .local_get(list_bytes_local)
                        .i32_wrap_i64()
                        .call(REALLOC)
                        .end()
                        .local_set(owned_block_local);
                    output
                        .instructions()
                        .local_get(list_bytes_local)
                        .i64_eqz()
                        .i32_eqz()
                        .local_get(owned_block_local)
                        .i32_eqz()
                        .i32_and()
                        .if_(BlockType::Empty)
                        .unreachable()
                        .end()
                        .local_get(list_bytes_local)
                        .i64_eqz()
                        .i32_eqz()
                        .if_(BlockType::Empty)
                        .local_get(owned_block_local)
                        .local_get(result_block_local)
                        .i32_const(HEADER + field.guest_offset as i32)
                        .i32_add()
                        .i32_load(memarg(0))
                        .local_get(list_bytes_local)
                        .i32_wrap_i64()
                        .memory_copy(0, 0)
                        .end()
                        .local_get(output_data_local)
                        .i32_const(field.canonical_offset as i32)
                        .i32_add()
                        .local_get(owned_block_local)
                        .i32_store(memarg(0))
                        .local_get(output_data_local)
                        .i32_const(field.canonical_offset as i32 + 4)
                        .i32_add()
                        .local_get(result_block_local)
                        .i32_const(HEADER + field.guest_offset as i32 + 4)
                        .i32_add()
                        .i32_load(memarg(0))
                        .i32_store(memarg(0))
                        .local_get(result_block_local)
                        .i32_const(HEADER + field.guest_offset as i32 + 8)
                        .i32_add()
                        .i32_load(memarg(0))
                        .if_(BlockType::Empty)
                        .local_get(result_block_local)
                        .i32_const(HEADER + field.guest_offset as i32 + 8)
                        .i32_add()
                        .i32_load(memarg(0))
                        .call(RELEASE)
                        .end();
                }
            }
            output
                .instructions()
                .local_get(output_data_local)
                .i32_const(record.canonical_size as i32)
                .i32_add()
                .local_get(output_block_local)
                .i32_store(memarg(0));
        }
    } else if scalar_result {
        output.instruction(&I::LocalSet(result_local));
    }
    for (index, record) in parameters.iter().enumerate() {
        if record.is_none() {
            continue;
        }
        for field in parameter_fields[index]
            .iter()
            .filter(|field| field.ty == Type::String || matches!(field.ty, Type::List(_)))
        {
            let pointer = flat_starts[index] + field.flat_offset;
            if is_string_list(&field.ty) {
                let helpers = string_list_helpers.expect("List<String> input helpers");
                output
                    .instructions()
                    .local_get(pointer)
                    .local_get(pointer + 1)
                    .call(helpers.release_input);
                continue;
            }
            if is_recursive_list(&field.ty) {
                let helpers = recursive_list_helpers.expect("recursive List input helpers");
                output
                    .instructions()
                    .local_get(pointer)
                    .local_get(pointer + 1)
                    .i32_const(list_depth(&field.ty) as i32)
                    .i32_const(i32::from(list_leaf(&field.ty) == &Type::String))
                    .i32_const(1)
                    .call(helpers.release_input);
                continue;
            }
            output
                .instructions()
                .local_get(pointer)
                .if_(BlockType::Empty)
                .local_get(pointer)
                .i32_const(4)
                .i32_sub()
                .i32_load(memarg(0))
                .call(RELEASE)
                .end();
        }
        for field in parameter_fields[index].iter().filter(|field| {
            field
                .enum_layout
                .as_ref()
                .is_some_and(|enumeration| enumeration.string_payload)
        }) {
            let enumeration = field.enum_layout.as_deref().unwrap();
            let tag = flat_starts[index] + field.flat_offset;
            let pointer = tag + 1;
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                if !case.string_payload {
                    continue;
                }
                output
                    .instructions()
                    .local_get(tag)
                    .i32_const(case_index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty)
                    .local_get(pointer)
                    .if_(BlockType::Empty)
                    .local_get(pointer)
                    .i32_const(4)
                    .i32_sub()
                    .i32_load(memarg(0))
                    .call(RELEASE)
                    .end()
                    .end();
            }
        }
        for field in parameter_fields[index]
            .iter()
            .filter(|field| field_list_type(field).is_some() && field.enum_layout.is_some())
        {
            let enumeration = field.enum_layout.as_deref().unwrap();
            let tag = flat_starts[index] + field.flat_offset;
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                let Some(list_ty) = case.list_type.as_ref() else {
                    continue;
                };
                output
                    .instructions()
                    .local_get(tag)
                    .i32_const(case_index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty);
                if is_recursive_list(list_ty) {
                    let helpers =
                        recursive_list_helpers.expect("recursive enum List release helper");
                    let (depth, _width, strings) = list_shape(list_ty);
                    output
                        .instructions()
                        .local_get(tag + 1)
                        .local_get(tag + 2)
                        .i32_const(depth)
                        .i32_const(strings)
                        .i32_const(1)
                        .call(helpers.release_input);
                } else if is_string_list(list_ty) {
                    let helpers = string_list_helpers.expect("List<String> enum release helper");
                    output
                        .instructions()
                        .local_get(tag + 1)
                        .local_get(tag + 2)
                        .call(helpers.release_input);
                } else {
                    output
                        .instructions()
                        .local_get(tag + 1)
                        .if_(BlockType::Empty)
                        .local_get(tag + 1)
                        .i32_const(4)
                        .i32_sub()
                        .i32_load(memarg(0))
                        .call(RELEASE)
                        .end();
                }
                output.instruction(&I::End);
            }
        }
        for field in parameter_fields[index].iter().filter(|field| {
            field
                .enum_layout
                .as_ref()
                .is_some_and(|enumeration| enumeration.record_payload)
        }) {
            let enumeration = field.enum_layout.as_deref().unwrap();
            let tag = flat_starts[index] + field.flat_offset;
            let payload_fields = enum_record_fields(field);
            for (case_index, case) in enumeration.variants.iter().enumerate() {
                if case.record_type.is_none() {
                    continue;
                }
                output
                    .instructions()
                    .local_get(tag)
                    .i32_const(case_index as i32)
                    .i32_eq()
                    .if_(BlockType::Empty);
                for payload_field in &payload_fields {
                    let pointer = tag + 1 + payload_field.flat_offset;
                    match &payload_field.ty {
                        Type::String => {
                            output
                                .instructions()
                                .local_get(pointer)
                                .if_(BlockType::Empty)
                                .local_get(pointer)
                                .i32_const(4)
                                .i32_sub()
                                .i32_load(memarg(0))
                                .call(RELEASE)
                                .end();
                        }
                        Type::List(_) => {
                            let list_ty = &payload_field.ty;
                            if is_recursive_list(list_ty) {
                                let helpers = recursive_list_helpers
                                    .expect("recursive enum record List release helper");
                                let (depth, _width, strings) = list_shape(list_ty);
                                output
                                    .instructions()
                                    .local_get(pointer)
                                    .local_get(pointer + 1)
                                    .i32_const(depth)
                                    .i32_const(strings)
                                    .i32_const(1)
                                    .call(helpers.release_input);
                            } else if is_string_list(list_ty) {
                                let helpers = string_list_helpers
                                    .expect("List<String> enum record release helper");
                                output
                                    .instructions()
                                    .local_get(pointer)
                                    .local_get(pointer + 1)
                                    .call(helpers.release_input);
                            } else {
                                output
                                    .instructions()
                                    .local_get(pointer)
                                    .if_(BlockType::Empty)
                                    .local_get(pointer)
                                    .i32_const(4)
                                    .i32_sub()
                                    .i32_load(memarg(0))
                                    .call(RELEASE)
                                    .end();
                            }
                        }
                        _ => {}
                    }
                }
                output.instruction(&I::End);
            }
        }
    }
    ordinal = 0;
    for record in parameters {
        if record.is_some() {
            output
                .instructions()
                .local_get(parameter_block_base + ordinal)
                .call(RELEASE);
            ordinal += 1;
        }
    }
    if has_source_string {
        output
            .instructions()
            .local_get(owned_block_local)
            .if_(BlockType::Empty)
            .local_get(owned_block_local)
            .call(RELEASE)
            .end()
            .local_get(source_descriptor_local)
            .call(RELEASE)
            .local_get(view_descriptor_local)
            .call(RELEASE);
    }
    if result_record.is_some() {
        output
            .instructions()
            .local_get(result_block_local)
            .call(RELEASE);
    }
    if result_record.is_some() {
        if !indirect_result {
            output.instruction(&I::LocalGet(result_local));
        } else {
            output.instruction(&I::LocalGet(output_data_local));
        }
    } else if scalar_result {
        output.instruction(&I::LocalGet(result_local));
    }
    output.instruction(&I::End);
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

fn is_error_enum(program: &Program, id: memobits_ir::TypeId) -> bool {
    let Some(TypeDefKind::Enum { variants }) = program.types.get(id.0 as usize).map(|d| &d.kind)
    else {
        return false;
    };
    if variants.is_empty() {
        return false;
    }
    let mut payload = None;
    variants
        .iter()
        .all(|variant| match variant.payload.as_slice() {
            [] => true,
            [Type::Primitive(primitive)] if *primitive != Primitive::Unit => {
                if payload.is_some_and(|known| known != *primitive) {
                    return false;
                }
                payload = Some(*primitive);
                true
            }
            _ => false,
        })
}

fn error_enum_layout(
    program: &Program,
    id: memobits_ir::TypeId,
) -> Result<(u32, u32, u32, u32), String> {
    let TypeDefKind::Enum { variants } = &program.types[id.0 as usize].kind else {
        return Err("expected an Error enum field".into());
    };
    let tag = enum_tag_width(program, id);
    let payload = variants
        .iter()
        .find_map(|variant| match variant.payload.as_slice() {
            [Type::Primitive(primitive)] => Some(*primitive),
            _ => None,
        });
    let Some(payload) = payload else {
        return Ok((tag, tag, tag, tag));
    };
    let (payload_size, payload_align) = layout(payload);
    let payload_offset = align_up(tag, payload_align).ok_or("Error enum layout overflow")?;
    let align = tag.max(payload_align);
    let size = align_up(
        payload_offset
            .checked_add(payload_size)
            .ok_or("Error enum layout overflow")?,
        align,
    )
    .ok_or("Error enum layout overflow")?;
    let canonical_payload_offset =
        align_up(4, payload_align).ok_or("canonical Error enum layout overflow")?;
    let canonical_align = 4.max(payload_align);
    let canonical_size = align_up(
        canonical_payload_offset
            .checked_add(payload_size)
            .ok_or("canonical Error enum layout overflow")?,
        canonical_align,
    )
    .ok_or("canonical Error enum layout overflow")?;
    Ok((size, align, canonical_size, canonical_align))
}

fn enum_tag_width(program: &Program, id: memobits_ir::TypeId) -> u32 {
    let TypeDefKind::Enum { variants } = &program.types[id.0 as usize].kind else {
        unreachable!("validated enum type")
    };
    match variants.len() {
        0..=256 => 1,
        257..=65_536 => 2,
        _ => 4,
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

fn core_type_type(ty: &Type) -> Result<ValType, String> {
    match ty {
        Type::String => Ok(ValType::I32),
        Type::Enum(_) => Ok(ValType::I32),
        Type::Primitive(primitive) if *primitive != Primitive::Unit => Ok(core_type(*primitive)),
        _ => Err("unsupported Component record field type".into()),
    }
}

fn store_enum_tag(body: &mut WasmFunction, offset: u32, tag_bytes: u32) {
    let argument = memarg(offset);
    match tag_bytes {
        1 => body.instruction(&I::I32Store8(MemArg {
            align: 0,
            ..argument
        })),
        2 => body.instruction(&I::I32Store16(MemArg {
            align: 1,
            ..argument
        })),
        4 => body.instruction(&I::I32Store(argument)),
        _ => unreachable!("enum tag size is one, two, or four bytes"),
    };
}

fn load_enum_tag(body: &mut WasmFunction, offset: u32, tag_bytes: u32) {
    let argument = memarg(offset);
    match tag_bytes {
        1 => body.instruction(&I::I32Load8U(MemArg {
            align: 0,
            ..argument
        })),
        2 => body.instruction(&I::I32Load16U(MemArg {
            align: 1,
            ..argument
        })),
        4 => body.instruction(&I::I32Load(argument)),
        _ => unreachable!("enum tag size is one, two, or four bytes"),
    };
}

fn store(body: &mut WasmFunction, primitive: Primitive, offset: u32) {
    let argument = memarg(offset);
    match primitive {
        Primitive::Bool | Primitive::I8 | Primitive::U8 => {
            body.instruction(&I::I32Store8(MemArg {
                align: 0,
                ..argument
            }))
        }
        Primitive::I16 | Primitive::U16 => body.instruction(&I::I32Store16(MemArg {
            align: 1,
            ..argument
        })),
        Primitive::I32 | Primitive::U32 | Primitive::Char => {
            body.instruction(&I::I32Store(MemArg {
                align: 2,
                ..argument
            }))
        }
        Primitive::I64 | Primitive::U64 => body.instruction(&I::I64Store(MemArg {
            align: 3,
            ..argument
        })),
        Primitive::F32 => body.instruction(&I::F32Store(MemArg {
            align: 2,
            ..argument
        })),
        Primitive::F64 => body.instruction(&I::F64Store(MemArg {
            align: 3,
            ..argument
        })),
        Primitive::Unit => unreachable!(),
    };
}

fn load(body: &mut WasmFunction, primitive: Primitive, offset: u32) {
    let argument = memarg(offset);
    match primitive {
        Primitive::Bool | Primitive::U8 => body.instruction(&I::I32Load8U(MemArg {
            align: 0,
            ..argument
        })),
        Primitive::I8 => body.instruction(&I::I32Load8S(MemArg {
            align: 0,
            ..argument
        })),
        Primitive::I16 => body.instruction(&I::I32Load16S(MemArg {
            align: 1,
            ..argument
        })),
        Primitive::U16 => body.instruction(&I::I32Load16U(MemArg {
            align: 1,
            ..argument
        })),
        Primitive::I32 | Primitive::U32 | Primitive::Char => {
            body.instruction(&I::I32Load(MemArg {
                align: 2,
                ..argument
            }))
        }
        Primitive::I64 | Primitive::U64 => body.instruction(&I::I64Load(MemArg {
            align: 3,
            ..argument
        })),
        Primitive::F32 => body.instruction(&I::F32Load(MemArg {
            align: 2,
            ..argument
        })),
        Primitive::F64 => body.instruction(&I::F64Load(MemArg {
            align: 3,
            ..argument
        })),
        Primitive::Unit => unreachable!(),
    };
}

fn memarg(offset: u32) -> MemArg {
    MemArg {
        offset: u64::from(offset),
        align: 0,
        target: wasm_encoder::MemArgTarget::Memory(0),
        ordering: None,
    }
}
