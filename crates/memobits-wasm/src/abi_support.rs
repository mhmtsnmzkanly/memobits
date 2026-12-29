//! Component and package ABI type-support and offset-path queries.
use super::*;

pub(super) fn is_empty_struct(program: &Program, ty: &Type) -> bool {
    let Type::Struct(id) = ty else {
        return false;
    };
    matches!(
        program.types.get(id.0 as usize).map(|definition| &definition.kind),
        Some(memobits_ir::TypeDefKind::Struct { fields }) if fields.is_empty()
    )
}

pub(super) fn component_list_supported(ty: &Type) -> bool {
    const MAX_COMPONENT_LIST_DEPTH: usize = 16;
    fn primitive(ty: &Type) -> bool {
        matches!(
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
    fn supported_element(ty: &Type) -> bool {
        *ty == Type::String
            || primitive(ty)
            || matches!(ty, Type::List(inner) if supported_element(inner))
    }
    fn depth(ty: &Type) -> usize {
        let mut depth = 0;
        let mut current = ty;
        while let Type::List(element) = current {
            depth += 1;
            current = element;
        }
        depth
    }
    matches!(ty, Type::List(element) if supported_element(element)
        && depth(ty) <= MAX_COMPONENT_LIST_DEPTH
        && (depth(ty) <= 3
            || primitive(component_list_leaf(ty))
            || *component_list_leaf(ty) == Type::String))
}

pub(super) fn component_list_leaf(ty: &Type) -> &Type {
    let mut current = ty;
    while let Type::List(element) = current {
        current = element;
    }
    current
}

pub(super) fn component_array_supported(program: &Program, ty: &Type) -> bool {
    match ty {
        Type::Array { element, len } if *len > 0 => match element.as_ref() {
            Type::Primitive(primitive) => *primitive != Primitive::Unit,
            Type::String => true,
            Type::List(_) => component_list_supported(element),
            Type::Struct(_) => component_record_supported(program, element),
            Type::Enum(_) if program.borrowed_string_option_depth(element).is_some() => true,
            Type::Enum(_) => component_array_enum_supported(program, element),
            Type::Array { .. } => component_array_supported(program, element),
            _ => false,
        },
        _ => false,
    }
}

pub(super) fn component_array_enum_supported(program: &Program, ty: &Type) -> bool {
    if component_unit_enum_supported(program, ty) {
        return true;
    }
    let Type::Enum(id) = ty else {
        return false;
    };
    let Some(TypeDefKind::Enum { variants }) = program
        .types
        .get(id.0 as usize)
        .map(|definition| &definition.kind)
    else {
        return false;
    };
    component_enum_supported(program, ty)
        && variants.iter().all(|variant| {
            variant.payload.first().is_none_or(|payload| {
                matches!(payload, Type::Primitive(primitive) if *primitive != Primitive::Unit)
                    || *payload == Type::String
                    || matches!(payload, Type::List(_) if component_list_supported(payload))
                    || matches!(payload, Type::Struct(_) if component_record_supported(program, payload))
            })
        })
}

pub(super) fn component_unit_enum_supported(program: &Program, ty: &Type) -> bool {
    let Type::Enum(id) = ty else {
        return false;
    };
    matches!(
        program.types.get(id.0 as usize).map(|definition| &definition.kind),
        Some(TypeDefKind::Enum { variants }) if !variants.is_empty()
            && variants.iter().all(|variant| variant.payload.is_empty())
    )
}

pub(super) fn component_enum_supported(program: &Program, ty: &Type) -> bool {
    if program.borrowed_string_option_depth(ty).is_some() {
        return true;
    }
    let Type::Enum(id) = ty else {
        return false;
    };
    let Some(TypeDefKind::Enum { variants }) = program
        .types
        .get(id.0 as usize)
        .map(|definition| &definition.kind)
    else {
        return false;
    };
    if variants.is_empty() || variants.iter().any(|variant| variant.payload.len() > 1) {
        return false;
    }
    let mut flat_type = None;
    let mut payload_shape: Option<u8> = None;
    let mut list_payload_type: Option<&Type> = None;
    let mut record_payload_type: Option<&Type> = None;
    variants
        .iter()
        .all(|variant| match variant.payload.first() {
            None => true,
            Some(Type::String) => {
                if payload_shape.is_some_and(|previous| previous != 1) {
                    return false;
                }
                payload_shape = Some(1);
                true
            }
            Some(Type::Primitive(primitive)) if *primitive != Primitive::Unit => {
                if payload_shape.is_some_and(|previous| previous != 3) {
                    return false;
                }
                payload_shape = Some(3);
                let ty = abi::primitive_abi(*primitive)
                    .core
                    .expect("non-Unit payload");
                if flat_type.is_some_and(|previous| previous != ty) {
                    return false;
                }
                flat_type = Some(ty);
                true
            }
            Some(list_ty @ Type::List(_)) => {
                if !component_list_supported(list_ty)
                    || payload_shape.is_some_and(|previous| previous != 2)
                    || list_payload_type.is_some_and(|previous| previous != list_ty)
                {
                    return false;
                }
                payload_shape = Some(2);
                list_payload_type = Some(list_ty);
                if flat_type.is_some_and(|previous| previous != ValType::I32) {
                    return false;
                }
                flat_type = Some(ValType::I32);
                true
            }
            Some(borrow_ty @ Type::Enum(_))
                if program.borrowed_string_option_depth(borrow_ty).is_some() =>
            {
                if payload_shape.is_some_and(|previous| previous != 5) {
                    return false;
                }
                payload_shape = Some(5);
                true
            }
            Some(record_ty @ Type::Struct(_)) => {
                if payload_shape.is_some_and(|previous| previous != 4)
                    || record_payload_type.is_some_and(|previous| previous != record_ty)
                    || !component_record_supported(program, record_ty)
                {
                    return false;
                }
                payload_shape = Some(4);
                record_payload_type = Some(record_ty);
                true
            }
            Some(_) => false,
        })
}

pub(super) fn component_record_supported(program: &Program, ty: &Type) -> bool {
    let Type::Struct(id) = ty else { return false };
    let Some(TypeDefKind::Struct { fields }) = program
        .types
        .get(id.0 as usize)
        .map(|definition| &definition.kind)
    else {
        return false;
    };
    !fields.is_empty()
        && fields.iter().all(|field| match &field.ty {
            Type::Primitive(primitive) => *primitive != Primitive::Unit,
            Type::String => true,
            Type::List(_) => component_list_supported(&field.ty),
            Type::Struct(_) => component_record_supported(program, &field.ty),
            _ => false,
        })
}

// The package metadata codec requires source identifiers for every path
// component. Reject synthetic Core paths and monomorphized names at the
// export site, before they can appear in a package encoding diagnostic.
pub(super) fn package_path_supported(definition: &TypeDef) -> bool {
    fn identifier(value: &str) -> bool {
        let mut chars = value.chars();
        matches!(chars.next(), Some(ch) if ch.is_ascii_alphabetic() || ch == '_')
            && chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
    }
    identifier(&definition.path.name) && definition.path.module.iter().all(|part| identifier(part))
}

// The Core package bridge knows the stride and destructor of a nominal
// row. Keep this separate from canonical Component list lowering.
pub(super) fn package_list_supported(program: &Program, ty: &Type) -> bool {
    component_list_supported(ty) || abi::row_list(program, ty)
}

pub(super) fn package_record_error<'a>(
    program: &Program,
    types: impl IntoIterator<Item = &'a Type>,
    action: &str,
) -> String {
    let subject = if action == "take" {
        "structs or struct references"
    } else {
        "structs"
    };
    for ty in types {
        let Type::Struct(id) = ty else { continue };
        let Some(definition) = program.types.get(id.0 as usize) else {
            continue;
        };
        if !package_path_supported(definition) {
            continue;
        }
        if let TypeDefKind::Struct { fields } = &definition.kind {
            for field in fields {
                if program.borrowed_string_option_depth(&field.ty).is_none()
                    && !package_reference_supported(program, &field.ty)
                {
                    return format!(
                        "Wasm exported signatures cannot {action} {subject} with unsupported Core package field '{}.{}'",
                        definition.path.name, field.name
                    );
                }
            }
        }
    }
    format!(
        "Wasm exported signatures cannot {action} {subject} unsupported by the Core package ABI"
    )
}

// Core package export shapes share one traversal. Lists in enum payloads and
// array elements use canonical component lowering, while record fields also
// permit Core row lists. Keep this distinction at the edge that introduces it.
#[derive(Clone, Copy)]
enum PackageEdge {
    Reference,
    RecordField,
    EnumPayload,
    ArrayElement,
}

fn package_shape_supported(
    program: &Program,
    ty: &Type,
    edge: PackageEdge,
    active: &mut HashSet<memobits_ir::TypeId>,
) -> bool {
    match ty {
        Type::Primitive(primitive) => *primitive != Primitive::Unit,
        Type::String => true,
        Type::List(_) => match edge {
            PackageEdge::Reference | PackageEdge::RecordField => {
                package_list_supported(program, ty)
            }
            PackageEdge::EnumPayload | PackageEdge::ArrayElement => component_list_supported(ty),
        },
        Type::Array { element, len } => {
            *len > 0 && package_shape_supported(program, element, PackageEdge::ArrayElement, active)
        }
        Type::Enum(_)
            if matches!(edge, PackageEdge::RecordField | PackageEdge::ArrayElement)
                && program.borrowed_string_option_depth(ty).is_some() =>
        {
            true
        }
        Type::Struct(id) | Type::Enum(id) => {
            if !active.insert(*id) {
                return false;
            }
            let supported = program.types.get(id.0 as usize).is_some_and(|definition| {
                if !package_path_supported(definition) {
                    return false;
                }
                match (&definition.kind, ty) {
                    (TypeDefKind::Struct { fields }, Type::Struct(_)) => {
                        !fields.is_empty()
                            && fields.iter().all(|field| {
                                package_shape_supported(
                                    program,
                                    &field.ty,
                                    PackageEdge::RecordField,
                                    active,
                                )
                            })
                    }
                    (TypeDefKind::Enum { variants }, Type::Enum(_)) => {
                        !variants.is_empty()
                            && variants.iter().all(|variant| {
                                variant.payload.iter().all(|field| {
                                    package_shape_supported(
                                        program,
                                        field,
                                        PackageEdge::EnumPayload,
                                        active,
                                    )
                                })
                            })
                    }
                    _ => false,
                }
            });
            active.remove(id);
            supported
        }
        _ => false,
    }
}

pub(super) fn package_record_supported(program: &Program, ty: &Type) -> bool {
    matches!(ty, Type::Struct(_)) && package_reference_supported(program, ty)
}

pub(super) fn package_enum_supported(program: &Program, ty: &Type) -> bool {
    matches!(ty, Type::Enum(_)) && package_reference_supported(program, ty)
}

pub(super) fn package_array_supported(program: &Program, ty: &Type) -> bool {
    matches!(ty, Type::Array { .. }) && package_reference_supported(program, ty)
}

pub(super) fn package_reference_supported(program: &Program, ty: &Type) -> bool {
    package_shape_supported(program, ty, PackageEdge::Reference, &mut HashSet::new())
}

pub(super) fn scalar_option_offsets(
    layout: &FrameLayout,
    function: &Function,
    value: ValueId,
) -> Result<(u32, u32), String> {
    let cell = array_cell_of(layout, Slot::Value(value.0))?;
    let Type::Enum(type_id) = function.values[value.0 as usize] else {
        return Err("expected an Option output".into());
    };
    let payload = layout
        .structs
        .get(type_id.0 as usize)
        .and_then(|ty| ty.enum_layout.as_ref())
        .and_then(|ty| ty.variants.first())
        .and_then(|some| some.offsets.first())
        .ok_or("missing Option payload layout")?;
    Ok((
        cell.offset,
        cell.offset
            .checked_add(*payload)
            .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
    ))
}

pub(super) fn borrowed_string_option_paths(
    types: &[TypeDef],
    layout: &FrameLayout,
    ty: &Type,
) -> Result<Vec<StringOptionPath>, String> {
    fn visit(
        types: &[TypeDef],
        layout: &FrameLayout,
        ty: &Type,
        base: u32,
        active: &mut HashSet<u32>,
    ) -> Result<Vec<StringOptionPath>, String> {
        if let Type::Array { element, len } = ty {
            let (stride, _) = layout::aggregate_layout(&layout.structs, element)?;
            let mut paths = Vec::new();
            for index in 0..*len {
                let offset = index.checked_mul(stride).ok_or(STRUCT_LAYOUT_OVERFLOW)?;
                paths.extend(visit(
                    types,
                    layout,
                    element,
                    base.checked_add(offset).ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                    active,
                )?);
            }
            return Ok(paths);
        }
        if let Type::Enum(type_id) = ty {
            if memobits_ir::borrowed_string_option_depth_in(types, ty).is_none() {
                if !active.insert(type_id.0) {
                    return Err("borrowed result enum is recursive".into());
                }
                let definition = types
                    .get(type_id.0 as usize)
                    .ok_or("borrowed result enum type is out of range")?;
                let TypeDefKind::Enum { variants } = &definition.kind else {
                    return Err("borrowed result enum is not an enum".into());
                };
                let enum_layout = layout
                    .structs
                    .get(type_id.0 as usize)
                    .and_then(|ty| ty.enum_layout.as_ref())
                    .ok_or("borrowed result enum has no layout")?;
                let mut paths = Vec::new();
                for (variant_index, variant) in variants.iter().enumerate() {
                    let variant_layout = enum_layout
                        .variants
                        .get(variant_index)
                        .ok_or("borrowed result enum variant has no layout")?;
                    for (field_index, field_ty) in variant.payload.iter().enumerate() {
                        let mut field_paths = visit(
                            types,
                            layout,
                            field_ty,
                            base.checked_add(
                                *variant_layout
                                    .offsets
                                    .get(field_index)
                                    .ok_or("borrowed result enum field has no offset")?,
                            )
                            .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                            &mut active.clone(),
                        )?;
                        for path in &mut field_paths {
                            path.insert(0, (base, enum_layout.tag_size, variant_index as u32, 0));
                        }
                        paths.extend(field_paths);
                    }
                }
                active.remove(&type_id.0);
                return Ok(paths);
            }
        }
        if let Type::Struct(type_id) = ty {
            if !active.insert(type_id.0) {
                return Err("borrowed result aggregate is recursive".into());
            }
            let definition = types
                .get(type_id.0 as usize)
                .ok_or("borrowed result struct type is out of range")?;
            let TypeDefKind::Struct { fields } = &definition.kind else {
                return Err("borrowed result struct is not a record".into());
            };
            let record_layout = layout
                .structs
                .get(type_id.0 as usize)
                .ok_or("borrowed result struct has no layout")?;
            let mut paths = Vec::new();
            for (index, field) in fields.iter().enumerate() {
                let mut candidate_active = active.clone();
                paths.extend(visit(
                    types,
                    layout,
                    &field.ty,
                    base.checked_add(
                        *record_layout
                            .offsets
                            .get(index)
                            .ok_or("borrowed result struct field has no offset")?,
                    )
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                    &mut candidate_active,
                )?);
            }
            active.remove(&type_id.0);
            return Ok(paths);
        }
        let Some(depth) = memobits_ir::borrowed_string_option_depth_in(types, ty) else {
            return Ok(Vec::new());
        };
        let Type::Enum(type_id) = ty else {
            unreachable!()
        };
        if !active.insert(type_id.0) {
            return Err("borrowed result Option chain is recursive".into());
        }
        let definition = types
            .get(type_id.0 as usize)
            .ok_or("borrowed result Option type is out of range")?;
        let TypeDefKind::Enum { variants } = &definition.kind else {
            return Err("borrowed result Option is not an enum".into());
        };
        let [some, _none] = variants.as_slice() else {
            return Err("borrowed result Option must have Some and None variants".into());
        };
        let [payload] = some.payload.as_slice() else {
            return Err("borrowed result Some must have one payload".into());
        };
        let enum_layout = layout
            .structs
            .get(type_id.0 as usize)
            .and_then(|ty| ty.enum_layout.as_ref())
            .ok_or("borrowed result Option has no enum layout")?;
        let payload_offset = *enum_layout.variants[0]
            .offsets
            .first()
            .ok_or("borrowed result Option has no payload layout")?;
        let mut paths = if depth == 1 {
            vec![Vec::new()]
        } else {
            visit(
                types,
                layout,
                payload,
                base.checked_add(payload_offset)
                    .ok_or(STRUCT_LAYOUT_OVERFLOW)?,
                active,
            )?
        };
        active.remove(&type_id.0);
        for path in &mut paths {
            path.insert(0, (base, enum_layout.tag_size, 0, payload_offset));
        }
        Ok(paths)
    }

    let paths = visit(types, layout, ty, 0, &mut HashSet::new())?;
    if paths.is_empty() {
        return Err("borrowed result aggregate has no borrowed Option".into());
    }
    Ok(paths)
}

#[cfg(test)]
mod package_shape_tests {
    use super::*;

    fn fixture() -> Program {
        let parsed = memobits_syntax::parse(
            memobits_diagnostics::SourceId(0),
            "type Row { value: i32 } fn main() -> i32 { 0 }",
        );
        assert!(parsed.diagnostics.is_empty());
        memobits_analysis::lower_module(&parsed.module, "test", &["main".into()]).unwrap()
    }

    #[test]
    fn nested_shapes_and_cycles_are_checked_without_expanding_arrays() {
        let mut program = fixture();
        let id = program
            .types
            .iter()
            .position(|def| def.path.name == "Row")
            .unwrap();
        let row = Type::Struct(memobits_ir::TypeId(id as u32));
        assert!(package_record_supported(&program, &row));
        let array = Type::Array {
            element: Box::new(row.clone()),
            len: 1_000_000,
        };
        assert!(package_array_supported(&program, &array));
        let empty = Type::Array {
            element: Box::new(row.clone()),
            len: 0,
        };
        assert!(!package_array_supported(&program, &empty));
        let TypeDefKind::Struct { fields } = &mut program.types[id].kind else {
            panic!()
        };
        fields[0].ty = array;
        assert!(!package_record_supported(&program, &row));
    }

    #[test]
    fn component_list_depth_and_invalid_leaves_are_bounded() {
        let mut ty = Type::String;
        for _ in 0..16 {
            ty = Type::List(Box::new(ty));
        }
        assert!(component_list_supported(&ty));
        assert!(!component_list_supported(&Type::List(Box::new(ty))));
        assert!(!component_list_supported(&Type::List(Box::new(
            Type::Primitive(Primitive::Unit)
        ))));
    }
}
