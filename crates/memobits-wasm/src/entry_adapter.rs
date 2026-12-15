//! Entry and library outcome layout planning and metadata encoding.
use super::*;

pub(super) struct EntryAdapter {
    pub(super) address: u32,
    pub(super) size: u32,
    pub(super) metadata: Vec<u8>,
    pub(super) static_layout: StaticLayout,
}

pub(super) fn component_outcome_has_string_error(program: &Program, ty: &Type) -> bool {
    let Type::Enum(id) = ty else {
        return false;
    };
    let Some(definition) = program.types.get(id.0 as usize) else {
        return false;
    };
    if definition.entry_outcome != Some(memobits_ir::EntryOutcome::Result) {
        return false;
    }
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return false;
    };
    let Some(error_ty) = variants.get(1).and_then(|variant| variant.payload.first()) else {
        return false;
    };
    let Type::Struct(error_id) = error_ty else {
        return false;
    };
    matches!(
        program.types.get(error_id.0 as usize).map(|definition| &definition.kind),
        Some(TypeDefKind::Struct { fields })
            if fields
                .iter()
                .any(|field| type_has_string_storage(&program.types, &field.ty))
    )
}

fn outcome_field_scalar(types: &[TypeDef], ty: &Type) -> Option<entry_abi::Scalar> {
    use entry_abi::Scalar;
    if let Type::List(element) = ty {
        return outcome_field_scalar(types, element)?.as_list();
    }
    if let Type::Enum(id) = ty {
        let TypeDefKind::Enum { variants } = &types.get(id.0 as usize)?.kind else {
            return None;
        };
        if variants.is_empty() {
            return None;
        }
        let has_payload = variants.iter().any(|variant| !variant.payload.is_empty());
        if has_payload && outcome_enum_cases(types, ty).is_none() {
            return None;
        }
        return Some(match (has_payload, variants.len()) {
            (false, 0..=256) => Scalar::Enum8,
            (false, 257..=65_536) => Scalar::Enum16,
            (false, _) => Scalar::Enum32,
            (true, 0..=256) => Scalar::Variant8,
            (true, 257..=65_536) => Scalar::Variant16,
            (true, _) => Scalar::Variant32,
        });
    }
    let Type::Primitive(primitive) = ty else {
        return (*ty == Type::String).then_some(Scalar::String);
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

fn outcome_enum_cases(types: &[TypeDef], ty: &Type) -> Option<String> {
    let Type::Enum(id) = ty else { return None };
    let TypeDefKind::Enum { variants } = &types.get(id.0 as usize)?.kind else {
        return None;
    };
    if variants.is_empty() {
        return None;
    }
    let mut shared_payload = None;
    let mut has_payload = false;
    let mut cases = Vec::with_capacity(variants.len());
    for variant in variants {
        let descriptor = match variant.payload.as_slice() {
            [] => variant.name.clone(),
            [Type::Primitive(primitive)] if *primitive != Primitive::Unit => {
                let scalar = primitive_outcome_scalar(*primitive)?;
                if shared_payload.is_some_and(|known| known != scalar) {
                    return None;
                }
                shared_payload = Some(scalar);
                has_payload = true;
                format!("{}:{}", variant.name, scalar as u8)
            }
            _ => return None,
        };
        cases.push(descriptor);
    }
    has_payload.then(|| cases.join("|")).or_else(|| {
        Some(
            cases
                .iter()
                .map(|case| case.split(':').next().unwrap())
                .collect::<Vec<_>>()
                .join("|"),
        )
    })
}

fn primitive_outcome_scalar(primitive: Primitive) -> Option<entry_abi::Scalar> {
    use entry_abi::Scalar;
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

fn canonical_outcome_field_layout(types: &[TypeDef], ty: &Type) -> Result<(u32, u32), String> {
    match ty {
        Type::String => Ok((8, 4)),
        Type::List(element) if outcome_field_scalar(types, element).is_some() => Ok((8, 4)),
        Type::Enum(_) if outcome_field_scalar(types, ty).is_some() => {
            let scalar = outcome_field_scalar(types, ty).unwrap();
            if scalar.is_payload_enum() {
                let cases =
                    outcome_enum_cases(types, ty).ok_or("invalid payload enum Error field")?;
                let variant = scalar
                    .variant_layout(&cases)
                    .ok_or("invalid payload enum Error layout")?;
                Ok((variant.canonical_size, variant.canonical_align))
            } else {
                Ok((scalar.width(), scalar.align()))
            }
        }
        Type::Primitive(primitive) if *primitive != Primitive::Unit => storage_layout(*primitive),
        Type::Struct(id) => {
            let TypeDefKind::Struct { fields } = &types
                .get(id.0 as usize)
                .ok_or("Error field type ID is out of range")?
                .kind
            else {
                return Err("nested Error record is not a struct".into());
            };
            let mut size = 0u32;
            let mut align = 1u32;
            for field in fields {
                let (field_size, field_align) = canonical_outcome_field_layout(types, &field.ty)?;
                size = align_up(size, field_align)
                    .and_then(|offset| offset.checked_add(field_size))
                    .ok_or("canonical Error record layout overflow")?;
                align = align.max(field_align);
            }
            Ok((
                align_up(size, align).ok_or("canonical Error record layout overflow")?,
                align,
            ))
        }
        Type::Array { element, len } if *len != 0 => {
            let (element_size, element_align) = canonical_outcome_field_layout(types, element)?;
            Ok((
                element_size
                    .checked_mul(*len)
                    .ok_or("canonical Error array layout overflow")?,
                element_align,
            ))
        }
        _ => Err(
            "Error records support primitive, String, nested records, or fixed arrays of them only"
                .into(),
        ),
    }
}

fn append_canonical_outcome_leaves(
    types: &[TypeDef],
    ty: &Type,
    base: u32,
    path: &str,
    output: &mut Vec<(String, entry_abi::Scalar, u32, Option<String>)>,
) -> Result<(u32, u32), String> {
    if let Some(scalar) = outcome_field_scalar(types, ty) {
        let cases = outcome_enum_cases(types, ty);
        output.push((path.to_owned(), scalar, base, cases.clone()));
        if scalar.is_payload_enum() {
            let layout = scalar
                .variant_layout(cases.as_deref().ok_or("missing payload enum Error cases")?)
                .ok_or("invalid payload enum Error layout")?;
            return Ok((layout.canonical_size, layout.canonical_align));
        }
        return Ok((scalar.canonical_width(), scalar.align()));
    }
    if let Type::Array { element, len } = ty {
        if *len == 0 {
            return Err("Error record arrays must have a non-zero length".into());
        }
        let (element_size, element_align) = canonical_outcome_field_layout(types, element)?;
        let total_size = element_size
            .checked_mul(*len)
            .ok_or("canonical Error array layout overflow")?;
        for index in 0..*len {
            let path = format!("{path}.{index}");
            append_canonical_outcome_leaves(
                types,
                element,
                base.checked_add(
                    index
                        .checked_mul(element_size)
                        .ok_or("canonical Error array offset overflow")?,
                )
                .ok_or("canonical Error array offset overflow")?,
                &path,
                output,
            )?;
        }
        return Ok((total_size, element_align));
    }
    let Type::Struct(id) = ty else {
        return Err(
            "Error records support primitive, String, nested records, or fixed arrays of them only"
                .into(),
        );
    };
    let TypeDefKind::Struct { fields } = &types
        .get(id.0 as usize)
        .ok_or("Error field type ID is out of range")?
        .kind
    else {
        return Err("nested Error record is not a struct".into());
    };
    let mut offset = 0u32;
    let mut align = 1u32;
    for field in fields {
        let (field_size, field_align) = canonical_outcome_field_layout(types, &field.ty)?;
        offset = align_up(offset, field_align).ok_or("canonical Error record layout overflow")?;
        let field_path = format!("{path}.{}", field.name);
        append_canonical_outcome_leaves(
            types,
            &field.ty,
            base.checked_add(offset)
                .ok_or("canonical Error field offset overflow")?,
            &field_path,
            output,
        )?;
        offset = offset
            .checked_add(field_size)
            .ok_or("canonical Error record layout overflow")?;
        align = align.max(field_align);
    }
    Ok((
        align_up(offset, align).ok_or("canonical Error record layout overflow")?,
        align,
    ))
}

fn append_source_outcome_leaves(
    types: &[TypeDef],
    layouts: &[StructLayout],
    ty: &Type,
    base: u32,
    path: &str,
    output: &mut Vec<(String, entry_abi::Scalar, u32, Option<String>)>,
) -> Result<(), String> {
    if let Some(scalar) = outcome_field_scalar(types, ty) {
        output.push((path.to_owned(), scalar, base, outcome_enum_cases(types, ty)));
        return Ok(());
    }
    if let Type::Array { element, len } = ty {
        if *len == 0 {
            return Err("Error record arrays must have a non-zero length".into());
        }
        let (element_size, _) = layout::aggregate_layout(layouts, element)?;
        for index in 0..*len {
            let path = format!("{path}.{index}");
            append_source_outcome_leaves(
                types,
                layouts,
                element,
                base.checked_add(
                    index
                        .checked_mul(element_size)
                        .ok_or("source Error array offset overflow")?,
                )
                .ok_or("source Error array offset overflow")?,
                &path,
                output,
            )?;
        }
        return Ok(());
    }
    let Type::Struct(id) = ty else {
        return Err(
            "Error records support primitive, String, nested records, or fixed arrays of them only"
                .into(),
        );
    };
    let TypeDefKind::Struct { fields } = &types
        .get(id.0 as usize)
        .ok_or("Error field type ID is out of range")?
        .kind
    else {
        return Err("nested Error record is not a struct".into());
    };
    let layout = layouts
        .get(id.0 as usize)
        .ok_or("nested Error record layout is missing")?;
    if fields.len() != layout.offsets.len() {
        return Err("nested Error record layout does not match its fields".into());
    }
    for (field, offset) in fields.iter().zip(&layout.offsets) {
        let field_path = format!("{path}.{}", field.name);
        append_source_outcome_leaves(
            types,
            layouts,
            &field.ty,
            base.checked_add(*offset)
                .ok_or("source Error field offset overflow")?,
            &field_path,
            output,
        )?;
    }
    Ok(())
}

pub(super) struct LibraryAdapter {
    pub(super) alias: String,
    pub(super) function: FunctionId,
    pub(super) adapter: EntryAdapter,
}

pub(super) fn outcome_entry(
    program: &Program,
    function: &Function,
    layouts: &[StructLayout],
    mut static_layout: StaticLayout,
    application: bool,
) -> Result<Option<EntryAdapter>, String> {
    if function.signature.borrowed_result_source.is_some() {
        // The Component String adapter copies this view into caller-owned WIT
        // storage before returning, so the internal borrowed view is never
        // exposed across the ABI boundary.
        return Ok(None);
    }
    let Type::Enum(id) = function.signature.result.as_ref() else {
        return Ok(None);
    };
    let definition = &program.types[id.0 as usize];
    let Some(outcome) = definition.entry_outcome else {
        return Ok(None);
    };

    if application && !function.signature.parameters.is_empty() {
        return Err(
            "`T?`, `(i32?)?`, `T ! E` and `T ?! E` application entries must take no parameters"
                .into(),
        );
    }
    if function.signature.parameters.iter().any(|param| {
        param.access != memobits_ir::Access::Owned
            || !matches!(param.ty, Type::Primitive(primitive) if primitive != Primitive::Unit)
    }) {
        return Err("library outcome exports may take only owned scalar parameters".into());
    }
    let boundary = if application {
        "application entry"
    } else {
        "library export"
    };

    let TypeDefKind::Enum { variants } = &definition.kind else {
        unreachable!("validated outcome definition");
    };
    let scalar = |kind: &Primitive| match kind {
        Primitive::Bool => Some(entry_abi::Scalar::Bool),
        Primitive::I8 => Some(entry_abi::Scalar::I8),
        Primitive::I16 => Some(entry_abi::Scalar::I16),
        Primitive::I32 => Some(entry_abi::Scalar::I32),
        Primitive::I64 => Some(entry_abi::Scalar::I64),
        Primitive::U8 => Some(entry_abi::Scalar::U8),
        Primitive::U16 => Some(entry_abi::Scalar::U16),
        Primitive::U32 => Some(entry_abi::Scalar::U32),
        Primitive::U64 => Some(entry_abi::Scalar::U64),
        Primitive::F32 => Some(entry_abi::Scalar::F32),
        Primitive::F64 => Some(entry_abi::Scalar::F64),
        Primitive::Char => Some(entry_abi::Scalar::Char),
        Primitive::Unit => Some(entry_abi::Scalar::Unit),
    };
    if outcome == memobits_ir::EntryOutcome::Option {
        let layout = &layouts[id.0 as usize];
        let payload_offset =
            layout.enum_layout.as_ref().expect("laid out enum").variants[0].offsets[0];
        let size = layout.size;
        let (success, family, inner_offset) = match variants[0].payload.as_slice() {
            [Type::Primitive(kind)] => (
                scalar(kind).ok_or_else(|| format!("{boundary} option requires a primitive payload (bool, char, integer, or float)"))?,
                entry_abi::Family::Option,
                0,
            ),
            [Type::Enum(_)] if !application => {
                return Err("nested options are not supported in library exports".into());
            }
            [Type::Enum(inner)] => {
                let mut current = *inner;
                let mut depth = 2u32;
                let mut leaf_offset = payload_offset;
                let inner_scalar = loop {
                    let definition = &program.types[current.0 as usize];
                    let TypeDefKind::Enum {
                        variants: option_variants,
                    } = &definition.kind
                    else {
                        return Err("nested application entry options require scalar payloads".into());
                    };
                    let [some, none] = option_variants.as_slice() else {
                        return Err("nested application entry options require standard Some/None variants".into());
                    };
                    if definition.entry_outcome != Some(memobits_ir::EntryOutcome::Option)
                        || definition.error_ancestry.is_some()
                        || [some.name.as_str(), none.name.as_str()]
                            != memobits_ir::EntryOutcome::Option.variants()
                        || !none.payload.is_empty()
                    {
                        return Err("nested application entry options require standard scalar options".into());
                    }
                    leaf_offset += layouts[current.0 as usize]
                        .enum_layout
                        .as_ref()
                        .expect("laid out nested option")
                        .variants[0]
                        .offsets[0];
                    match some.payload.as_slice() {
                        [Type::Primitive(kind)] if *kind != Primitive::Unit => {
                            break scalar(kind).expect("non-Unit primitive has a scalar ABI");
                        }
                        [Type::Enum(next)] if depth < entry_abi::MAX_NESTED_OPTION_DEPTH => {
                            current = *next;
                            depth += 1;
                        }
                        [Type::Enum(_)] => {
                            return Err(format!(
                                "nested application options support at most {} levels",
                                entry_abi::MAX_NESTED_OPTION_DEPTH
                            ));
                        }
                        _ => {
                            return Err("nested application entry options require scalar payloads".into());
                        }
                    }
                };
                if !application {
                    return Err("nested options are not supported in library exports".into());
                }
                (
                    inner_scalar,
                    entry_abi::Family::NestedOption,
                    leaf_offset - payload_offset,
                )
            }
            _ => {
                let extra = if application { " or exactly `(T?)?` for a scalar `T`" } else { "" };
                return Err(format!("{boundary} option requires a primitive payload{extra}"));
            }
        };
        let metadata = entry_abi::Metadata {
            family,
            success,
            payload_offset: payload_offset
                .try_into()
                .map_err(|_| "invalid entry payload offset")?,
            inner_offset: inner_offset
                .try_into()
                .map_err(|_| "invalid nested entry option payload offset")?,
            size,
            error_id: 0,
            error_name: "",
            error_fields: "",
        }
        .encode()
        .ok_or_else(|| format!("{boundary} option does not fit the metadata format"))?;
        let address = static_layout
            .reserve_aligned(size, entry_abi::RESULT_ALIGNMENT)
            .map_err(|error| match error {
                LayoutError::AddressOverflow => {
                    format!("{boundary} result exceeds the 32-bit memory")
                }
                LayoutError::PageLimit => {
                    format!("{boundary} result exceeds the supported memory size")
                }
            })?;
        return Ok(Some(EntryAdapter {
            address,
            size,
            metadata,
            static_layout,
        }));
    }
    // `T ! E` carries a primitive; `T ?! E` carries an optional primitive.
    let (success, inner_offset, family) = match variants[0].payload.as_slice() {
        [] => (Some(entry_abi::Scalar::Unit), 0, entry_abi::Family::Result),
        [Type::Struct(unit)] if matches!(&program.types[unit.0 as usize].kind, TypeDefKind::Struct { fields } if fields.is_empty()) => {
            (Some(entry_abi::Scalar::Unit), 0, entry_abi::Family::Result)
        }
        [Type::Primitive(kind)] => (scalar(kind), 0, entry_abi::Family::Result),
        [Type::Enum(option)] => {
            let definition = &program.types[option.0 as usize];
            let optional = match &definition.kind {
                TypeDefKind::Enum { variants } => match variants.as_slice() {
                    [some, none]
                        if definition.entry_outcome == Some(memobits_ir::EntryOutcome::Option)
                            && [some.name.as_str(), none.name.as_str()]
                                == memobits_ir::EntryOutcome::Option.variants()
                            && none.payload.is_empty()
                            && definition.error_ancestry.is_none() =>
                    {
                        match some.payload.as_slice() {
                            [Type::Primitive(kind)] => scalar(kind),
                            _ => None,
                        }
                    }
                    _ => None,
                },
                TypeDefKind::Struct { .. } => None,
            };
            let option_layout = layouts[option.0 as usize]
                .enum_layout
                .as_ref()
                .expect("laid out enum");
            (
                optional,
                option_layout.variants[0]
                    .offsets
                    .first()
                    .copied()
                    .unwrap_or(0),
                entry_abi::Family::OptionalResult,
            )
        }
        _ => (None, 0, entry_abi::Family::Result),
    };
    let success = success.ok_or_else(|| {
        format!("{boundary} outcomes require a Unit or primitive success payload (bool, char, integer, or float), or an optional primitive for `T ?! E`")
    })?;
    let failure_variant = outcome.variants().len() - 1;
    let [Type::Struct(error)] = variants[failure_variant].payload.as_slice() else {
        unreachable!("validated outcome error payload");
    };
    let error_def = &program.types[error.0 as usize];
    let error_layout = &layouts[error.0 as usize];
    let TypeDefKind::Struct {
        fields: error_fields,
    } = &error_def.kind
    else {
        unreachable!("validated error struct");
    };
    let path = &error_def.path;
    let error_name = if error_def.error_ancestry == Some(ErrorAncestry::Root) {
        path.name.clone()
    } else {
        format!(
            "{}::{}::{}",
            path.package,
            path.module.join("::"),
            path.name
        )
    };

    let layout = &layouts[id.0 as usize];
    let variants = &layout.enum_layout.as_ref().expect("laid out enum").variants;
    let payload_offset = variants[0]
        .offsets
        .first()
        .copied()
        .unwrap_or(variants[failure_variant].offsets[0]);
    if success != entry_abi::Scalar::Unit {
        debug_assert_eq!(payload_offset, variants[failure_variant].offsets[0]);
    }
    debug_assert_eq!(error_layout.offsets[0], entry_abi::ERROR_ID_BYTES);
    let mut size = layout.size;
    let mut source_leaves = Vec::new();
    let mut canonical_leaves = Vec::new();
    let mut canonical_field_offset = 0u32;
    for (field, source_offset) in error_fields.iter().zip(&error_layout.offsets) {
        append_source_outcome_leaves(
            &program.types,
            layouts,
            &field.ty,
            *source_offset,
            &field.name,
            &mut source_leaves,
        )?;
        let (field_size, align) = canonical_outcome_field_layout(&program.types, &field.ty)?;
        canonical_field_offset = canonical_field_offset
            .checked_add(align - 1)
            .ok_or("error field layout overflow")?
            / align
            * align;
        append_canonical_outcome_leaves(
            &program.types,
            &field.ty,
            canonical_field_offset,
            &field.name,
            &mut canonical_leaves,
        )?;
        canonical_field_offset = canonical_field_offset
            .checked_add(field_size)
            .ok_or("error field layout overflow")?;
    }
    if source_leaves.len() != canonical_leaves.len()
        || source_leaves
            .iter()
            .zip(&canonical_leaves)
            .any(|(source, canonical)| {
                source.0 != canonical.0 || source.1 != canonical.1 || source.3 != canonical.3
            })
    {
        return Err("source and canonical Error field shapes do not match".into());
    }
    let error_field_schema = source_leaves
        .iter()
        .zip(&canonical_leaves)
        .map(|(source, canonical)| {
            format!(
                "{},{},{},{}{}",
                source.0,
                source.1 as u8,
                source.2,
                canonical.2,
                source
                    .3
                    .as_ref()
                    .map(|cases| format!(",{}", cases.replace(',', "")))
                    .unwrap_or_default()
            )
        })
        .collect::<Vec<_>>()
        .join(";");
    if !error_field_schema.is_empty() {
        let fields = entry_abi::parse_error_fields(&error_field_schema)
            .ok_or("invalid generated Error field metadata")?;
        let error_align = fields
            .iter()
            .map(|field| field.source_align())
            .fold(success.align(), u32::max);
        let canonical_error_size = fields
            .iter()
            .map(|field| field.canonical_offset + field.canonical_width())
            .max()
            .unwrap_or(0);
        let canonical_result_size = align_up(
            payload_offset
                .checked_add(canonical_error_size.max(success.width()))
                .ok_or("canonical outcome layout overflow")?,
            error_align,
        )
        .ok_or("canonical outcome layout overflow")?;
        let cleanup_base = size.max(canonical_result_size);
        let string_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar == entry_abi::Scalar::String)
            .count() as u32)
            .checked_mul(4)
            .ok_or("outcome cleanup layout overflow")?;
        let list_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar.list_element().is_some())
            .count() as u32)
            .checked_mul(4)
            .ok_or("outcome cleanup layout overflow")?;
        let list_string_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar == entry_abi::Scalar::ListString)
            .count() as u32)
            .checked_mul(4)
            .ok_or("outcome cleanup layout overflow")?;
        let recursive_list_cleanup_bytes = (fields
            .iter()
            .filter(|field| field.scalar.list_depth() > 1)
            .count() as u32)
            .checked_mul(8)
            .ok_or("outcome cleanup layout overflow")?;
        size = align_up(
            cleanup_base
                .checked_add(string_cleanup_bytes)
                .and_then(|size| size.checked_add(list_cleanup_bytes))
                .and_then(|size| size.checked_add(list_string_cleanup_bytes))
                .and_then(|size| size.checked_add(recursive_list_cleanup_bytes))
                .ok_or("outcome cleanup layout overflow")?,
            error_align,
        )
        .ok_or("outcome cleanup layout overflow")?;
    }
    let metadata = entry_abi::Metadata {
        family,
        success,
        payload_offset: payload_offset
            .try_into()
            .map_err(|_| "invalid entry payload offset")?,
        inner_offset: inner_offset
            .try_into()
            .map_err(|_| "invalid entry optional payload offset")?,
        size,
        error_id: error_layout.error_identity.expect("laid out Error"),
        error_name: &error_name,
        error_fields: &error_field_schema,
    }
    .encode()
    .ok_or_else(|| format!("{boundary} outcome does not fit the metadata format"))?;
    // Keep the return cell outside the guest stack so the configured stack
    // budget still belongs entirely to guest calls.
    let address = static_layout
        .reserve_aligned(size, entry_abi::RESULT_ALIGNMENT)
        .map_err(|error| match error {
            LayoutError::AddressOverflow => format!("{boundary} result exceeds the 32-bit memory"),
            LayoutError::PageLimit => {
                format!("{boundary} result exceeds the supported memory size")
            }
        })?;
    Ok(Some(EntryAdapter {
        address,
        size,
        metadata,
        static_layout,
    }))
}
