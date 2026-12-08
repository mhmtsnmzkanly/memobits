//! Scalar, direct String and primitive-list Components with bounded WIT host imports.

mod list_adapter;
mod outcome;
mod record_adapter;
mod string_adapter;
mod variant_adapter;
use memobits_diagnostics::Span;
use memobits_ir::{Access, FunctionId, Primitive, Program, Type, TypeDefKind, TypeId};
use memobits_resolve::Resolution;
use std::collections::{BTreeMap, HashMap};
use wasm_encoder::{
    ComponentBuilder, ComponentExportKind, ComponentTypeRef, ComponentValType, ExportKind,
    InstanceType, ModuleArg, PrimitiveValType,
};

pub struct ComponentError {
    pub message: String,
    pub spans: Vec<Span>,
}

impl From<String> for ComponentError {
    fn from(message: String) -> Self {
        Self {
            message,
            spans: Vec::new(),
        }
    }
}

fn at(message: String, span: Span) -> ComponentError {
    ComponentError {
        message,
        spans: vec![span],
    }
}

fn scalar(ty: &Type, unit_result: bool) -> Result<Option<PrimitiveValType>, String> {
    if *ty == Type::String {
        return Ok(Some(PrimitiveValType::String));
    }
    let Type::Primitive(ty) = ty else {
        return Err("component signatures support only scalar or Unit results".into());
    };
    Ok(Some(match ty {
        Primitive::Unit if unit_result => return Ok(None),
        Primitive::Unit => return Err("component parameters cannot use Unit".into()),
        Primitive::Bool => PrimitiveValType::Bool,
        Primitive::Char => PrimitiveValType::Char,
        Primitive::I8 => PrimitiveValType::S8,
        Primitive::I16 => PrimitiveValType::S16,
        Primitive::I32 => PrimitiveValType::S32,
        Primitive::I64 => PrimitiveValType::S64,
        Primitive::U8 => PrimitiveValType::U8,
        Primitive::U16 => PrimitiveValType::U16,
        Primitive::U32 => PrimitiveValType::U32,
        Primitive::U64 => PrimitiveValType::U64,
        Primitive::F32 => PrimitiveValType::F32,
        Primitive::F64 => PrimitiveValType::F64,
    }))
}

fn outcome_error_type(program: &Program, result: &Type) -> Option<TypeId> {
    let Type::Enum(id) = result else { return None };
    let definition = program.types.get(id.0 as usize)?;
    if definition.entry_outcome != Some(memobits_ir::EntryOutcome::Result) {
        return None;
    }
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return None;
    };
    let [Type::Struct(error)] = variants.get(1)?.payload.as_slice() else {
        return None;
    };
    Some(*error)
}

fn component_value_type(
    ty: &Type,
    component: &mut ComponentBuilder,
    program: &Program,
    resolution: &Resolution,
    records: &mut HashMap<TypeId, u32>,
) -> Result<ComponentValType, String> {
    if let Some(depth) = borrowed_string_option_depth(program, ty) {
        let mut value = ComponentValType::Primitive(PrimitiveValType::String);
        for _ in 0..depth {
            let (option_type, definition) = component.type_defined(None);
            definition.option(value);
            value = ComponentValType::Type(option_type);
        }
        return Ok(value);
    }
    if let Type::Struct(id) = ty {
        if let Some(known) = records.get(id) {
            return Ok(ComponentValType::Type(*known));
        }
        if !record_adapter::is_public(ty, program, resolution) {
            return Err(
                "Component record types and all their fields must be public, non-generic structs"
                    .into(),
            );
        }
        let record = record_adapter::record_with_resolution(ty, program, resolution)?;
        let mut fields = Vec::with_capacity(record.fields.len());
        let mut names = HashMap::new();
        for field in &record.fields {
            let name = wit_name(&field.name)?;
            if names.insert(name.clone(), ()).is_some() {
                return Err(format!(
                    "record fields normalize to duplicate Component name '{name}'"
                ));
            }
            let field_ty =
                component_value_type(&field.ty, component, program, resolution, records)?;
            fields.push((name, field_ty));
        }
        let component_name = wit_name(&record.name)?;
        let type_instance_name = nominal_type_instance_name(*id, program)?;
        let (component_type, definition) = component.type_defined(Some(&component_name));
        definition.record(fields.iter().map(|(name, ty)| (name.as_str(), *ty)));
        let type_instance = component.instantiate_exports(
            None,
            [(
                component_name.as_str(),
                ComponentExportKind::Type,
                component_type,
            )],
        );
        component.export(
            type_instance_name.as_str(),
            ComponentExportKind::Instance,
            type_instance,
            None,
        );
        let component_type = component.alias_export(
            type_instance,
            component_name.as_str(),
            ComponentExportKind::Type,
        );
        records.insert(*id, component_type);
        return Ok(ComponentValType::Type(component_type));
    }
    if let Type::Enum(id) = ty {
        if let Some(known) = records.get(id) {
            return Ok(ComponentValType::Type(*known));
        }
        let enumeration = variant_adapter::enumeration(ty, program, resolution)?;
        let component_name = wit_name(&enumeration.name)?;
        let mut variants = Vec::with_capacity(enumeration.variants.len());
        let mut names = HashMap::new();
        for variant in &enumeration.variants {
            let name = wit_name(&variant.name)?;
            if names.insert(name.clone(), ()).is_some() {
                return Err(format!(
                    "enum cases normalize to duplicate Component name '{name}'"
                ));
            }
            let payload = if variant.string_payload {
                Some(ComponentValType::Primitive(PrimitiveValType::String))
            } else if let Some(list_ty) = variant.list_type.as_ref() {
                Some(component_value_type(
                    list_ty, component, program, resolution, records,
                )?)
            } else if let Some(record_ty) = variant.record_type.as_ref() {
                Some(component_value_type(
                    record_ty, component, program, resolution, records,
                )?)
            } else if let Some(depth) = variant.borrowed_option_depth {
                let mut value = ComponentValType::Primitive(PrimitiveValType::String);
                for _ in 0..depth {
                    let (option_type, definition) = component.type_defined(None);
                    definition.option(value);
                    value = ComponentValType::Type(option_type);
                }
                Some(value)
            } else {
                variant
                    .payload
                    .map(|primitive| {
                        scalar(&Type::Primitive(primitive), false)
                            .map(|ty| ty.map(ComponentValType::Primitive))
                    })
                    .transpose()?
                    .flatten()
            };
            variants.push((name, payload));
        }
        let (component_type, definition) = component.type_defined(Some(&component_name));
        if variants.iter().all(|(_, payload)| payload.is_none()) {
            definition.enum_type(variants.iter().map(|(name, _)| name.as_str()));
        } else {
            definition.variant(
                variants
                    .iter()
                    .map(|(name, payload)| (name.as_str(), *payload)),
            );
        }
        let type_instance_name = nominal_type_instance_name(*id, program)?;
        let type_instance = component.instantiate_exports(
            None,
            [(
                component_name.as_str(),
                ComponentExportKind::Type,
                component_type,
            )],
        );
        component.export(
            type_instance_name.as_str(),
            ComponentExportKind::Instance,
            type_instance,
            None,
        );
        let component_type = component.alias_export(
            type_instance,
            component_name.as_str(),
            ComponentExportKind::Type,
        );
        records.insert(*id, component_type);
        return Ok(ComponentValType::Type(component_type));
    }
    if let Type::List(element) = ty {
        let element = if matches!(element.as_ref(), Type::List(_)) {
            component_value_type(element, component, program, resolution, records)?
        } else {
            ComponentValType::Primitive(
                scalar(element, false)?.ok_or("Component lists cannot contain Unit")?,
            )
        };
        let (list, definition) = component.type_defined(None);
        definition.list(element);
        return Ok(ComponentValType::Type(list));
    }
    if let Type::Array { element, len } = ty {
        let element = component_value_type(element, component, program, resolution, records)?;
        let (array, definition) = component.type_defined(None);
        definition.tuple(std::iter::repeat_n(element, *len as usize));
        return Ok(ComponentValType::Type(array));
    }
    scalar(ty, false)?
        .map(ComponentValType::Primitive)
        .ok_or_else(|| "Unit is not a Component value type".into())
}

fn is_borrowed_string_option(program: &Program, ty: &Type) -> bool {
    borrowed_string_option_depth(program, ty).is_some()
}

pub(super) fn borrowed_string_option_depth(program: &Program, ty: &Type) -> Option<u32> {
    let Type::Enum(id) = ty else { return None };
    let definition = program.types.get(id.0 as usize)?;
    if definition.error_ancestry.is_some() {
        return None;
    }
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return None;
    };
    let [some, none] = variants.as_slice() else {
        return None;
    };
    if some.name != "Some" || none.name != "None" || !none.payload.is_empty() {
        return None;
    }
    let [payload] = some.payload.as_slice() else {
        return None;
    };
    match payload {
        Type::Reference {
            access: Access::Borrow,
            inner,
        } if **inner == Type::String => Some(1),
        Type::Enum(_) => borrowed_string_option_depth(program, payload).map(|depth| depth + 1),
        _ => None,
    }
}

fn has_wit_string_element(ty: &Type) -> bool {
    matches!(ty, Type::List(element) if **element == Type::String || matches!(element.as_ref(), Type::List(inner) if **inner == Type::String))
}

fn wit_name(name: &str) -> Result<String, String> {
    if !name.is_ascii() {
        return Err(format!("component identifier '{name}' must be ASCII"));
    }
    let chars: Vec<char> = name.chars().collect();
    let mut result = String::new();
    for (i, &ch) in chars.iter().enumerate() {
        if ch == '_' || ch == '-' {
            if !result.is_empty() && !result.ends_with('-') {
                result.push('-');
            }
            continue;
        }
        if !ch.is_ascii_alphanumeric() {
            return Err(format!("invalid component identifier '{name}'"));
        }
        let prev = i.checked_sub(1).and_then(|j| chars.get(j)).copied();
        let next = chars.get(i + 1).copied();
        let boundary = ch.is_ascii_uppercase()
            && (prev.is_some_and(|p| p.is_ascii_lowercase() || p.is_ascii_digit())
                || (prev.is_some_and(|p| p.is_ascii_uppercase())
                    && next.is_some_and(|n| n.is_ascii_lowercase())));
        if boundary && !result.is_empty() && !result.ends_with('-') {
            result.push('-');
        }
        result.push(ch.to_ascii_lowercase());
    }
    while result.ends_with('-') {
        result.pop();
    }
    if result
        .split('-')
        .any(|part| !part.starts_with(|c: char| c.is_ascii_lowercase()))
    {
        return Err(format!("invalid component identifier '{name}'"));
    }
    Ok(result)
}

fn nominal_type_instance_name(id: TypeId, program: &Program) -> Result<String, String> {
    let definition = program
        .types
        .get(id.0 as usize)
        .ok_or("Component nominal type ID is out of range")?;
    let mut parts = definition
        .path
        .module
        .iter()
        .map(|part| wit_name(part))
        .collect::<Result<Vec<_>, _>>()?;
    parts.push(wit_name(&definition.path.name)?);
    Ok(format!("{}-types", parts.join("-")))
}

pub fn encode(
    core: &[u8],
    program: &Program,
    resolution: &Resolution,
    exports: &BTreeMap<String, FunctionId>,
    library: bool,
) -> Result<(Vec<u8>, usize), ComponentError> {
    // Decode the section once, then select each outcome by its source alias.
    // A library with no outcome exports may omit the section entirely.
    let library_metadata = if library {
        match memobits_runtime::custom_section(core, memobits_entry_abi::LIBRARY_SECTION) {
            Some(data) => {
                memobits_entry_abi::LibraryMetadata::decode_all(data).ok_or_else(|| {
                    ComponentError::from("invalid library outcome metadata".to_owned())
                })?
            }
            None => Vec::new(),
        }
    } else {
        Vec::new()
    };
    let mut console_imports = std::collections::BTreeSet::new();
    for payload in wasmparser::Parser::new(0).parse_all(core) {
        if let wasmparser::Payload::ImportSection(imports) = payload.map_err(|e| e.to_string())? {
            for import in imports.into_imports() {
                let import = import.map_err(|e| e.to_string())?;
                if import.module != "memobits:console"
                    || !matches!(import.name, "write_i32" | "read_scalar" | "write_scalar")
                    || !matches!(import.ty, wasmparser::TypeRef::Func(_))
                    || !console_imports.insert(import.name.to_owned())
                {
                    return Err(String::from("unsupported component host import").into());
                }
            }
        }
    }
    let mut seen = HashMap::new();
    let mut items = Vec::new();
    for (alias, id) in exports {
        let function = &program.functions[id.0 as usize];
        let name = wit_name(alias).map_err(|message| at(message, function.span))?;
        if let Some((other, span)) = seen.insert(name.clone(), (alias, function.span)) {
            return Err(ComponentError {
                message: format!(
                    "component exports '{other}' and '{alias}' both normalize to '{name}'"
                ),
                spans: vec![span, function.span],
            });
        }
        if !library
            && !function.signature.parameters.is_empty()
            && function.signature.borrowed_result_source.is_none()
        {
            return Err(at(
                "component application entry must have no parameters".into(),
                function.span,
            ));
        }
        // Wasmtime's canonical ABI implementation limits flat function
        // parameters to 16 values. Indirect parameter lowering is not yet
        // available in the component adapter.
        if function.signature.parameters.len() > 16 {
            return Err(at(
                "component signatures support at most 16 scalar parameters (canonical ABI limit)"
                    .into(),
                function.span,
            ));
        }
        let flat_parameters = function
            .signature
            .parameters
            .iter()
            .map(|parameter| {
                if parameter.ty == Type::String || matches!(parameter.ty, Type::List(_)) {
                    2
                } else if let Type::Struct(_) | Type::Array { .. } = parameter.ty {
                    if matches!(parameter.ty, Type::Array { .. }) {
                        record_adapter::record_with_resolution(&parameter.ty, program, resolution)
                    } else {
                        record_adapter::record(&parameter.ty, program)
                    }
                    .map(|record| record.flat_count as usize)
                    .unwrap_or(1)
                } else if let Type::Enum(_) = parameter.ty {
                    variant_adapter::enumeration(&parameter.ty, program, resolution)
                        .map(|enumeration| {
                            if enumeration.record_payload {
                                1 + enumeration.record_layout.as_ref().unwrap().flat_count as usize
                            } else {
                                1 + usize::from(enumeration.payload_type.is_some())
                                    + usize::from(
                                        enumeration.string_payload || enumeration.list_payload,
                                    )
                            }
                        })
                        .unwrap_or(1)
                } else {
                    1
                }
            })
            .sum::<usize>();
        if flat_parameters > 16 {
            return Err(at(
                "component signatures support at most 16 flattened canonical ABI parameters".into(),
                function.span,
            ));
        }
        let mut params = Vec::new();
        let mut names = HashMap::new();
        for (i, param) in function.signature.parameters.iter().enumerate() {
            let borrowed_result_source = function.signature.borrowed_result_source == Some(i);
            if param.access != Access::Owned
                && !(borrowed_result_source && param.ty == Type::String)
            {
                return Err(at(
                    "component parameters cannot use borrow or share".into(),
                    function.span,
                ));
            }
            let local = &function.locals[function.parameter_locals[i].0 as usize];
            let name = wit_name(&local.name).map_err(|message| at(message, local.span))?;
            if let Some((other, span)) = names.insert(name.clone(), (&local.name, local.span)) {
                return Err(ComponentError {
                    message: format!(
                        "parameters '{other}' and '{}' both normalize to '{name}'",
                        local.name
                    ),
                    spans: vec![span, local.span],
                });
            }
            if matches!(param.ty, Type::List(_)) && !list_adapter::supports_list(&param.ty) {
                return Err(at(
                    "Component lists currently support primitive or String elements only".into(),
                    local.span,
                ));
            }
            if matches!(param.ty, Type::Struct(_)) {
                if !record_adapter::is_public(&param.ty, program, resolution) {
                    return Err(at("Component record types and all their fields must be public, non-generic structs".into(), local.span));
                }
                record_adapter::record_with_resolution(&param.ty, program, resolution)
                    .map_err(|message| at(message, local.span))?;
            } else if matches!(param.ty, Type::Array { .. }) {
                record_adapter::record_with_resolution(&param.ty, program, resolution)
                    .map_err(|message| at(message, local.span))?;
            } else if matches!(param.ty, Type::Enum(_)) {
                variant_adapter::enumeration(&param.ty, program, resolution)
                    .map_err(|message| at(message, local.span))?;
            } else if !matches!(param.ty, Type::List(_)) {
                scalar(&param.ty, false).map_err(|message| at(message, local.span))?;
            }
            params.push((name, param.ty.clone()));
        }
        let has_string = function
            .signature
            .parameters
            .iter()
            .any(|parameter| parameter.ty == Type::String)
            || *function.signature.result == Type::String
            || function.signature.borrowed_result_source.is_some();
        let has_list = function
            .signature
            .parameters
            .iter()
            .any(|parameter| matches!(parameter.ty, Type::List(_)))
            || matches!(function.signature.result.as_ref(), Type::List(_));
        let has_record = function
            .signature
            .parameters
            .iter()
            .any(|parameter| record_adapter::supports(&parameter.ty))
            || record_adapter::supports(&function.signature.result);
        let has_variant =
            function.signature.parameters.iter().any(|parameter| {
                variant_adapter::is_nominal_enum(&parameter.ty, program, resolution)
            }) || variant_adapter::is_nominal_enum(&function.signature.result, program, resolution);
        if has_record && has_variant {
            return Err(at(
                "Component records and enums cannot yet be combined in one signature".into(),
                function.span,
            ));
        }
        if has_variant {
            for ty in function
                .signature
                .parameters
                .iter()
                .map(|parameter| &parameter.ty)
                .chain(std::iter::once(function.signature.result.as_ref()))
            {
                if variant_adapter::supports(ty) {
                    variant_adapter::enumeration(ty, program, resolution)
                        .map_err(|message| at(message, function.span))?;
                }
            }
        }
        if has_record {
            let borrowed_record_result = function.signature.borrowed_result_source.is_some()
                && matches!(
                    function.signature.result.as_ref(),
                    Type::Struct(_) | Type::Array { .. }
                );
            if has_list || (has_string && !borrowed_record_result) {
                return Err(at(
                    "Component records cannot yet be combined with String or List values".into(),
                    function.span,
                ));
            }
            for ty in function
                .signature
                .parameters
                .iter()
                .map(|parameter| &parameter.ty)
                .chain(std::iter::once(function.signature.result.as_ref()))
            {
                if record_adapter::supports(ty) {
                    if matches!(ty, Type::Struct(_))
                        && !record_adapter::is_public(ty, program, resolution)
                    {
                        return Err(at("Component record types and all their fields must be public, non-generic structs".into(), function.span));
                    }
                    record_adapter::record_with_resolution(ty, program, resolution)
                        .map_err(|message| at(message, function.span))?;
                }
            }
        }
        if has_string && has_list {
            return Err(at(
                "Component signatures cannot yet combine String and List values".into(),
                function.span,
            ));
        }
        let has_owned_boundary = has_string || has_list || has_record || has_variant;
        if let Some(error) = outcome_error_type(program, &function.signature.result) {
            let error_type = Type::Struct(error);
            let definition = &program.types[error.0 as usize];
            if definition.error_ancestry != Some(memobits_ir::ErrorAncestry::Root)
                && !record_adapter::is_public(&error_type, program, resolution)
            {
                return Err(at(
                    "Component outcome Error types and all their fields must be public".into(),
                    function.span,
                ));
            }
        }
        let outcome = if has_owned_boundary {
            if !matches!(
                function.signature.result.as_ref(),
                Type::String
                    | Type::List(_)
                    | Type::Struct(_)
                    | Type::Array { .. }
                    | Type::Enum(_)
                    | Type::Primitive(Primitive::Unit)
                    | Type::Primitive(_)
            ) {
                return Err(at(
                    "Component adapters currently support direct scalar, String or primitive List results"
                        .into(),
                    function.span,
                ));
            }
            if matches!(function.signature.result.as_ref(), Type::List(_))
                && !list_adapter::supports_list(&function.signature.result)
            {
                return Err(at(
                    "Component lists currently support primitive or String elements only".into(),
                    function.span,
                ));
            }
            None
        } else if library {
            outcome::prepare_library(
                core,
                &library_metadata,
                program,
                alias,
                &function.signature.parameters,
                &function.signature.result,
            )
            .map_err(|message| at(message, function.span))?
        } else {
            outcome::prepare(
                core,
                program,
                &function.signature.parameters,
                &function.signature.result,
            )
            .map_err(|message| at(message, function.span))?
        };
        if outcome.is_none()
            && !matches!(
                function.signature.result.as_ref(),
                Type::List(_) | Type::Struct(_) | Type::Array { .. }
            )
            && !is_borrowed_string_option(program, &function.signature.result)
            && !(has_variant && matches!(function.signature.result.as_ref(), Type::Enum(_)))
        {
            scalar(&function.signature.result, true)
                .map_err(|message| at(message, function.span))?;
        }
        items.push((
            alias,
            name,
            params,
            outcome,
            function.signature.result.as_ref(),
        ));
    }
    if library {
        let expected: std::collections::BTreeSet<_> = items
            .iter()
            .filter(|item| item.3.is_some())
            .map(|item| item.0.as_str())
            .collect();
        let recorded: std::collections::BTreeSet<_> =
            library_metadata.iter().map(|record| record.alias).collect();
        if expected != recorded {
            return Err(ComponentError::from(
                "library outcome metadata does not match exported outcome functions".to_owned(),
            ));
        }
    }
    let needs_error_type = items
        .iter()
        .any(|item| item.3.as_ref().is_some_and(|adapter| !adapter.standalone));
    if needs_error_type {
        if let Some(item) = items.iter().find(|item| item.1 == "types") {
            return Err(at(
                "component export 'types' collides with the required outcome types interface"
                    .into(),
                program.functions[exports[item.0].0 as usize].span,
            ));
        }
    }
    let mut component = ComponentBuilder::default();
    if library {
        // Outcome metadata is selected by the canonical WIT export name. This
        // keeps multiple library exports with different result types distinct.
        for item in &items {
            if let Some(adapter) = item.3.as_ref() {
                let mut data = b"library-v1\0".to_vec();
                data.extend(item.1.as_bytes());
                data.push(0);
                data.extend(outcome::marker_tag(adapter));
                component.custom_section(&wasm_encoder::CustomSection {
                    name: "memobits.component.outcome".into(),
                    data: data.into(),
                });
            }
        }
    } else if let Some(adapter) = items.iter().find_map(|item| item.3.as_ref()) {
        component.custom_section(&wasm_encoder::CustomSection {
            name: "memobits.component.outcome".into(),
            data: outcome::marker_tag(adapter).into(),
        });
    }
    let module = component.core_module_raw(None, core);
    let instance = if !console_imports.is_empty() {
        let mut interface = InstanceType::new();
        let mut core_host_exports = Vec::new();
        for (function_index, import) in (0u32..).zip(&console_imports) {
            match import.as_str() {
                "write_i32" => {
                    interface
                        .ty()
                        .function()
                        .params([("value", PrimitiveValType::S32)])
                        .result(None);
                    interface.export("write-i32", ComponentTypeRef::Func(function_index));
                    core_host_exports.push(("write_i32", function_index, import));
                }
                "read_scalar" => {
                    interface
                        .ty()
                        .function()
                        .params([] as [(&str, ComponentValType); 0])
                        .result(Some(ComponentValType::Primitive(PrimitiveValType::U32)));
                    interface.export("read-scalar", ComponentTypeRef::Func(function_index));
                    core_host_exports.push(("read_scalar", function_index, import));
                }
                "write_scalar" => {
                    interface
                        .ty()
                        .function()
                        .params([("value", PrimitiveValType::U32)])
                        .result(None);
                    interface.export("write-scalar", ComponentTypeRef::Func(function_index));
                    core_host_exports.push(("write_scalar", function_index, import));
                }
                _ => unreachable!("console imports were validated above"),
            }
        }
        let interface_type = component.type_instance(None, &interface);
        let host = component.import(
            "memobits:console/console",
            ComponentTypeRef::Instance(interface_type),
        );
        let mut lowered_exports = Vec::new();
        for (core_name, _, wit_name) in core_host_exports {
            let wit_name = match wit_name.as_str() {
                "write_i32" => "write-i32",
                "read_scalar" => "read-scalar",
                "write_scalar" => "write-scalar",
                _ => unreachable!(),
            };
            let function = component.alias_export(host, wit_name, ComponentExportKind::Func);
            let lowered = component.lower_func(None, function, []);
            lowered_exports.push((core_name, ExportKind::Func, lowered));
        }
        let core_host = component.core_instantiate_exports(None, lowered_exports);
        component.core_instantiate(
            None,
            module,
            [("memobits:console", ModuleArg::Instance(core_host))],
        )
    } else {
        component.core_instantiate(None, module, [])
    };
    let mut nominal_types = HashMap::new();
    let mut error_type_shapes: HashMap<String, ErrorTypeShape> = HashMap::new();
    if needs_error_type {
        let mut type_exports = Vec::new();
        for item in &items {
            let Some(adapter) = item.3.as_ref().filter(|adapter| !adapter.standalone) else {
                continue;
            };
            let error_id = outcome_error_type(program, item.4).ok_or_else(|| {
                ComponentError::from("component outcome Error type is missing".to_owned())
            })?;
            let TypeDefKind::Struct { fields } = &program.types[error_id.0 as usize].kind else {
                return Err(ComponentError::from(
                    "component outcome Error identity is not a struct".to_owned(),
                ));
            };
            let mut shape = Vec::with_capacity(fields.len());
            for field in fields {
                let name = wit_name(&field.name).map_err(ComponentError::from)?;
                if shape.iter().any(|(previous, _)| previous == &name) {
                    return Err(ComponentError::from(format!(
                        "Error fields normalize to duplicate Component name '{name}'"
                    )));
                }
                let field_type = component_value_type(
                    &field.ty,
                    &mut component,
                    program,
                    resolution,
                    &mut nominal_types,
                )
                .map_err(ComponentError::from)?;
                shape.push((name, field_type));
            }
            if let Some((previous_name, previous_shape, _)) =
                error_type_shapes.get(&adapter.error_wit_name)
            {
                if previous_name != &adapter.error_type_name || previous_shape != &shape {
                    return Err(ComponentError::from(format!(
                        "different Error types normalize to the same Component name '{}'",
                        adapter.error_wit_name
                    )));
                }
                continue;
            }
            let (error_type, definition) = component.type_defined(None);
            definition.record(shape.iter().map(|(name, ty)| (name.as_str(), *ty)));
            error_type_shapes.insert(
                adapter.error_wit_name.clone(),
                (adapter.error_type_name.clone(), shape, error_type),
            );
            type_exports.push((
                adapter.error_wit_name.clone(),
                ComponentExportKind::Type,
                error_type,
            ));
        }
        let types = component.instantiate_exports(
            None,
            type_exports
                .iter()
                .map(|(name, kind, ty)| (name.as_str(), *kind, *ty)),
        );
        component.export("types", ComponentExportKind::Instance, types, None);
        for (name, _, _) in type_exports {
            let alias = component.alias_export(types, &name, ComponentExportKind::Type);
            if let Some((_, _, ty)) = error_type_shapes.get_mut(&name) {
                *ty = alias;
            }
        }
    }
    for (alias, name, params, outcome, result) in items {
        let core_func = component.core_alias_export(None, instance, alias, ExportKind::Func);
        let source_function = &program.functions[exports[alias].0 as usize];
        let has_string_boundary = source_function
            .signature
            .parameters
            .iter()
            .any(|parameter| parameter.ty == Type::String)
            || *source_function.signature.result == Type::String
            || source_function.signature.borrowed_result_source.is_some();
        let has_list_boundary = source_function
            .signature
            .parameters
            .iter()
            .any(|parameter| matches!(parameter.ty, Type::List(_)))
            || matches!(source_function.signature.result.as_ref(), Type::List(_));
        let has_record_boundary = source_function
            .signature
            .parameters
            .iter()
            .any(|parameter| record_adapter::supports(&parameter.ty))
            || record_adapter::supports(&source_function.signature.result);
        let has_variant_boundary = source_function
            .signature
            .parameters
            .iter()
            .any(|parameter| variant_adapter::is_nominal_enum(&parameter.ty, program, resolution))
            || (!is_borrowed_string_option(program, &source_function.signature.result)
                && variant_adapter::is_nominal_enum(
                    &source_function.signature.result,
                    program,
                    resolution,
                ));
        let (core_func, result, options) = if has_variant_boundary {
            let memory = component.core_alias_export(
                None,
                instance,
                memobits_entry_abi::MEMORY_EXPORT,
                ExportKind::Memory,
            );
            let release = component.core_alias_export(
                None,
                instance,
                "__memobits_component_release",
                ExportKind::Func,
            );
            let reserve = component.core_alias_export(
                None,
                instance,
                "__memobits_component_reserve",
                ExportKind::Func,
            );
            let imports = component.core_instantiate_exports(
                None,
                [
                    ("main", ExportKind::Func, core_func),
                    ("memory", ExportKind::Memory, memory),
                    ("release", ExportKind::Func, release),
                    ("reserve", ExportKind::Func, reserve),
                ],
            );
            let adapter_memory = wasm_encoder::MemoryType {
                minimum: 0,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            };
            let adapter =
                variant_adapter::encode(source_function, program, resolution, adapter_memory)
                    .map_err(|message| at(message, source_function.span))?;
            let shim = component.core_module_raw(None, &adapter.bytes);
            let shim_instance =
                component.core_instantiate(None, shim, [("inner", ModuleArg::Instance(imports))]);
            let shim_func =
                component.core_alias_export(None, shim_instance, "main", ExportKind::Func);
            let shim_memory =
                component.core_alias_export(None, shim_instance, "memory", ExportKind::Memory);
            let mut options = vec![wasm_encoder::CanonicalOption::Memory(shim_memory)];
            if adapter.realloc {
                let realloc = component.core_alias_export(
                    None,
                    shim_instance,
                    "cabi_realloc",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::Realloc(realloc));
            }
            if adapter.post_return {
                let post_return = component.core_alias_export(
                    None,
                    shim_instance,
                    "post-return",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::PostReturn(post_return));
            }
            let result = if matches!(result, Type::Enum(_)) {
                Some(
                    component_value_type(
                        result,
                        &mut component,
                        program,
                        resolution,
                        &mut nominal_types,
                    )
                    .map_err(ComponentError::from)?,
                )
            } else {
                scalar(result, true)
                    .map_err(ComponentError::from)?
                    .map(ComponentValType::Primitive)
            };
            (shim_func, result, options)
        } else if has_record_boundary {
            let memory = component.core_alias_export(
                None,
                instance,
                memobits_entry_abi::MEMORY_EXPORT,
                ExportKind::Memory,
            );
            let release = component.core_alias_export(
                None,
                instance,
                "__memobits_component_release",
                ExportKind::Func,
            );
            let reserve = component.core_alias_export(
                None,
                instance,
                "__memobits_component_reserve",
                ExportKind::Func,
            );
            let imports = component.core_instantiate_exports(
                None,
                [
                    ("main", ExportKind::Func, core_func),
                    ("memory", ExportKind::Memory, memory),
                    ("release", ExportKind::Func, release),
                    ("reserve", ExportKind::Func, reserve),
                ],
            );
            let adapter_memory = wasm_encoder::MemoryType {
                minimum: 0,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            };
            let adapter =
                record_adapter::encode(source_function, program, resolution, adapter_memory)
                    .map_err(|message| at(message, source_function.span))?;
            let shim = component.core_module_raw(None, &adapter.bytes);
            let shim_instance =
                component.core_instantiate(None, shim, [("inner", ModuleArg::Instance(imports))]);
            let shim_func =
                component.core_alias_export(None, shim_instance, "main", ExportKind::Func);
            let shim_memory =
                component.core_alias_export(None, shim_instance, "memory", ExportKind::Memory);
            let mut options = vec![wasm_encoder::CanonicalOption::Memory(shim_memory)];
            if adapter.realloc {
                let realloc = component.core_alias_export(
                    None,
                    shim_instance,
                    "cabi_realloc",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::Realloc(realloc));
            }
            if adapter.post_return {
                let post_return = component.core_alias_export(
                    None,
                    shim_instance,
                    "post-return",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::PostReturn(post_return));
            }
            let result = if matches!(result, Type::Struct(_) | Type::Array { .. }) {
                Some(
                    component_value_type(
                        result,
                        &mut component,
                        program,
                        resolution,
                        &mut nominal_types,
                    )
                    .map_err(ComponentError::from)?,
                )
            } else {
                scalar(result, true)
                    .map_err(ComponentError::from)?
                    .map(ComponentValType::Primitive)
            };
            (shim_func, result, options)
        } else if has_string_boundary {
            let memory = component.core_alias_export(
                None,
                instance,
                memobits_entry_abi::MEMORY_EXPORT,
                ExportKind::Memory,
            );
            let release = component.core_alias_export(
                None,
                instance,
                "__memobits_component_release",
                ExportKind::Func,
            );
            let reserve = component.core_alias_export(
                None,
                instance,
                "__memobits_component_reserve",
                ExportKind::Func,
            );
            let imports = component.core_instantiate_exports(
                None,
                [
                    ("main", ExportKind::Func, core_func),
                    ("memory", ExportKind::Memory, memory),
                    ("release", ExportKind::Func, release),
                    ("reserve", ExportKind::Func, reserve),
                ],
            );
            let adapter_memory = wasm_encoder::MemoryType {
                minimum: 0,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            };
            let adapter = string_adapter::encode(source_function, adapter_memory, &program.types)
                .map_err(|message| at(message, source_function.span))?;
            let shim = component.core_module_raw(None, &adapter.bytes);
            let shim_instance =
                component.core_instantiate(None, shim, [("inner", ModuleArg::Instance(imports))]);
            let shim_func =
                component.core_alias_export(None, shim_instance, "main", ExportKind::Func);
            let shim_memory =
                component.core_alias_export(None, shim_instance, "memory", ExportKind::Memory);
            let mut options = vec![
                wasm_encoder::CanonicalOption::UTF8,
                wasm_encoder::CanonicalOption::Memory(shim_memory),
            ];
            if adapter.has_string_parameter {
                let realloc = component.core_alias_export(
                    None,
                    shim_instance,
                    "cabi_realloc",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::Realloc(realloc));
            }
            if adapter.has_string_result {
                let post_return = component.core_alias_export(
                    None,
                    shim_instance,
                    "post-return",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::PostReturn(post_return));
            }
            (
                shim_func,
                if is_borrowed_string_option(program, result) {
                    Some(
                        component_value_type(
                            result,
                            &mut component,
                            program,
                            resolution,
                            &mut nominal_types,
                        )
                        .map_err(ComponentError::from)?,
                    )
                } else {
                    scalar(result, true)
                        .map_err(ComponentError::from)?
                        .map(ComponentValType::Primitive)
                },
                options,
            )
        } else if has_list_boundary {
            let memory = component.core_alias_export(
                None,
                instance,
                memobits_entry_abi::MEMORY_EXPORT,
                ExportKind::Memory,
            );
            let release = component.core_alias_export(
                None,
                instance,
                "__memobits_component_release",
                ExportKind::Func,
            );
            let reserve = component.core_alias_export(
                None,
                instance,
                "__memobits_component_reserve",
                ExportKind::Func,
            );
            let imports = component.core_instantiate_exports(
                None,
                [
                    ("main", ExportKind::Func, core_func),
                    ("memory", ExportKind::Memory, memory),
                    ("release", ExportKind::Func, release),
                    ("reserve", ExportKind::Func, reserve),
                ],
            );
            let adapter_memory = wasm_encoder::MemoryType {
                minimum: 0,
                maximum: None,
                memory64: false,
                shared: false,
                page_size_log2: None,
            };
            let adapter = list_adapter::encode(source_function, adapter_memory)
                .map_err(|message| at(message, source_function.span))?;
            let shim = component.core_module_raw(None, &adapter.bytes);
            let shim_instance =
                component.core_instantiate(None, shim, [("inner", ModuleArg::Instance(imports))]);
            let shim_func =
                component.core_alias_export(None, shim_instance, "main", ExportKind::Func);
            let shim_memory =
                component.core_alias_export(None, shim_instance, "memory", ExportKind::Memory);
            let has_string_elements = source_function
                .signature
                .parameters
                .iter()
                .any(|parameter| has_wit_string_element(&parameter.ty))
                || has_wit_string_element(&source_function.signature.result);
            let mut options = Vec::new();
            if has_string_elements {
                options.push(wasm_encoder::CanonicalOption::UTF8);
            }
            options.push(wasm_encoder::CanonicalOption::Memory(shim_memory));
            if adapter.has_list_parameter {
                let realloc = component.core_alias_export(
                    None,
                    shim_instance,
                    "cabi_realloc",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::Realloc(realloc));
            }
            if adapter.has_list_result {
                let post_return = component.core_alias_export(
                    None,
                    shim_instance,
                    "post-return",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::PostReturn(post_return));
            }
            (
                shim_func,
                if matches!(result, Type::List(_)) {
                    Some(
                        component_value_type(
                            result,
                            &mut component,
                            program,
                            resolution,
                            &mut nominal_types,
                        )
                        .map_err(ComponentError::from)?,
                    )
                } else {
                    scalar(result, true)
                        .map_err(ComponentError::from)?
                        .map(ComponentValType::Primitive)
                },
                options,
            )
        } else if let Some(adapter) = outcome {
            let memory = component.core_alias_export(
                None,
                instance,
                memobits_entry_abi::MEMORY_EXPORT,
                ExportKind::Memory,
            );
            let mut core_exports = vec![
                ("main", ExportKind::Func, core_func),
                ("memory", ExportKind::Memory, memory),
            ];
            if adapter.has_owned_fields {
                let release = component.core_alias_export(
                    None,
                    instance,
                    "__memobits_component_release",
                    ExportKind::Func,
                );
                core_exports.push(("release", ExportKind::Func, release));
            }
            if adapter.has_reserve_fields {
                let reserve = component.core_alias_export(
                    None,
                    instance,
                    "__memobits_component_reserve",
                    ExportKind::Func,
                );
                core_exports.push(("reserve", ExportKind::Func, reserve));
            }
            let imports = component.core_instantiate_exports(None, core_exports);
            let shim = component.core_module_raw(None, &adapter.module);
            let shim_instance =
                component.core_instantiate(None, shim, [("inner", ModuleArg::Instance(imports))]);
            let shim_func =
                component.core_alias_export(None, shim_instance, "main", ExportKind::Func);
            let mut options = vec![wasm_encoder::CanonicalOption::Memory(memory)];
            if adapter.has_string_fields || adapter.has_list_string_fields {
                options.push(wasm_encoder::CanonicalOption::UTF8);
            }
            if adapter.has_owned_fields {
                let post_return = component.core_alias_export(
                    None,
                    shim_instance,
                    "post-return",
                    ExportKind::Func,
                );
                options.push(wasm_encoder::CanonicalOption::PostReturn(post_return));
            }
            let result = if adapter.nested_option_depth > 1 {
                let mut nested = None;
                for _ in 0..adapter.nested_option_depth {
                    let (option, definition) = component.type_defined(None);
                    definition.option(nested.map_or_else(
                        || {
                            ComponentValType::Primitive(
                                adapter.success.expect("scalar nested option"),
                            )
                        },
                        ComponentValType::Type,
                    ));
                    nested = Some(option);
                }
                nested.expect("nested option has at least two levels")
            } else if adapter.standalone {
                let (option, definition) = component.type_defined(None);
                definition.option(ComponentValType::Primitive(
                    adapter.success.expect("scalar option"),
                ));
                option
            } else {
                let error = *error_type_shapes
                    .get(&adapter.error_wit_name)
                    .map(|(_, _, ty)| ty)
                    .expect("result adapter has a named Error type");
                let success = if adapter.optional {
                    let (option, definition) = component.type_defined(None);
                    definition.option(ComponentValType::Primitive(
                        adapter.success.expect("scalar optional outcome"),
                    ));
                    Some(ComponentValType::Type(option))
                } else {
                    adapter.success.map(ComponentValType::Primitive)
                };
                let (result, definition) = component.type_defined(None);
                definition.result(success, Some(ComponentValType::Type(error)));
                result
            };
            (shim_func, Some(ComponentValType::Type(result)), options)
        } else {
            (
                core_func,
                scalar(result, true)
                    .map_err(ComponentError::from)?
                    .map(ComponentValType::Primitive),
                Vec::new(),
            )
        };
        let params = params
            .iter()
            .map(|(name, ty)| {
                component_value_type(ty, &mut component, program, resolution, &mut nominal_types)
                    .map(|ty| (name.as_str(), ty))
                    .map_err(ComponentError::from)
            })
            .collect::<Result<Vec<_>, _>>()?;
        let (ty, mut func) = component.type_function(None);
        func.params(params.iter().map(|(name, ty)| (*name, *ty)))
            .result(result);
        let lifted = component.lift_func(None, core_func, ty, options);
        component.export(name.as_str(), ComponentExportKind::Func, lifted, None);
    }
    let bytes = component.finish();
    wasmparser::Validator::new()
        .validate_all(&bytes)
        .map_err(|e| ComponentError::from(format!("invalid generated component: {e}")))?;
    Ok((
        bytes,
        exports.len() + usize::from(needs_error_type) + nominal_types.len(),
    ))
}

/// Exported name, `(field, value type)` list and tag of one error record shape.
type ErrorTypeShape = (String, Vec<(String, ComponentValType)>, u32);
