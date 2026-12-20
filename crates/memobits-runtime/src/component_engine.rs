//! Wasmtime execution of components with explicitly enabled host imports.
use super::*;
use wasmtime::component::{
    types::{ComponentItem, Type},
    Component, Linker, Val,
};
use wasmtime::{Config, Engine, Store, Trap};

const DERIVED_ERROR_TAG: &[u8] = b"root-derived-error-v1\0";

fn derived_error_marker(tag: &[u8]) -> Option<(&str, &str)> {
    let value = tag.strip_prefix(DERIVED_ERROR_TAG)?;
    let split = value.iter().position(|byte| *byte == 0)?;
    let name = std::str::from_utf8(&value[..split]).ok()?;
    let fields = std::str::from_utf8(&value[split + 1..]).ok()?;
    (!name.is_empty()
        && memobits_entry_abi::parse_error_fields(fields).is_some_and(|fields| !fields.is_empty()))
    .then_some((name, fields))
}

fn nested_option_marker_depth(tag: &[u8]) -> Option<u8> {
    if tag == b"root-nested-option-v1" {
        return Some(2);
    }
    let depth = tag.strip_prefix(b"root-nested-option-v2\0")?;
    std::str::from_utf8(depth).ok()?.parse::<u8>().ok()
}

fn scalar_option_depth(ty: &Type) -> Option<u8> {
    match ty {
        Type::Option(inner) => scalar_option_depth(&inner.ty())?.checked_add(1),
        Type::Bool
        | Type::Char
        | Type::S8
        | Type::S16
        | Type::S32
        | Type::S64
        | Type::U8
        | Type::U16
        | Type::U32
        | Type::U64
        | Type::Float32
        | Type::Float64 => Some(0),
        _ => None,
    }
}

fn flatten_component_option(
    value: Val,
    depth: u8,
) -> Result<(u8, Option<entry::EntrySuccess>), RunError> {
    let mut current = value;
    let mut some_depth = 0;
    for _ in 0..depth {
        match current {
            Val::Option(None) => return Ok((some_depth, None)),
            Val::Option(Some(value)) => {
                some_depth += 1;
                current = *value;
            }
            _ => return Err(entry::invalid("invalid nested component option")),
        }
    }
    Ok((some_depth, Some(component_success(current)?)))
}

fn error_field_component_type(scalar: memobits_entry_abi::Scalar) -> Type {
    use memobits_entry_abi::Scalar;
    match scalar {
        Scalar::Bool => Type::Bool,
        Scalar::Char => Type::Char,
        Scalar::Enum8 | Scalar::Enum16 | Scalar::Enum32 => {
            unreachable!("unit-enum shapes carry their own case names")
        }
        Scalar::Variant8 | Scalar::Variant16 | Scalar::Variant32 => {
            unreachable!("payload-enum shapes carry their own case descriptors")
        }
        Scalar::I8 => Type::S8,
        Scalar::I16 => Type::S16,
        Scalar::I32 => Type::S32,
        Scalar::I64 => Type::S64,
        Scalar::U8 => Type::U8,
        Scalar::U16 => Type::U16,
        Scalar::U32 => Type::U32,
        Scalar::U64 => Type::U64,
        Scalar::F32 => Type::Float32,
        Scalar::F64 => Type::Float64,
        Scalar::Unit => unreachable!("Error fields cannot be Unit"),
        Scalar::String => Type::String,
        _ => unreachable!("List types are checked recursively"),
    }
}

fn error_record_matches(record: &wasmtime::component::types::Record, fields: &str) -> bool {
    let Some(fields) = memobits_entry_abi::parse_error_fields(fields) else {
        return false;
    };
    struct FieldShape {
        name: String,
        scalar: Option<memobits_entry_abi::Scalar>,
        enum_cases: Option<String>,
        children: Vec<FieldShape>,
    }
    fn insert(
        shapes: &mut Vec<FieldShape>,
        path: &[&str],
        scalar: memobits_entry_abi::Scalar,
        enum_cases: Option<&str>,
    ) -> bool {
        let Some((name, rest)) = path.split_first() else {
            return false;
        };
        let index = if let Some(index) = shapes.iter().position(|shape| shape.name == *name) {
            index
        } else {
            shapes.push(FieldShape {
                name: (*name).to_owned(),
                scalar: None,
                enum_cases: None,
                children: Vec::new(),
            });
            shapes.len() - 1
        };
        if rest.is_empty() {
            if shapes[index].scalar.is_some() || !shapes[index].children.is_empty() {
                return false;
            }
            shapes[index].scalar = Some(scalar);
            shapes[index].enum_cases = enum_cases.map(str::to_owned);
            true
        } else if shapes[index].scalar.is_some() {
            false
        } else {
            insert(&mut shapes[index].children, rest, scalar, enum_cases)
        }
    }
    fn matches_type(actual: &Type, expected: &FieldShape) -> bool {
        if let Some(scalar) = expected.scalar {
            if scalar.is_unit_enum() {
                let Type::Enum(actual) = actual else {
                    return false;
                };
                let Some(expected) = expected.enum_cases.as_deref() else {
                    return false;
                };
                let actual = actual.names().collect::<Vec<_>>();
                let expected = expected.split('|').map(wit_case_name).collect::<Vec<_>>();
                return actual
                    .iter()
                    .map(|name| name.to_string())
                    .collect::<Vec<_>>()
                    == expected;
            }
            if scalar.is_payload_enum() {
                let Type::Variant(actual) = actual else {
                    return false;
                };
                let Some(descriptor) = expected.enum_cases.as_deref() else {
                    return false;
                };
                let expected_cases = descriptor
                    .split('|')
                    .map(|case| {
                        let (name, payload) = case.split_once(':').unwrap_or((case, ""));
                        (
                            wit_case_name(name),
                            payload
                                .parse::<u8>()
                                .ok()
                                .and_then(memobits_entry_abi::Scalar::from_tag),
                        )
                    })
                    .collect::<Vec<_>>();
                let actual_cases = actual.cases().collect::<Vec<_>>();
                return actual_cases.len() == expected_cases.len()
                    && actual_cases
                        .iter()
                        .zip(expected_cases)
                        .all(|(actual, (name, scalar))| {
                            actual.name == name
                                && match (&actual.ty, scalar) {
                                    (None, None) => true,
                                    (Some(actual), Some(scalar)) => {
                                        *actual == error_field_component_type(scalar)
                                    }
                                    _ => false,
                                }
                        });
            }
            fn matches_scalar(actual: &Type, scalar: memobits_entry_abi::Scalar) -> bool {
                if let Some(element) = scalar.list_element() {
                    let Type::List(list) = actual else {
                        return false;
                    };
                    matches_scalar(&list.ty(), element)
                } else {
                    *actual == error_field_component_type(scalar)
                }
            }
            if scalar.list_depth() > 0 {
                return expected.children.is_empty() && matches_scalar(actual, scalar);
            }
            return expected.children.is_empty() && *actual == error_field_component_type(scalar);
        }
        if expected.children.is_empty() {
            return false;
        }
        let tuple = expected
            .children
            .iter()
            .enumerate()
            .all(|(index, child)| child.name == index.to_string());
        if tuple {
            let Type::Tuple(actual) = actual else {
                return false;
            };
            let actual = actual.types().collect::<Vec<_>>();
            actual.len() == expected.children.len()
                && actual
                    .iter()
                    .zip(&expected.children)
                    .all(|(actual, expected)| matches_type(actual, expected))
        } else {
            let Type::Record(actual) = actual else {
                return false;
            };
            matches_record(actual, &expected.children)
        }
    }
    fn matches_record(record: &wasmtime::component::types::Record, shapes: &[FieldShape]) -> bool {
        let actual = record.fields().collect::<Vec<_>>();
        actual.len() == shapes.len()
            && actual.iter().zip(shapes).all(|(actual, expected)| {
                actual.name == expected.name && matches_type(&actual.ty, expected)
            })
    }
    let mut shapes = Vec::new();
    for field in fields {
        if !insert(
            &mut shapes,
            &field.name.split('.').collect::<Vec<_>>(),
            field.scalar,
            field.enum_cases,
        ) {
            return false;
        }
    }
    matches_record(record, &shapes)
}

fn wit_case_name(name: &str) -> String {
    let chars = name.chars().collect::<Vec<_>>();
    let mut result = String::new();
    for (index, ch) in chars.iter().copied().enumerate() {
        if ch == '_' || ch == '-' {
            if !result.is_empty() && !result.ends_with('-') {
                result.push('-');
            }
            continue;
        }
        let previous = index.checked_sub(1).and_then(|i| chars.get(i)).copied();
        let next = chars.get(index + 1).copied();
        let boundary = ch.is_ascii_uppercase()
            && (previous.is_some_and(|p| p.is_ascii_lowercase() || p.is_ascii_digit())
                || (previous.is_some_and(|p| p.is_ascii_uppercase())
                    && next.is_some_and(|n| n.is_ascii_lowercase())));
        if boundary && !result.is_empty() && !result.ends_with('-') {
            result.push('-');
        }
        result.push(ch.to_ascii_lowercase());
    }
    while result.ends_with('-') {
        result.pop();
    }
    result
}

fn component_value_path<'a>(value: &'a Val, path: &str) -> Option<&'a Val> {
    let Some((name, rest)) = path.split_once('.') else {
        return match value {
            Val::Record(fields) => fields
                .iter()
                .find(|(field, _)| field == path)
                .map(|(_, value)| value),
            Val::Tuple(items) => items.get(path.parse::<usize>().ok()?),
            _ => None,
        };
    };
    let value = match value {
        Val::Record(fields) => &fields.iter().find(|(field, _)| field == name)?.1,
        Val::Tuple(items) => items.get(name.parse::<usize>().ok()?)?,
        _ => return None,
    };
    component_value_path(value, rest)
}

#[cfg(test)]
pub fn run(
    bytes: &[u8],
    export: &str,
    options: &RunOptions,
    capabilities: &[HostCapability],
) -> Result<RunValue, RunError> {
    run_with_host(
        bytes,
        export,
        options,
        &Host {
            capabilities: capabilities.to_vec(),
            ..Host::default()
        },
    )
}

pub fn run_with_host(
    bytes: &[u8],
    export: &str,
    options: &RunOptions,
    host: &Host,
) -> Result<RunValue, RunError> {
    let mut config = Config::new();
    config.consume_fuel(options.fuel.is_some());
    let engine = Engine::new(&config).map_err(|e| RunError::Instantiate(e.to_string()))?;
    let component =
        Component::new(&engine, bytes).map_err(|e| RunError::Validate(e.to_string()))?;
    let ty = component.component_type();
    let mut imports = Vec::new();
    for (name, item) in ty.imports(&engine) {
        imports.push((name, component_hosts::check(name, item, &engine, host)?));
    }
    let function = match ty.get_export(&engine, export) {
        Some(ComponentItem::ComponentFunc(ty)) => ty,
        _ => return Err(RunError::MissingExport(export.into())),
    };
    if function.params().len() != 0 {
        return Err(RunError::Signature(format!(
            "'{export}' takes parameters; this runner accepts no arguments"
        )));
    }
    let results: Vec<_> = function.results().collect();
    let scalar = |ty: &Type| {
        matches!(
            ty,
            Type::Bool
                | Type::S8
                | Type::S16
                | Type::S32
                | Type::S64
                | Type::U8
                | Type::U16
                | Type::U32
                | Type::U64
                | Type::Float32
                | Type::Float64
                | Type::Char
        )
    };
    let outcome_sections: Vec<_> =
        traps::custom_sections(bytes, "memobits.component.outcome").collect();
    let is_tag = |value: &[u8]| {
        value == b"root-error-v1"
            || value == b"root-optional-error-v1"
            || value == b"root-unit-error-v1"
            || value == b"root-option-v1"
            || nested_option_marker_depth(value).is_some()
            || derived_error_marker(value).is_some()
    };
    let mut selected_library_marker = false;
    let marker = if outcome_sections.is_empty() {
        None
    } else if outcome_sections.len() == 1 && is_tag(outcome_sections[0]) {
        // Compatibility with application components emitted before library
        // outcomes were keyed by their canonical WIT export name.
        Some(outcome_sections[0])
    } else if outcome_sections.iter().all(|section| is_tag(section)) {
        return Err(entry::invalid("duplicate component outcome metadata"));
    } else {
        let mut selected = None;
        let mut names = std::collections::HashSet::new();
        for section in &outcome_sections {
            let Some(rest) = section.strip_prefix(b"library-v1\0") else {
                return Err(entry::invalid(
                    "invalid or unsupported component outcome metadata",
                ));
            };
            let Some(split) = rest.iter().position(|byte| *byte == 0) else {
                return Err(entry::invalid("invalid component outcome metadata"));
            };
            let name = std::str::from_utf8(&rest[..split])
                .map_err(|_| entry::invalid("invalid component outcome export name"))?;
            let tag = &rest[split + 1..];
            if name.is_empty() || !is_tag(tag) {
                return Err(entry::invalid("invalid component outcome metadata"));
            }
            if !names.insert(name) {
                return Err(entry::invalid("duplicate component outcome metadata"));
            }
            if name == export {
                selected = Some(tag);
                selected_library_marker = true;
            }
        }
        selected
    };
    let optional_outcome = marker == Some(&b"root-optional-error-v1"[..]);
    let unit_outcome = marker == Some(&b"root-unit-error-v1"[..]);
    let derived_error = marker.and_then(derived_error_marker);
    let root_option = marker == Some(&b"root-option-v1"[..])
        && matches!(results.as_slice(), [Type::Option(option)] if scalar(&option.ty()));
    let root_nested_option_depth = marker.and_then(nested_option_marker_depth);
    let component_nested_option_depth = match results.as_slice() {
        [result] => scalar_option_depth(result),
        _ => None,
    };
    let root_nested_option = root_nested_option_depth
        .is_some_and(|depth| depth >= 2 && component_nested_option_depth == Some(depth));
    let root_outcome = match results.as_slice() {
        [Type::Result(result)] if marker.is_some() && marker != Some(&b"root-option-v1"[..]) => {
            (if unit_outcome {
                result.ok().is_none()
            } else if optional_outcome {
                matches!(result.ok(), Some(Type::Option(ref option)) if scalar(&option.ty()))
            } else {
                matches!(result.ok(), Some(ref ty) if scalar(ty))
            }) && match result.err() {
                Some(Type::Record(ref record)) if derived_error.is_some() => {
                    error_record_matches(record, derived_error.unwrap().1)
                }
                Some(Type::Record(ref record)) => {
                    record.fields().map(|f| (f.name, f.ty)).collect::<Vec<_>>()
                        == [("code", Type::U32)]
                }
                _ => false,
            }
        }
        _ => false,
    };
    if selected_library_marker
        && (root_nested_option_depth.is_some()
            || !((marker == Some(&b"root-error-v1"[..])
                || marker == Some(&b"root-optional-error-v1"[..])
                || marker == Some(&b"root-unit-error-v1"[..])
                || derived_error.is_some())
                && root_outcome
                || marker == Some(&b"root-option-v1"[..]) && root_option))
    {
        return Err(entry::invalid(
            "component outcome metadata does not match its selected export",
        ));
    }
    if marker == Some(&b"root-option-v1"[..]) && !root_option {
        return Err(entry::invalid(
            "component option metadata does not match its result",
        ));
    }
    if root_nested_option_depth.is_some() && !root_nested_option {
        return Err(entry::invalid(
            "component nested option metadata does not match its result",
        ));
    }
    if !root_outcome
        && !root_option
        && !root_nested_option
        && !matches!(
            results.as_slice(),
            [] | [Type::Bool
                | Type::Char
                | Type::S8
                | Type::S16
                | Type::S32
                | Type::S64
                | Type::U8
                | Type::U16
                | Type::U32
                | Type::U64
                | Type::Float32
                | Type::Float64]
                | [Type::String
                    | Type::Record(_)
                    | Type::Tuple(_)
                    | Type::List(_)
                    | Type::Variant(_)
                    | Type::Enum(_)]
        )
    {
        return Err(RunError::Signature(format!(
            "'{export}' has an unsupported component result"
        )));
    }
    let mut store = Store::new(&engine, ());
    if let Some(fuel) = options.fuel {
        store
            .set_fuel(fuel)
            .map_err(|e| RunError::Instantiate(e.to_string()))?;
    }
    let mut linker = Linker::new(&engine);
    let session = host.inputs.http_session();
    let line = std::sync::Arc::new(std::sync::Mutex::new(None));
    for (name, ops) in imports {
        let mut interface = linker
            .instance(name)
            .map_err(|e| RunError::Instantiate(e.to_string()))?;
        for binding in ops {
            let op = match binding {
                component_hosts::Binding::Builtin(op) => op,
                component_hosts::Binding::Callback(name, function) => {
                    interface
                        .func_new(&name, move |_, args, results| {
                            component_hosts::callback(function.as_ref(), args, results)
                        })
                        .map_err(|e| RunError::Instantiate(e.to_string()))?;
                    continue;
                }
            };
            let line = line.clone();
            let host = host.clone();
            let session = session.clone();
            interface
                .func_new(op.member, move |_, args, results| {
                    component_hosts::invoke(&host, session.as_ref(), &line, op, args, results)
                })
                .map_err(|e| RunError::Instantiate(e.to_string()))?;
        }
    }
    let instance = linker.instantiate(&mut store, &component).map_err(|e| {
        if e.downcast_ref::<Trap>() == Some(&Trap::OutOfFuel) {
            RunError::FuelExhausted
        } else {
            RunError::Instantiate(e.to_string())
        }
    })?;
    let func = instance
        .get_func(&mut store, export)
        .ok_or_else(|| RunError::MissingExport(export.into()))?;
    let mut result = results
        .iter()
        .map(|ty| match ty {
            Type::String => Val::String(String::new()),
            _ => Val::Bool(false),
        })
        .collect::<Vec<_>>();
    func.call(&mut store, &[], &mut result).map_err(|e| {
        if e.downcast_ref::<Trap>() == Some(&Trap::OutOfFuel) {
            RunError::FuelExhausted
        } else {
            component_trap(&e, bytes).unwrap_or_else(|| RunError::Trap(e.to_string()))
        }
    })?;
    func.post_return(&mut store).map_err(|e| {
        if e.downcast_ref::<Trap>() == Some(&Trap::OutOfFuel) {
            RunError::FuelExhausted
        } else {
            RunError::Trap(e.to_string())
        }
    })?;
    Ok(match result.into_iter().next() {
        None => RunValue::Unit,
        Some(Val::Bool(v)) => RunValue::I32(i32::from(v)),
        Some(Val::Char(v)) => RunValue::I32(v as i32),
        Some(Val::S8(v)) => RunValue::I32(v.into()),
        Some(Val::S16(v)) => RunValue::I32(v.into()),
        Some(Val::S32(v)) => RunValue::I32(v),
        Some(Val::U8(v)) => RunValue::I32(v.into()),
        Some(Val::U16(v)) => RunValue::I32(v.into()),
        Some(Val::U32(v)) => RunValue::I32(v as i32),
        Some(Val::S64(v)) => RunValue::I64(v),
        Some(Val::U64(v)) => RunValue::I64(v as i64),
        Some(Val::Float32(v)) => RunValue::F32(v),
        Some(Val::Float64(v)) => RunValue::F64(v),
        Some(Val::String(v)) => RunValue::String(v),
        Some(
            value @ (Val::Tuple(_)
            | Val::Record(_)
            | Val::List(_)
            | Val::Variant(_, _)
            | Val::Enum(_)),
        ) => {
            check_aggregate(&value, 0, &mut 65536)?;
            RunValue::Aggregate(component_success(value)?)
        }
        Some(Val::Option(value)) if root_option => {
            RunValue::Option(value.map(|v| component_success(*v)).transpose()?)
        }
        Some(value @ Val::Option(_)) if root_nested_option => {
            let depth = root_nested_option_depth.expect("validated nested option marker");
            let (some_depth, value) = flatten_component_option(value, depth)?;
            if depth == 2 {
                RunValue::NestedOption(match (some_depth, value) {
                    (0, None) => None,
                    (1, None) => Some(None),
                    (2, Some(value)) => Some(Some(value)),
                    _ => return Err(entry::invalid("invalid two-level component option")),
                })
            } else {
                RunValue::DeepOption { some_depth, value }
            }
        }
        Some(Val::Result(Ok(Some(value)))) if root_outcome => {
            let outcome = if optional_outcome {
                match *value {
                    Val::Option(Some(value)) => EntryOutcome::OkSome(component_success(*value)?),
                    Val::Option(None) => EntryOutcome::OkNone,
                    _ => return Err(entry::invalid("invalid component optional outcome success")),
                }
            } else {
                EntryOutcome::Ok(component_success(*value)?)
            };
            RunValue::Outcome(outcome)
        }
        Some(Val::Result(Ok(None))) if root_outcome && unit_outcome => {
            RunValue::Outcome(EntryOutcome::Ok(EntrySuccess::Unit))
        }
        Some(Val::Result(Err(Some(value)))) if root_outcome => {
            let Val::Record(fields) = *value else {
                return Err(entry::invalid("invalid component Error payload"));
            };
            let error_value = Val::Record(fields);
            let (type_name, expected_fields) = derived_error.unwrap_or(("Error", ""));
            let descriptions = if expected_fields.is_empty() {
                vec![memobits_entry_abi::ErrorField {
                    name: "code",
                    scalar: memobits_entry_abi::Scalar::U32,
                    source_offset: 4,
                    canonical_offset: 0,
                    enum_cases: None,
                }]
            } else {
                memobits_entry_abi::parse_error_fields(expected_fields)
                    .ok_or_else(|| entry::invalid("invalid component Error field metadata"))?
            };
            let mut code = None;
            let mut returned_fields = Vec::with_capacity(descriptions.len().saturating_sub(1));
            for description in descriptions {
                let value = component_value_path(&error_value, description.name)
                    .ok_or_else(|| entry::invalid("invalid component Error field path"))?;
                let value = if description.scalar.is_unit_enum() {
                    let Val::Enum(case) = value else {
                        return Err(entry::invalid("invalid component Error enum field"));
                    };
                    let cases = description
                        .enum_cases
                        .ok_or_else(|| entry::invalid("missing component Error enum cases"))?;
                    let source_case = cases
                        .split('|')
                        .find(|source| wit_case_name(source) == *case)
                        .ok_or_else(|| entry::invalid("unknown component Error enum case"))?;
                    EntrySuccess::Enum(source_case.to_owned())
                } else if description.scalar.is_payload_enum() {
                    let Val::Variant(case, payload) = value else {
                        return Err(entry::invalid("invalid component Error variant field"));
                    };
                    let cases = description
                        .enum_cases
                        .ok_or_else(|| entry::invalid("missing component Error variant cases"))?;
                    let source_case = cases
                        .split('|')
                        .find(|source| {
                            wit_case_name(source.split(':').next().unwrap_or(source)) == *case
                        })
                        .ok_or_else(|| entry::invalid("unknown component Error variant case"))?;
                    let (source_name, payload_scalar) = match source_case.split_once(':') {
                        Some((name, scalar)) => (
                            name,
                            Some(
                                memobits_entry_abi::Scalar::from_tag(scalar.parse().map_err(
                                    |_| {
                                        entry::invalid(
                                            "invalid component Error variant payload type",
                                        )
                                    },
                                )?)
                                .ok_or_else(|| {
                                    entry::invalid("invalid component Error variant payload type")
                                })?,
                            ),
                        ),
                        None => (source_case, None),
                    };
                    let payload = match (payload_scalar, payload) {
                        (Some(_), Some(value)) => {
                            Some(Box::new(component_success((**value).clone())?))
                        }
                        (None, None) => None,
                        _ => {
                            return Err(entry::invalid("component Error variant payload mismatch"))
                        }
                    };
                    EntrySuccess::Variant(source_name.to_owned(), payload)
                } else {
                    component_success(value.clone())?
                };
                if description.name == "code" {
                    let EntrySuccess::U32(value) = value else {
                        return Err(entry::invalid("invalid component Error code field"));
                    };
                    code = Some(value);
                } else {
                    returned_fields.push(ReturnedErrorField {
                        name: description.name.to_owned(),
                        value,
                    });
                }
            }
            RunValue::Outcome(EntryOutcome::Err(ReturnedError {
                type_name: type_name.to_owned(),
                code: code.ok_or_else(|| entry::invalid("missing component Error code"))?,
                fields: returned_fields,
            }))
        }
        _ if root_outcome || root_option || root_nested_option => {
            return Err(entry::invalid("invalid component outcome"));
        }
        _ => unreachable!("validated scalar component result"),
    })
}

fn check_aggregate(value: &Val, depth: u8, budget: &mut usize) -> Result<(), RunError> {
    let limit = || entry::invalid("aggregate result outside memory or decode budget");
    if depth > 24 {
        return Err(limit());
    }
    *budget = budget.checked_sub(1).ok_or_else(limit)?;
    match value {
        Val::Tuple(items) | Val::List(items) => {
            for item in items {
                check_aggregate(item, depth + 1, budget)?;
            }
        }
        Val::Record(fields) => {
            for (name, item) in fields {
                *budget = budget.checked_sub(name.len()).ok_or_else(limit)?;
                check_aggregate(item, depth + 1, budget)?;
            }
        }
        Val::String(name) | Val::Enum(name) | Val::Variant(name, _) => {
            *budget = budget.checked_sub(name.len()).ok_or_else(limit)?;
            if let Val::Variant(_, Some(payload)) = value {
                check_aggregate(payload, depth + 1, budget)?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn component_success(value: Val) -> Result<EntrySuccess, RunError> {
    Ok(match value {
        Val::Bool(v) => EntrySuccess::Bool(v),
        Val::S8(v) => EntrySuccess::I8(v),
        Val::S16(v) => EntrySuccess::I16(v),
        Val::S32(v) => EntrySuccess::I32(v),
        Val::S64(v) => EntrySuccess::I64(v),
        Val::U8(v) => EntrySuccess::U8(v),
        Val::U16(v) => EntrySuccess::U16(v),
        Val::U32(v) => EntrySuccess::U32(v),
        Val::U64(v) => EntrySuccess::U64(v),
        Val::Float32(v) => EntrySuccess::F32(v),
        Val::Float64(v) => EntrySuccess::F64(v),
        Val::Char(v) => EntrySuccess::Char(v),
        Val::String(v) => EntrySuccess::String(v),
        Val::Tuple(items) => EntrySuccess::Tuple(
            items
                .into_iter()
                .map(component_success)
                .collect::<Result<_, _>>()?,
        ),
        Val::Record(fields) => EntrySuccess::Record(
            fields
                .into_iter()
                .map(|(name, item)| Ok((name, component_success(item)?)))
                .collect::<Result<_, RunError>>()?,
        ),
        Val::Enum(name) => EntrySuccess::Enum(name),
        Val::Variant(name, payload) => EntrySuccess::Variant(
            name,
            payload
                .map(|value| component_success(*value).map(Box::new))
                .transpose()?,
        ),
        Val::List(values) => EntrySuccess::List(
            values
                .into_iter()
                .map(component_success)
                .collect::<Result<Vec<_>, _>>()?,
        ),
        _ => return Err(entry::invalid("invalid component outcome success")),
    })
}

/// Recover compiler-emitted trap records only when the actual faulting Wasm
/// instruction is immediately preceded by the verified recording sequence.
/// No guest state is read or resumed after a component trap.
fn component_trap(error: &wasmtime::Error, component: &[u8]) -> Option<RunError> {
    use wasmparser::{ExternalKind, Operator, Parser, Payload};

    let trap = *error.downcast_ref::<Trap>()?;
    let offset = error
        .downcast_ref::<wasmtime::WasmBacktrace>()?
        .frames()
        .first()?
        .module_offset()?;
    // Select only the unnested core module whose byte range contains the
    // actual Wasmtime fault offset. Never guess when a range is absent or
    // ambiguous, and reject nested components.
    let mut selected = None;
    for payload in Parser::new(0).parse_all(component) {
        match payload.ok()? {
            Payload::ModuleSection {
                unchecked_range, ..
            } => {
                if unchecked_range.contains(&(offset as u64))
                    && selected.replace(unchecked_range).is_some()
                {
                    return None;
                }
            }
            Payload::ComponentSection { .. } => return None,
            _ => {}
        }
    }
    let range = selected?;
    let start = usize::try_from(range.start).ok()?;
    let end = usize::try_from(range.end).ok()?;
    let core = component.get(start..end)?;
    let offset = offset.checked_sub(start)?;
    let mut trap_global = None;
    let mut overflow_global = None;
    for payload in Parser::new(0).parse_all(core) {
        if let Payload::ExportSection(exports) = payload.ok()? {
            for export in exports {
                let export = export.ok()?;
                if export.kind != ExternalKind::Global {
                    continue;
                }
                if export.name == traps::TRAP_EXPORT {
                    trap_global = Some(export.index);
                }
                if export.name == STACK_OVERFLOW_EXPORT {
                    overflow_global = Some(export.index);
                }
            }
        }
    }
    #[derive(Clone, Copy)]
    enum Op {
        Const(i32),
        Set(u32),
        Get,
        Other,
    }
    for payload in Parser::new(0).parse_all(core) {
        if let Payload::CodeSectionEntry(body) = payload.ok()? {
            let mut reader = body.get_operators_reader().ok()?;
            let mut last = [Op::Other; 4];
            while !reader.eof() {
                let position = usize::try_from(reader.original_position()).ok()?;
                let op = reader.read().ok()?;
                if position == offset {
                    let recorded = match (&op, last) {
                        (Operator::Unreachable, [_, _, Op::Const(value), Op::Set(global)]) => {
                            Some((value, global))
                        }
                        (
                            Operator::I32DivS
                            | Operator::I32DivU
                            | Operator::I32RemS
                            | Operator::I32RemU
                            | Operator::I64DivS
                            | Operator::I64DivU
                            | Operator::I64RemS
                            | Operator::I64RemU,
                            [Op::Const(value), Op::Set(global), Op::Get, Op::Get],
                        ) => Some((value, global)),
                        _ => None,
                    }?;
                    if matches!(op, Operator::Unreachable)
                        && recorded.0 == 1
                        && Some(recorded.1) == overflow_global
                    {
                        return Some(RunError::StackOverflow);
                    }
                    if Some(recorded.1) != trap_global {
                        return None;
                    }
                    let packed = recorded.0 as u32;
                    let reason = match (trap, (packed & 0xff) as u8) {
                        (Trap::UnreachableCodeReached, code) => {
                            TrapReason::from_explicit_code(code)
                        }
                        (Trap::IntegerDivisionByZero, 5) => Some(TrapReason::DivisionByZero),
                        (Trap::IntegerDivisionByZero, 6) => Some(TrapReason::RemainderByZero),
                        (Trap::IntegerOverflow, 5) => Some(TrapReason::DivisionOverflow),
                        _ => None,
                    }?;
                    let table = custom_section(core, TRAP_SECTION).and_then(TrapTable::decode)?;
                    return Some(RunError::Checked {
                        reason,
                        location: table.get(packed >> 8).cloned(),
                    });
                }
                last.rotate_left(1);
                last[3] = match op {
                    Operator::I32Const { value } => Op::Const(value),
                    Operator::GlobalSet { global_index } => Op::Set(global_index),
                    Operator::LocalGet { .. } => Op::Get,
                    _ => Op::Other,
                };
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use wasm_encoder::{
        CodeSection, ComponentBuilder, ComponentExportKind, ComponentValType, ConstExpr,
        ExportKind, ExportSection, Function, FunctionSection, GlobalSection, GlobalType,
        Instruction, Module, TypeSection, ValType,
    };

    fn trapped_component(insert_nop: bool, second_module: bool) -> Vec<u8> {
        let mut core = Module::new();
        let mut types = TypeSection::new();
        types.ty().function([], []);
        let mut functions = FunctionSection::new();
        functions.function(0);
        let mut globals = GlobalSection::new();
        globals.global(
            GlobalType {
                val_type: ValType::I32,
                mutable: true,
                shared: false,
            },
            &ConstExpr::i32_const(0),
        );
        let mut exports = ExportSection::new();
        exports.export("main", ExportKind::Func, 0);
        exports.export(traps::TRAP_EXPORT, ExportKind::Global, 0);
        let mut body = Function::new([]);
        body.instruction(&Instruction::I32Const((1 << 8) | 12));
        body.instruction(&Instruction::GlobalSet(0));
        if insert_nop {
            body.instruction(&Instruction::Nop);
        }
        body.instruction(&Instruction::Unreachable);
        body.instruction(&Instruction::End);
        let mut code = CodeSection::new();
        code.function(&body);
        core.section(&types)
            .section(&functions)
            .section(&globals)
            .section(&exports)
            .section(&code);
        let table = TrapTable {
            locations: vec![SourceLocation {
                file: "example.mb".into(),
                line: 2,
                column: 3,
                width: 1,
                text: "assert(false)".into(),
            }],
        };
        let core = with_trap_table(&core.finish(), &table);
        let mut component = ComponentBuilder::default();
        let module = component.core_module_raw(None, &core);
        if second_module {
            component.core_module_raw(None, &core);
        }
        let instance = component.core_instantiate(None, module, []);
        let main = component.core_alias_export(None, instance, "main", ExportKind::Func);
        let (ty, mut func) = component.type_function(None);
        func.params([] as [(&str, ComponentValType); 0])
            .result(None);
        let lift = component.lift_func(None, main, ty, []);
        component.export("main", ComponentExportKind::Func, lift, None);
        component.finish()
    }

    fn query_component(interface_name: &str) -> Vec<u8> {
        use wasm_encoder::{ComponentTypeRef, InstanceType, PrimitiveValType};
        let mut component = ComponentBuilder::default();
        let mut interface = InstanceType::new();
        let signature = |f: &mut wasm_encoder::ComponentFuncTypeEncoder<'_>| {
            f.params([] as [(&str, ComponentValType); 0])
                .result(Some(ComponentValType::Primitive(PrimitiveValType::U32)));
        };
        signature(&mut interface.ty().function());
        interface.export("console-granted", ComponentTypeRef::Func(0));
        let ty = component.type_instance(None, &interface);
        let host = component.import(interface_name, ComponentTypeRef::Instance(ty));
        let query = component.alias_export(host, "console-granted", ComponentExportKind::Func);
        let core = component.lower_func(None, query, []);
        let (ty, mut f) = component.type_function(None);
        signature(&mut f);
        let main = component.lift_func(None, core, ty, []);
        component.export("main", ComponentExportKind::Func, main, None);
        component.finish()
    }

    #[test]
    fn only_current_console_version_runs() {
        let options = RunOptions::default();
        {
            let name = "memobits:host/console@1.0.0";
            let bytes = query_component(name);
            assert_eq!(
                run(&bytes, "main", &options, &[HostCapability::ConsoleGranted]),
                Ok(RunValue::I32(1))
            );
            assert_eq!(
                run(&bytes, "main", &options, &[HostCapability::ConsoleDenied]),
                Ok(RunValue::I32(0))
            );
            assert!(matches!(
                run(&bytes, "main", &options, &[]),
                Err(RunError::UnsupportedImport { .. })
            ));
        }
        assert!(matches!(
            run(
                &query_component("memobits:console/console"),
                "main",
                &options,
                &[HostCapability::ConsoleGranted]
            ),
            Err(RunError::UnsupportedImport { .. })
        ));
        for version in ["1.0.1", "2.0.0"] {
            let bad = query_component(&format!("memobits:host/console@{version}"));
            assert!(matches!(
                run(&bad, "main", &options, &[HostCapability::ConsoleGranted]),
                Err(RunError::UnsupportedImport { .. })
            ));
        }
    }

    #[test]
    fn rejects_mismatched_wit_host_signatures_before_instantiation() {
        use wasm_encoder::{ComponentTypeRef, InstanceType, PrimitiveValType};
        let mut component = ComponentBuilder::default();
        let mut interface = InstanceType::new();
        interface
            .ty()
            .function()
            .params([("value", PrimitiveValType::U32)])
            .result(None);
        interface.export("write-i32", ComponentTypeRef::Func(0));
        let ty = component.type_instance(None, &interface);
        component.import("memobits:console/console", ComponentTypeRef::Instance(ty));
        let bytes = component.finish();
        let result = run(
            &bytes,
            "main",
            &RunOptions::default(),
            &[HostCapability::ConsoleWriteI32],
        );
        assert_eq!(
            result,
            Err(RunError::UnsupportedImport {
                module: "component".into(),
                name: "memobits:console/console".into()
            })
        );
    }

    #[test]
    fn trap_attribution_requires_an_adjacent_record_in_the_faulting_module() {
        let options = RunOptions::default();
        assert!(matches!(
            run(&trapped_component(false, false), "main", &options, &[]),
            Err(RunError::Checked {
                reason: TrapReason::AssertionFailed,
                ..
            })
        ));
        assert!(matches!(
            run(&trapped_component(true, false), "main", &options, &[]),
            Err(RunError::Trap(_))
        ));
        assert!(matches!(
            run(&trapped_component(false, true), "main", &options, &[]),
            Err(RunError::Checked {
                reason: TrapReason::AssertionFailed,
                ..
            })
        ));
    }
}
