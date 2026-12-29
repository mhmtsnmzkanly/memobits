use super::diagnostics::{print_warnings, source_error};
use super::errors::{CliError, CliResult};
use memobits_diagnostics::Span;
use memobits_ir::{FunctionId, Program, Type, TypeDefKind};
use memobits_project::{PackageCompilation, Project};
use memobits_resolve::Target;
use std::collections::BTreeMap;

pub(super) fn backend_options(
    project: &Project,
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
) -> CliResult<memobits_wasm::CompileOptions> {
    memobits_compiler::backend_options(project, program, exports)
        .map_err(|message| CliError::project(memobits_project::Error::Build(message)))
}

fn canonical_function_id(program: &Program, target: &str) -> Option<FunctionId> {
    let target = target.strip_prefix("self::").unwrap_or(target);
    let (module, name) = target.rsplit_once("::")?;
    program
        .functions
        .iter()
        .position(|function| {
            function.path.module.join("::") == module && function.path.name == name
        })
        .map(|index| FunctionId(index as u32))
}

pub(super) fn is_type_export(resolution: &memobits_resolve::Resolution, target: &str) -> bool {
    let target = target.strip_prefix("self::").unwrap_or(target);
    let (module, name) = target.rsplit_once("::").unwrap_or(("", target));
    resolution.modules.get(module).is_some_and(|source| {
        source.syntax.items.iter().any(|item| {
        matches!(&item.kind, memobits_syntax::ItemKind::Type { public: true, name: type_name, .. } if type_name == name)
        })
    })
}

pub(super) fn build_exports(
    project: &Project,
    resolution: &memobits_resolve::Resolution,
    program: &Program,
    library: bool,
) -> CliResult<BTreeMap<String, FunctionId>> {
    let mut exports = BTreeMap::new();
    if library {
        for (alias, target) in &project.manifest.export {
            let Some(function) = canonical_function_id(program, target) else {
                if is_type_export(resolution, target) {
                    continue;
                }
                return Err(CliError::export(format!(
                    "library export '{alias}' does not identify a lowered function"
                )));
            };
            exports.insert(alias.clone(), function);
        }
    } else {
        let entry = project
            .manifest
            .package
            .entry
            .as_deref()
            .ok_or_else(|| CliError::export("application build requires package.entry"))?;
        let function = canonical_function_id(program, entry).ok_or_else(|| {
            CliError::export(format!(
                "application entry '{entry}' is not a lowered function"
            ))
        })?;
        exports.insert("main".into(), function);
    }
    Ok(exports)
}

pub(super) fn package_interface(
    project: &Project,
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
) -> CliResult<Option<memobits_package_abi::PackageInterface>> {
    use memobits_ir::{Access, Primitive, Type, TypeDefKind, TypeId};
    use memobits_package_abi::{
        EnumField, FunctionSignature, PackageEnum, PackageEnumVariant, PackageExport,
        PackageIdentity, PackageInterface, PackageType, PackageTypeExport, Parameter,
        ParameterAccess, RecordField, ValueType,
    };

    fn value_type(program: &Program, ty: &Type, depth: usize) -> Option<ValueType> {
        if depth > 16 {
            return None;
        }
        if let Some(depth) = program.borrowed_string_option_depth(ty) {
            return Some(ValueType::BorrowedStringOptionField { depth });
        }
        if *ty == Type::String {
            return Some(ValueType::String);
        }
        if let Type::List(element) = ty {
            return Some(ValueType::List(Box::new(value_type(
                program,
                element,
                depth + 1,
            )?)));
        }
        if let Type::Array { element, len } = ty {
            return Some(ValueType::Array {
                element: Box::new(value_type(program, element, depth + 1)?),
                length: *len,
            });
        }
        if let Type::Struct(id) = ty {
            let definition = program.types.get(id.0 as usize)?;
            return match &definition.kind {
                TypeDefKind::Struct { fields } if fields.is_empty() => Some(ValueType::Unit),
                TypeDefKind::Struct { .. } => Some(ValueType::Record {
                    module: definition.path.module.join("::"),
                    name: definition.path.name.clone(),
                }),
                TypeDefKind::Enum { .. } => None,
            };
        }
        if let Type::Enum(id) = ty {
            let definition = program.types.get(id.0 as usize)?;
            let mut name_chars = definition.path.name.chars();
            if !matches!(name_chars.next(), Some(ch) if ch.is_ascii_alphabetic() || ch == '_')
                || !name_chars.all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
            {
                return None;
            }
            if definition
                .path
                .module
                .iter()
                .any(|part| part.starts_with('\0'))
            {
                return None;
            }
            return matches!(definition.kind, TypeDefKind::Enum { .. }).then(|| ValueType::Enum {
                module: definition.path.module.join("::"),
                name: definition.path.name.clone(),
            });
        }
        let Type::Primitive(primitive) = ty else {
            return None;
        };
        Some(match primitive {
            Primitive::Bool => ValueType::Bool,
            Primitive::Char => ValueType::Char,
            Primitive::I8 => ValueType::I8,
            Primitive::I16 => ValueType::I16,
            Primitive::I32 => ValueType::I32,
            Primitive::I64 => ValueType::I64,
            Primitive::U8 => ValueType::U8,
            Primitive::U16 => ValueType::U16,
            Primitive::U32 => ValueType::U32,
            Primitive::U64 => ValueType::U64,
            Primitive::F32 => ValueType::F32,
            Primitive::F64 => ValueType::F64,
            Primitive::Unit => ValueType::Unit,
        })
    }

    let mut metadata = Vec::with_capacity(exports.len());
    for (alias, id) in exports {
        let function = program.functions.get(id.0 as usize).ok_or_else(|| {
            CliError::export(format!("export '{alias}' has an invalid function ID"))
        })?;
        let target =
            project.manifest.export.get(alias).ok_or_else(|| {
                CliError::export(format!("export '{alias}' has no manifest target"))
            })?;
        let mut parameters = Vec::with_capacity(function.signature.parameters.len());
        for parameter in &function.signature.parameters {
            let Some(ty) = value_type(program, &parameter.ty, 0) else {
                return Ok(None);
            };
            let access = match parameter.access {
                Access::Owned => ParameterAccess::Owned,
                Access::Borrow => ParameterAccess::Borrow,
                Access::Share => ParameterAccess::Share,
            };
            parameters.push(Parameter { access, ty });
        }
        let result = if function.signature.result.as_ref() == &Type::Primitive(Primitive::Unit) {
            None
        } else if let Some(source_parameter) = function.signature.borrowed_result_source {
            if let Some(depth) = program.borrowed_string_option_depth(&function.signature.result) {
                Some(if depth == 1 {
                    memobits_package_abi::ValueType::BorrowedStringOption {
                        source_parameter: source_parameter as u32,
                    }
                } else {
                    memobits_package_abi::ValueType::BorrowedStringOptionChain {
                        source_parameter: source_parameter as u32,
                        depth,
                    }
                })
            } else if let Some((module, name, field_path, depth)) =
                borrowed_string_record_path(program, &function.signature.result)
            {
                Some(
                    memobits_package_abi::ValueType::BorrowedStringOptionRecord {
                        source_parameter: source_parameter as u32,
                        depth,
                        module,
                        name,
                        field_path,
                    },
                )
            } else if let Some((depth, length)) =
                borrowed_string_array_shape(program, &function.signature.result)
            {
                Some(memobits_package_abi::ValueType::BorrowedStringOptionArray {
                    source_parameter: source_parameter as u32,
                    depth,
                    length,
                })
            } else if let Some((module, name, variant_index, field_index, depth)) =
                borrowed_string_enum_path(program, &function.signature.result)
            {
                Some(memobits_package_abi::ValueType::BorrowedStringOptionEnum {
                    source_parameter: source_parameter as u32,
                    depth,
                    module,
                    name,
                    variant_index,
                    field_index,
                })
            } else {
                return Ok(None);
            }
        } else {
            let Some(ty) = value_type(program, &function.signature.result, 0) else {
                return Ok(None);
            };
            Some(ty)
        };
        metadata.push(PackageExport {
            alias: alias.clone(),
            target: target.clone(),
            signature: FunctionSignature { parameters, result },
        });
    }

    fn field_layout(program: &Program, ty: &Type, active: &mut Vec<u32>) -> Option<(u32, u32)> {
        use memobits_ir::Primitive;
        match ty {
            Type::Enum(_) if program.borrowed_string_option_depth(ty).is_some() => {
                let depth = program.borrowed_string_option_depth(ty)?;
                Some((depth.checked_add(1)?.checked_mul(4)?, 4))
            }
            Type::String | Type::List(_) => Some((12, 4)),
            Type::Array { element, len } if *len > 0 => {
                let (element_size, element_align) = field_layout(program, element, active)?;
                let stride = element_size.checked_add(element_align - 1)? & !(element_align - 1);
                Some((stride.checked_mul(*len)?, element_align))
            }
            Type::Primitive(primitive) => Some(match primitive {
                Primitive::Bool | Primitive::I8 | Primitive::U8 => (1, 1),
                Primitive::I16 | Primitive::U16 => (2, 2),
                Primitive::Char | Primitive::I32 | Primitive::U32 | Primitive::F32 => (4, 4),
                Primitive::I64 | Primitive::U64 | Primitive::F64 => (8, 8),
                Primitive::Unit => return None,
            }),
            Type::Struct(id) => {
                let definition = program.types.get(id.0 as usize)?;
                let TypeDefKind::Struct { fields } = &definition.kind else {
                    return None;
                };
                if fields.is_empty() || active.contains(&id.0) {
                    return None;
                }
                active.push(id.0);
                let mut offset = 0u32;
                let mut align = 1u32;
                for field in fields {
                    let (size, field_align) = field_layout(program, &field.ty, active)?;
                    offset = offset.checked_add(field_align - 1)? & !(field_align - 1);
                    offset = offset.checked_add(size)?;
                    align = align.max(field_align);
                }
                active.pop();
                Some((offset.checked_add(align - 1)? & !(align - 1), align))
            }
            Type::Enum(id) => {
                let schema = package_enum(program, *id, active)?;
                Some((schema.size, schema.align))
            }
            _ => None,
        }
    }

    fn package_enum(program: &Program, id: TypeId, active: &mut Vec<u32>) -> Option<PackageEnum> {
        let definition = program.types.get(id.0 as usize)?;
        let TypeDefKind::Enum { variants } = &definition.kind else {
            return None;
        };
        if variants.is_empty() || active.contains(&id.0) {
            return None;
        }
        active.push(id.0);
        let tag_size: u32 = match variants.len() {
            1..=256 => 1,
            257..=65_536 => 2,
            _ => 4,
        };
        let mut payload_align = 1u32;
        for variant in variants {
            for field in &variant.payload {
                let (_, field_align) = field_layout(program, field, active)?;
                payload_align = payload_align.max(field_align);
            }
        }
        let payload_start = tag_size.checked_add(payload_align - 1)? & !(payload_align - 1);
        let mut maximum_end = payload_start;
        let mut enum_variants = Vec::with_capacity(variants.len());
        for variant in variants {
            let mut offset = payload_start;
            let mut enum_fields = Vec::with_capacity(variant.payload.len());
            for field in &variant.payload {
                let (size, field_align) = field_layout(program, field, active)?;
                offset = offset.checked_add(field_align - 1)? & !(field_align - 1);
                enum_fields.push(EnumField {
                    offset,
                    ty: value_type(program, field, 0)?,
                });
                offset = offset.checked_add(size)?;
            }
            maximum_end = maximum_end.max(offset);
            enum_variants.push(PackageEnumVariant {
                name: variant.name.clone(),
                fields: enum_fields,
            });
        }
        active.pop();
        let align = payload_align.max(tag_size);
        Some(PackageEnum {
            module: definition.path.module.join("::"),
            name: definition.path.name.clone(),
            size: maximum_end.checked_add(align - 1)? & !(align - 1),
            align,
            tag_size,
            variants: enum_variants,
        })
    }

    fn package_record(program: &Program, id: TypeId, active: &mut Vec<u32>) -> Option<PackageType> {
        let definition = program.types.get(id.0 as usize)?;
        let TypeDefKind::Struct { fields } = &definition.kind else {
            return None;
        };
        if fields.is_empty() || active.contains(&id.0) {
            return None;
        }
        active.push(id.0);
        let mut offset = 0u32;
        let mut align = 1u32;
        let mut record_fields = Vec::with_capacity(fields.len());
        for field in fields {
            let (size, field_align) = field_layout(program, &field.ty, active)?;
            offset = offset.checked_add(field_align - 1)? & !(field_align - 1);
            let field_offset = offset;
            offset = offset.checked_add(size)?;
            align = align.max(field_align);
            record_fields.push(RecordField {
                name: field.name.clone(),
                public: field.public,
                offset: field_offset,
                ty: value_type(program, &field.ty, 0)?,
            });
        }
        active.pop();
        Some(PackageType {
            module: definition.path.module.join("::"),
            name: definition.path.name.clone(),
            size: offset.checked_add(align - 1)? & !(align - 1),
            align,
            fields: record_fields,
        })
    }

    fn collect_aggregates(
        program: &Program,
        ty: &Type,
        seen: &mut std::collections::BTreeSet<u32>,
        records: &mut Vec<PackageType>,
        enums: &mut Vec<PackageEnum>,
    ) -> bool {
        if program.borrowed_string_option_depth(ty).is_some() {
            return true;
        }
        match ty {
            Type::List(element) => collect_aggregates(program, element, seen, records, enums),
            Type::Array { element, .. } => {
                collect_aggregates(program, element, seen, records, enums)
            }
            Type::Struct(id) => {
                let Some(definition) = program.types.get(id.0 as usize) else {
                    return false;
                };
                let TypeDefKind::Struct { fields } = &definition.kind else {
                    return false;
                };
                if fields.is_empty() || !seen.insert(id.0) {
                    return true;
                }
                let Some(record) = package_record(program, *id, &mut Vec::new()) else {
                    return false;
                };
                records.push(record);
                fields
                    .iter()
                    .all(|field| collect_aggregates(program, &field.ty, seen, records, enums))
            }
            Type::Enum(id) => {
                let Some(definition) = program.types.get(id.0 as usize) else {
                    return false;
                };
                let TypeDefKind::Enum { variants } = &definition.kind else {
                    return false;
                };
                if !seen.insert(id.0) {
                    return true;
                }
                let Some(enumeration) = package_enum(program, *id, &mut Vec::new()) else {
                    return false;
                };
                enums.push(enumeration);
                variants
                    .iter()
                    .flat_map(|variant| &variant.payload)
                    .all(|field| collect_aggregates(program, field, seen, records, enums))
            }
            _ => true,
        }
    }

    let mut types = Vec::new();
    let mut enums = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    for export in &metadata {
        let Some(function) = program.functions.get(exports[&export.alias].0 as usize) else {
            return Ok(None);
        };
        for parameter in &function.signature.parameters {
            if !collect_aggregates(program, &parameter.ty, &mut seen, &mut types, &mut enums) {
                return Ok(None);
            }
        }
        let result_has_aggregate = function.signature.borrowed_result_source.is_none()
            || matches!(
                function.signature.result.as_ref(),
                Type::Struct(_) | Type::Enum(_)
            );
        if result_has_aggregate
            && !collect_aggregates(
                program,
                &function.signature.result,
                &mut seen,
                &mut types,
                &mut enums,
            )
        {
            return Ok(None);
        }
    }
    let mut type_exports = Vec::new();
    for (alias, target) in &project.manifest.export {
        if exports.contains_key(alias) {
            continue;
        }
        let target = target.strip_prefix("self::").unwrap_or(target);
        let (module, name) = target.rsplit_once("::").unwrap_or(("", target));
        let Some((id, definition)) = program.types.iter().enumerate().find(|(_, definition)| {
            definition.path.module.join("::") == module && definition.path.name == name
        }) else {
            return Err(CliError::export(format!(
                "type export '{alias}' has an unsupported ABI shape"
            )));
        };
        if !matches!(
            &definition.kind,
            TypeDefKind::Struct { fields } if !fields.is_empty()
        ) && !matches!(&definition.kind, TypeDefKind::Enum { .. })
            || !collect_aggregates(
                program,
                &match definition.kind {
                    TypeDefKind::Struct { .. } => Type::Struct(TypeId(id as u32)),
                    TypeDefKind::Enum { .. } => Type::Enum(TypeId(id as u32)),
                },
                &mut seen,
                &mut types,
                &mut enums,
            )
        {
            return Err(CliError::export(format!(
                "type export '{alias}' has an unsupported ABI shape"
            )));
        }
        type_exports.push(PackageTypeExport {
            alias: alias.clone(),
            target: target.to_owned(),
        });
    }
    PackageInterface::new_with_aggregates(
        PackageIdentity {
            name: project.manifest.package.name.clone(),
            version: project.manifest.package.version.clone(),
        },
        metadata,
        types,
        enums,
        type_exports,
    )
    .map(Some)
    .map_err(|error| CliError::export(error.to_string()))
}

fn borrowed_string_array_shape(program: &Program, ty: &Type) -> Option<(u32, u32)> {
    let Type::Array { element, len } = ty else {
        return None;
    };
    Some((program.borrowed_string_option_depth(element)?, *len))
}

fn borrowed_string_enum_path(
    program: &Program,
    ty: &Type,
) -> Option<(String, String, u32, u32, u32)> {
    let Type::Enum(id) = ty else {
        return None;
    };
    let definition = program.types.get(id.0 as usize)?;
    let TypeDefKind::Enum { variants } = &definition.kind else {
        return None;
    };
    let mut matches = Vec::new();
    for (variant_index, variant) in variants.iter().enumerate() {
        for (field_index, field) in variant.payload.iter().enumerate() {
            if let Some(depth) = program.borrowed_string_option_depth(field) {
                matches.push((variant_index as u32, field_index as u32, depth));
            }
        }
    }
    let [(variant_index, field_index, depth)] = matches.as_slice() else {
        return None;
    };
    Some((
        definition.path.module.join("::"),
        definition.path.name.clone(),
        *variant_index,
        *field_index,
        *depth,
    ))
}

fn borrowed_string_record_path(
    program: &Program,
    ty: &Type,
) -> Option<(String, String, Vec<u32>, u32)> {
    let Type::Struct(root_id) = ty else {
        return None;
    };
    fn find(
        program: &Program,
        ty: &Type,
        path: &mut Vec<u32>,
        matches: &mut Vec<(Vec<u32>, u32)>,
        active: &mut Vec<u32>,
    ) -> Option<()> {
        let Type::Struct(id) = ty else {
            return Some(());
        };
        if active.contains(&id.0) {
            return None;
        }
        let definition = program.types.get(id.0 as usize)?;
        let TypeDefKind::Struct { fields } = &definition.kind else {
            return None;
        };
        active.push(id.0);
        for (index, field) in fields.iter().enumerate() {
            if let Some(depth) = program.borrowed_string_option_depth(&field.ty) {
                path.push(index as u32);
                matches.push((path.clone(), depth));
                path.pop();
            } else if matches!(field.ty, Type::Struct(_)) {
                path.push(index as u32);
                find(program, &field.ty, path, matches, active)?;
                path.pop();
            }
        }
        active.pop();
        Some(())
    }
    let definition = program.types.get(root_id.0 as usize)?;
    let mut matches = Vec::new();
    find(program, ty, &mut Vec::new(), &mut matches, &mut Vec::new())?;
    let [(field_path, depth)] = matches.as_slice() else {
        return None;
    };
    if field_path.len() != 1 || *depth != 1 {
        return None;
    }
    Some((
        definition.path.module.join("::"),
        definition.path.name.clone(),
        field_path.clone(),
        *depth,
    ))
}

/// Export-name prefix of a test in a test artifact; the rest is the qualified
/// test name `module::name`.
pub(super) const TEST_EXPORT_PREFIX: &str = "test::";

pub(super) fn build_test_exports(
    resolution: &memobits_resolve::Resolution,
    program: &Program,
) -> CliResult<BTreeMap<String, FunctionId>> {
    let mut exports = BTreeMap::new();
    for (module, source) in &resolution.modules {
        for item in &source.syntax.items {
            let memobits_syntax::ItemKind::Function {
                test: true, name, ..
            } = &item.kind
            else {
                continue;
            };
            let function = canonical_function_id(program, &format!("{module}::{name}"))
                .ok_or_else(|| {
                    CliError::export(format!("test '{module}::{name}' is not a lowered function"))
                })?;
            exports.insert(format!("{TEST_EXPORT_PREFIX}{module}::{name}"), function);
        }
    }
    Ok(exports)
}

/// Resolve every project module, check it with its tests, and compile the test
/// artifact. Returns the Wasm bytes and the number of tests it exports.
pub(super) fn compile_tests(
    compilation: &PackageCompilation,
    bundle_external: bool,
    strip: bool,
    function_names: bool,
) -> CliResult<(Vec<u8>, usize)> {
    let project = &compilation.project;
    super::artifacts::validate_fixed_dependencies(
        !project.manifest.alloc(),
        &compilation.binary_artifacts,
    )?;
    let resolution = memobits_compiler::resolve(compilation, Target::Test);
    print_warnings(&resolution.warnings, &resolution);
    if !resolution.diagnostics.is_empty() {
        return Err(source_error(resolution.diagnostics.clone(), &resolution));
    }
    let program = memobits_compiler::lower(project, &resolution)
        .map_err(|diagnostics| source_error(diagnostics, &resolution))?;
    let exports = build_test_exports(&resolution, &program)?;
    let options = backend_options(project, &program, &exports)?;
    let mut cache = memobits_wasm::BodyCache::default();
    cache.set_function_names(function_names);
    let mut bytes = emit_with_locations(
        &program,
        memobits_compiler::Output::Library(&exports),
        &options,
        &resolution,
        EmissionTarget {
            component: false,
            strip,
        },
        EmissionPolicy::Manual(&[]),
        function_names.then_some(&mut cache),
    )?;
    for dep in compilation
        .binary_artifacts
        .iter()
        .filter(|dep| bundle_external || !dep.external)
    {
        bytes = memobits_package_abi::append_bundled_dependency(
            &bytes,
            &dep.wasm_module,
            &dep.selected_exports,
            &dep.bytes,
        )
        .map_err(|e| CliError::export(e.to_string()))?;
    }
    Ok((bytes, exports.len()))
}

/// `src/math/vector.mb` for module `math::vector` read from `<root>/src/...`:
/// the source directory's own name plus the module path, without the builder's
/// directories above it.
fn relative_source_path(path: &std::path::Path, module_name: &str) -> String {
    let tail = format!("{}.mb", module_name.replace("::", "/"));
    let source_dir = path
        .to_str()
        .and_then(|text| {
            text.replace('\\', "/")
                .strip_suffix(&tail)
                .map(str::to_owned)
        })
        .and_then(|dir| {
            dir.trim_end_matches('/')
                .rsplit('/')
                .next()
                .filter(|name| !name.is_empty())
                .map(str::to_owned)
        });
    match source_dir {
        Some(dir) => format!("{dir}/{tail}"),
        None => tail,
    }
}

/// Scan each referenced source in byte order, even for out-of-order cached
/// spans. Keep the original location IDs and allocate by site count, so a
/// large source with few sites needs no per-line index.
fn trap_table(
    spans: &[Span],
    modules: &BTreeMap<String, memobits_resolve::SourceModule>,
) -> memobits_runtime::TrapTable {
    let mut sites = std::collections::HashMap::new();
    for (slot, span) in spans.iter().enumerate() {
        sites.entry(span.source).or_insert_with(Vec::new).push(slot);
    }
    let blank = memobits_runtime::SourceLocation {
        file: String::new(),
        line: 0,
        column: 0,
        width: 1,
        text: String::new(),
    };
    let mut locations = vec![blank; spans.len()];
    for (name, module) in modules {
        let Some(mut slots) = sites.remove(&module.id) else {
            continue;
        };
        slots.sort_unstable_by_key(|&slot| spans[slot].start);
        let file = relative_source_path(&module.path, name);
        let text = &module.text;
        let (mut line, mut cursor) = (1, 0);
        for slot in slots {
            let span = spans[slot];
            if text.get(span.start..span.end).is_none() {
                continue;
            }
            line += text[cursor..span.start]
                .bytes()
                .filter(|&b| b == b'\n')
                .count();
            cursor = span.start;
            let line_start = text[..cursor].rfind('\n').map_or(0, |n| n + 1);
            let line_end = text[cursor..].find('\n').map_or(text.len(), |n| cursor + n);
            locations[slot] = memobits_runtime::SourceLocation {
                file: file.clone(),
                line: line as u32,
                column: (text[line_start..cursor].chars().count() + 1) as u32,
                width: text[cursor..span.end.min(line_end)].chars().count().max(1) as u32,
                text: text[line_start..line_end].trim_end_matches('\r').to_owned(),
            };
        }
    }
    memobits_runtime::TrapTable { locations }
}

pub(super) fn compile_core(
    program: &Program,
    output: memobits_compiler::Output<'_>,
    options: &memobits_wasm::CompileOptions,
    resolution: &memobits_resolve::Resolution,
    strip: bool,
) -> CliResult<Vec<u8>> {
    emit_with_locations(
        program,
        output,
        options,
        resolution,
        EmissionTarget {
            component: false,
            strip,
        },
        EmissionPolicy::Manual(&[]),
        None,
    )
}

pub(super) struct EmissionTarget {
    pub component: bool,
    pub strip: bool,
}

pub(super) enum EmissionPolicy<'a> {
    Manual(&'a [memobits_compiler::passes::Pass]),
    Optimized {
        explain: bool,
        profile: Option<&'a [u64]>,
        plans: Option<&'a mut memobits_compiler::passes::OptimizationCache>,
    },
}

pub(super) fn emit_with_locations(
    program: &Program,
    output: memobits_compiler::Output<'_>,
    options: &memobits_wasm::CompileOptions,
    resolution: &memobits_resolve::Resolution,
    target: EmissionTarget,
    policy: EmissionPolicy<'_>,
    cache: Option<&mut memobits_wasm::BodyCache>,
) -> CliResult<Vec<u8>> {
    let EmissionTarget { component, strip } = target;
    let compiled = match policy {
        EmissionPolicy::Manual(passes) => memobits_compiler::passes::emit_cached(
            program, output, options, component, passes, cache,
        ),
        EmissionPolicy::Optimized {
            explain,
            profile,
            plans,
        } => memobits_compiler::passes::emit_with_plan(
            program,
            output,
            options,
            component,
            cache,
            memobits_compiler::passes::PlanInputs {
                profile,
                incremental: plans,
                explain,
            },
        )
        .map(|(compiled, decisions)| {
            if explain {
                for decision in decisions {
                    eprintln!("Optimization: {decision}");
                }
                eprintln!("Optimization: Wasm dispatch and direct binding selection enabled");
            }
            compiled
        }),
    }
    .map_err(|diagnostics| source_error(diagnostics, resolution))?;
    if strip || compiled.trap_sites.is_empty() {
        return Ok(compiled.bytes);
    }
    let table = trap_table(&compiled.trap_sites, &resolution.modules);
    Ok(memobits_runtime::with_trap_table(&compiled.bytes, &table))
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_diagnostics::SourceId;
    use memobits_runtime::SourceLocation;

    #[test]
    fn trap_ids_survive_unordered_sparse_and_invalid_source_spans() {
        let module = |id, path: &str, text: &str| memobits_resolve::SourceModule {
            qualified_overrides: BTreeMap::new(),
            id: SourceId(id),
            path: path.into(),
            text: text.into(),
            syntax: memobits_syntax::Module { items: vec![] },
        };
        let modules = BTreeMap::from([
            (
                "app".into(),
                module(90, "/build/src/app.mb", "α🌍!\r\n\nβγ\n"),
            ),
            (
                "math::vector".into(),
                module(4, "/build/lib/math/vector.mb", "abc\ndef"),
            ),
            ("shadow".into(), module(90, "shadow.mb", "ignored")),
        ]);
        let site = |id, start, end| Span {
            source: SourceId(id),
            start,
            end,
        };
        let spans = [
            site(90, 10, 14),
            site(4, 1, 6),
            site(90, 2, 6),
            site(90, 9, 9),
            site(90, 15, 15),
            site(90, 10, 14),
            site(90, 1, 6),
            site(90, 0, 3),
            site(90, 7, 2),
            site(90, 0, 16),
            site(99, 0, 0),
        ];
        let locations = trap_table(&spans, &modules).locations;
        let location = |file: &str, line, column, width, text: &str| SourceLocation {
            file: file.into(),
            line,
            column,
            width,
            text: text.into(),
        };
        let app = "src/app.mb";
        assert_eq!(locations.len(), spans.len());
        assert_eq!(locations[0], location(app, 3, 1, 2, "βγ"));
        assert_eq!(locations[1], location("lib/math/vector.mb", 1, 2, 2, "abc"));
        assert_eq!(locations[2], location(app, 1, 2, 1, "α🌍!"));
        assert_eq!(locations[3], location(app, 2, 1, 1, ""));
        assert_eq!(locations[4], location(app, 4, 1, 1, ""));
        assert_eq!(locations[5], locations[0]);
        for invalid in &locations[6..] {
            assert_eq!(*invalid, location("", 0, 0, 1, ""));
        }
    }
}
