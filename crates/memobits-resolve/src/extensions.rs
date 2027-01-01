use std::collections::{BTreeMap, BTreeSet};

use memobits_syntax::{
    templates, GenericParameterKind, InterfaceMethod, ItemKind, Type, TypeArgument, TypeDefinition,
};

use crate::{error, split, ModuleIndex, Resolution};

pub(crate) fn check_extension_conformance(project: &ModuleIndex<'_>, resolution: &mut Resolution) {
    let mut arities = BTreeMap::new();
    for (module, source) in &resolution.modules {
        for item in &source.syntax.items {
            if let ItemKind::Interface {
                name,
                generic_parameters,
                ..
            } = &item.kind
            {
                arities.insert(
                    format!("{module}::{name}"),
                    (name.as_str(), generic_parameters.len()),
                );
            }
        }
    }
    for (module, source) in &resolution.modules {
        let imports = module_imports(resolution, module, project);
        for item in &source.syntax.items {
            let bounds = match &item.kind {
                ItemKind::Function { bounds, .. } | ItemKind::Type { bounds, .. } => {
                    bounds.iter().collect::<Vec<_>>()
                }
                ItemKind::Extension { methods, .. }
                | ItemKind::InherentExtension { methods, .. }
                | ItemKind::Interface { methods, .. } => {
                    methods.iter().flat_map(|m| &m.bounds).collect()
                }
                _ => vec![],
            };
            for bound in bounds {
                let mut base = bound.interface.clone();
                base.arguments.clear();
                let key = canonical_type(project, resolution, module, &imports, &base);
                let Some(&(name, arity)) = arities.get(&key) else {
                    continue;
                };
                if bound.interface.arguments.len() != arity
                    || bound
                        .interface
                        .arguments
                        .iter()
                        .any(|a| !matches!(a, TypeArgument::Type(_)))
                {
                    resolution.diagnostics.push(error(
                        5,
                        format!("interface '{name}' expects {arity} type argument(s)"),
                        Some(bound.interface.span),
                    ));
                }
            }
            let ItemKind::Extension {
                target,
                interface,
                associated_types,
                methods,
                ..
            } = &item.kind
            else {
                continue;
            };
            let mut base = interface.clone();
            base.arguments.clear();
            let canonical = canonical_type(project, resolution, module, &imports, &base);
            let built_in_interface = interface.path.len() == 1
                && (matches!(
                    interface.path[0].as_str(),
                    "i8" | "i16"
                        | "i32"
                        | "i64"
                        | "u8"
                        | "u16"
                        | "u32"
                        | "u64"
                        | "f32"
                        | "f64"
                        | "bool"
                        | "string"
                        | "char"
                ) || templates::lookup_type(interface).is_some());
            if built_in_interface {
                resolution.diagnostics.push(error(
                    8,
                    format!(
                        "extension constraint '{}' is not a declared interface",
                        interface.path.join("::")
                    ),
                    Some(interface.span),
                ));
                continue;
            }
            let Some((interface_module, interface_name)) = split(&canonical, project) else {
                resolution.diagnostics.push(error(
                    8,
                    format!(
                        "extension constraint '{}' is not a declared interface",
                        interface.path.join("::")
                    ),
                    Some(interface.span),
                ));
                continue;
            };
            let declaration = resolution
                .modules
                .get(&interface_module)
                .and_then(|source| {
                    source
                        .syntax
                        .items
                        .iter()
                        .find_map(|item| match &item.kind {
                            ItemKind::Interface {
                                name,
                                associated_types: required_associated,
                                methods,
                                generic_parameters,
                                ..
                            } if name == &interface_name => {
                                Some((required_associated, methods, generic_parameters))
                            }
                            _ => None,
                        })
                });
            let Some((required_associated, required_methods, parameters)) = declaration else {
                let is_type = resolution
                    .modules
                    .get(&interface_module)
                    .is_some_and(|source| {
                        source.syntax.items.iter().any(|item| {
                            matches!(&item.kind, ItemKind::Type { name, .. } if name == &interface_name)
                        })
                    });
                resolution.diagnostics.push(error(
                    8,
                    if is_type {
                        format!("extension constraint '{interface_module}::{interface_name}' is a type, not an interface")
                    } else {
                        format!("extension constraint '{}' is not a declared interface", interface.path.join("::"))
                    },
                    Some(interface.span),
                ));
                continue;
            };
            if parameters.len() != interface.arguments.len()
                || interface
                    .arguments
                    .iter()
                    .any(|arg| !matches!(arg, TypeArgument::Type(_)))
            {
                resolution.diagnostics.push(error(
                    5,
                    format!(
                        "interface '{interface_name}' expects {} type argument(s)",
                        parameters.len()
                    ),
                    Some(interface.span),
                ));
                continue;
            }
            let mut interface_imports = module_imports(resolution, &interface_module, project);
            for (parameter, argument) in parameters.iter().zip(&interface.arguments) {
                if let TypeArgument::Type(ty) = argument {
                    interface_imports.insert(
                        parameter.name.clone(),
                        canonical_type(project, resolution, module, &imports, ty),
                    );
                }
            }
            let mut associated_map = BTreeMap::new();
            for binding in associated_types {
                if associated_map.contains_key(&binding.name) {
                    resolution.diagnostics.push(error(
                        5,
                        format!("duplicate associated type binding '{}'", binding.name),
                        Some(binding.span),
                    ));
                    continue;
                }
                if !required_associated.contains(&binding.name) {
                    resolution.diagnostics.push(error(
                        5,
                        format!(
                            "associated type '{}' is not declared by interface '{}::{}'",
                            binding.name, interface_module, interface_name
                        ),
                        Some(binding.span),
                    ));
                    continue;
                }
                if let Some(ty) = &binding.ty {
                    associated_map.insert(
                        binding.name.clone(),
                        canonical_type(project, resolution, module, &imports, ty),
                    );
                }
            }
            for name in required_associated {
                if !associated_map.contains_key(name) {
                    resolution.diagnostics.push(error(
                        5,
                        format!("extension is missing associated type binding '{name}'"),
                        Some(item.span),
                    ));
                }
            }
            for required in required_methods {
                let kind = if required.constant {
                    "constant"
                } else {
                    "method"
                };
                match methods.iter().find(|method| method.name == required.name) {
                    None => resolution.diagnostics.push(error(
                        5,
                        format!("extension is missing interface {kind} '{}'", required.name),
                        Some(item.span),
                    )),
                    Some(actual)
                        if actual.constant != required.constant
                            || actual.receiver != required.receiver
                            || !generic_method_parameters_match(
                                project,
                                resolution,
                                module,
                                &imports,
                                actual,
                                &interface_module,
                                &interface_imports,
                                required,
                            )
                            || actual.parameters.len() != required.parameters.len()
                            || actual.parameters.iter().zip(&required.parameters).any(
                                |(left, right)| {
                                    left.access != right.access
                                        || left.mutable != right.mutable
                                        || canonical_method_type(
                                            project, resolution, module, &imports, &left.ty, actual,
                                        ) != canonical_interface_type(
                                            project,
                                            resolution,
                                            &interface_module,
                                            &interface_imports,
                                            &normalize_method_type(&right.ty, required),
                                            target,
                                            module,
                                            &imports,
                                            &associated_map,
                                        )
                                },
                            )
                            || actual
                                .result
                                .as_ref()
                                .zip(required.result.as_ref())
                                .is_some_and(|(left, right)| {
                                    canonical_method_type(
                                        project, resolution, module, &imports, left, actual,
                                    ) != canonical_interface_type(
                                        project,
                                        resolution,
                                        &interface_module,
                                        &interface_imports,
                                        &normalize_method_type(right, required),
                                        target,
                                        module,
                                        &imports,
                                        &associated_map,
                                    )
                                })
                            || actual.result.is_some() != required.result.is_some() =>
                    {
                        resolution.diagnostics.push(error(
                            5,
                            format!(
                                "extension {kind} '{}' does not match interface '{}::{}' declared here",
                                required.name, interface_module, interface_name
                            ),
                            Some(actual.span),
                        ));
                    }
                    Some(_) => {}
                }
            }
            for extra in methods {
                if !required_methods
                    .iter()
                    .any(|required| required.name == extra.name)
                {
                    resolution.diagnostics.push(error(
                        5,
                        format!(
                            "extension method '{}' is not declared by interface '{}::{}'",
                            extra.name, interface_module, interface_name
                        ),
                        Some(extra.span),
                    ));
                }
            }
        }
    }
}

fn canonical_type(
    project: &ModuleIndex<'_>,
    resolution: &Resolution,
    module: &str,
    imports: &BTreeMap<String, String>,
    ty: &memobits_syntax::Type,
) -> String {
    const BUILTINS: &[&str] = &[
        "i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64", "f32", "f64", "bool", "string",
        "char",
    ];
    canonical_type_inner(
        project,
        resolution,
        module,
        imports,
        ty,
        &mut BTreeSet::new(),
        BUILTINS,
    )
}

fn canonical_interface_type(
    project: &ModuleIndex<'_>,
    resolution: &Resolution,
    module: &str,
    imports: &BTreeMap<String, String>,
    ty: &memobits_syntax::Type,
    target: &memobits_syntax::Type,
    target_module: &str,
    target_imports: &BTreeMap<String, String>,
    associated: &BTreeMap<String, String>,
) -> String {
    if ty.path.as_slice() == ["Self"] && ty.arguments.is_empty() {
        canonical_type(project, resolution, target_module, target_imports, target)
    } else if ty.path.len() == 1 && ty.arguments.is_empty() {
        associated
            .get(&ty.path[0])
            .cloned()
            .unwrap_or_else(|| canonical_type(project, resolution, module, imports, ty))
    } else {
        // Resolve Self in the implementor's scope, even below a list, tuple,
        // option or function type. Other names belong to the interface.
        let mut scope = imports.clone();
        scope.insert(
            "Self".into(),
            canonical_type(project, resolution, target_module, target_imports, target),
        );
        canonical_type(project, resolution, module, &scope, ty)
    }
}

fn method_generic_maps(
    method: &InterfaceMethod,
) -> (BTreeMap<String, String>, BTreeMap<String, String>) {
    let mut types = BTreeMap::new();
    let mut consts = BTreeMap::new();
    for (index, parameter) in method.generic_parameters.iter().enumerate() {
        match &parameter.kind {
            GenericParameterKind::Type => {
                let marker = format!("\0method-type-{index}");
                types.insert(parameter.name.clone(), marker.clone());
            }
            GenericParameterKind::Const(_) => {
                let marker = format!("\0method-const-{index}");
                consts.insert(parameter.name.clone(), marker.clone());
            }
        }
    }
    (types, consts)
}

fn normalize_method_type(ty: &Type, method: &InterfaceMethod) -> Type {
    let (types, consts) = method_generic_maps(method);
    let mut normalized = ty.clone();
    normalize_method_type_in_place(&mut normalized, &types, &consts);
    normalized
}

fn normalize_method_type_in_place(
    ty: &mut Type,
    types: &BTreeMap<String, String>,
    consts: &BTreeMap<String, String>,
) {
    if ty.path.len() == 1 {
        if let Some(marker) = types.get(&ty.path[0]) {
            ty.path[0] = marker.clone();
        }
    }
    for argument in &mut ty.arguments {
        match argument {
            TypeArgument::Type(inner) => normalize_method_type_in_place(inner, types, consts),
            TypeArgument::TupleField { ty, .. } => {
                normalize_method_type_in_place(ty, types, consts)
            }
            TypeArgument::Reference { referent, .. } => {
                normalize_method_type_in_place(referent, types, consts)
            }
            TypeArgument::Const(name) => {
                if let Some(marker) = consts.get(name) {
                    *name = marker.clone();
                }
            }
            TypeArgument::Integer(_) => {}
        }
    }
}

fn canonical_method_type(
    project: &ModuleIndex<'_>,
    resolution: &Resolution,
    module: &str,
    imports: &BTreeMap<String, String>,
    ty: &Type,
    method: &InterfaceMethod,
) -> String {
    let normalized = normalize_method_type(ty, method);
    canonical_type(project, resolution, module, imports, &normalized)
}

fn generic_method_parameters_match(
    project: &ModuleIndex<'_>,
    resolution: &Resolution,
    actual_module: &str,
    actual_imports: &BTreeMap<String, String>,
    actual: &InterfaceMethod,
    required_module: &str,
    required_imports: &BTreeMap<String, String>,
    required: &InterfaceMethod,
) -> bool {
    if actual.generic_parameters.len() != required.generic_parameters.len() {
        return false;
    }
    for (actual_parameter, required_parameter) in actual
        .generic_parameters
        .iter()
        .zip(&required.generic_parameters)
    {
        match (&actual_parameter.kind, &required_parameter.kind) {
            (GenericParameterKind::Type, GenericParameterKind::Type) => {}
            (GenericParameterKind::Const(actual_ty), GenericParameterKind::Const(required_ty)) => {
                if canonical_method_type(
                    project,
                    resolution,
                    actual_module,
                    actual_imports,
                    actual_ty,
                    actual,
                ) != canonical_method_type(
                    project,
                    resolution,
                    required_module,
                    required_imports,
                    required_ty,
                    required,
                ) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    let mut actual_bounds = actual
        .bounds
        .iter()
        .map(|bound| {
            let (root, suffix) = bound
                .parameter
                .split_once("::")
                .unwrap_or((&bound.parameter, ""));
            let index = actual
                .generic_parameters
                .iter()
                .position(|parameter| parameter.name == root);
            let parameter = index.map_or_else(
                || bound.parameter.clone(),
                |index| format!("#{index}{suffix}"),
            );
            (
                parameter,
                canonical_method_type(
                    project,
                    resolution,
                    actual_module,
                    actual_imports,
                    &bound.interface,
                    actual,
                ),
            )
        })
        .collect::<Vec<_>>();
    let mut required_bounds = required
        .bounds
        .iter()
        .map(|bound| {
            let (root, suffix) = bound
                .parameter
                .split_once("::")
                .unwrap_or((&bound.parameter, ""));
            let index = required
                .generic_parameters
                .iter()
                .position(|parameter| parameter.name == root);
            let parameter = index.map_or_else(
                || bound.parameter.clone(),
                |index| format!("#{index}{suffix}"),
            );
            (
                parameter,
                canonical_method_type(
                    project,
                    resolution,
                    required_module,
                    required_imports,
                    &bound.interface,
                    required,
                ),
            )
        })
        .collect::<Vec<_>>();
    actual_bounds.sort();
    required_bounds.sort();
    actual_bounds == required_bounds
}

fn canonical_type_inner(
    project: &ModuleIndex<'_>,
    resolution: &Resolution,
    module: &str,
    imports: &BTreeMap<String, String>,
    ty: &memobits_syntax::Type,
    seen: &mut BTreeSet<String>,
    builtins: &[&str],
) -> String {
    if ty.path.is_empty() {
        return "<invalid-type>".into();
    }
    if ty.path.len() == 1 && ty.path[0].starts_with("\0method-type-") {
        return ty.path[0].clone();
    }
    if ty.path.as_slice() == ["\0tuple"] {
        let elements = ty
            .arguments
            .iter()
            .map(|argument| match argument {
                TypeArgument::Type(element) => canonical_type_inner(
                    project, resolution, module, imports, element, seen, builtins,
                ),
                TypeArgument::TupleField { ty, .. } => {
                    canonical_type_inner(project, resolution, module, imports, ty, seen, builtins)
                }
                _ => "<invalid-tuple-element>".into(),
            })
            .collect::<Vec<_>>();
        return format!("tuple({})", elements.join(","));
    }
    if ty.path.as_slice() == ["\0unit"] {
        return "Unit".into();
    }
    if ty.path.first().is_some_and(|part| part == "\0fn") {
        let parts = ty
            .arguments
            .iter()
            .map(|argument| match argument {
                TypeArgument::Type(element) => canonical_type_inner(
                    project, resolution, module, imports, element, seen, builtins,
                ),
                TypeArgument::Reference {
                    access, referent, ..
                } => format!(
                    "{access:?} {}",
                    canonical_type_inner(
                        project, resolution, module, imports, referent, seen, builtins
                    )
                ),
                _ => "<invalid-function-type>".into(),
            })
            .collect::<Vec<_>>();
        let var = if ty.path.len() > 1 { "var " } else { "" };
        return format!("{var}fn({})", parts.join(","));
    }
    if ty.path.as_slice() == ["\0record"] {
        let mut fields = ty
            .arguments
            .iter()
            .map(|argument| match argument {
                TypeArgument::TupleField {
                    label: Some(label),
                    ty,
                } => (
                    label.clone(),
                    canonical_type_inner(project, resolution, module, imports, ty, seen, builtins),
                ),
                _ => ("<invalid-field>".into(), "<invalid-type>".into()),
            })
            .collect::<Vec<_>>();
        fields.sort_by(|left, right| left.0.cmp(&right.0));
        return format!(
            "record{{{}}}",
            fields
                .into_iter()
                .map(|(label, ty)| format!("{label}:{ty}"))
                .collect::<Vec<_>>()
                .join(",")
        );
    }
    if ty.path.first().is_some_and(|part| part == "\0enum") {
        return format!(
            "anonymous-enum({}:{}:{})",
            ty.span.source.0, ty.span.start, ty.span.end
        );
    }
    let mut path = if ty.path.as_slice() == ["string"] {
        "String".to_owned()
    } else if ty.path.len() == 1
        && (builtins.contains(&ty.path[0].as_str()) || templates::lookup_type(ty).is_some())
    {
        ty.path.join("::")
    } else if let Some(import) = imports.get(&ty.path[0]) {
        if ty.path.len() == 1 {
            import.clone()
        } else {
            format!("{import}::{}", ty.path[1..].join("::"))
        }
    } else if ty.path.len() == 1 {
        format!("{module}::{}", ty.path[0])
    } else {
        ty.path.join("::")
    };
    path = path.strip_prefix("self::").unwrap_or(&path).to_owned();
    let generic_path = if ty.arguments.is_empty() {
        path.clone()
    } else {
        let arguments = ty
            .arguments
            .iter()
            .map(|argument| match argument {
                TypeArgument::Type(ty) => {
                    canonical_type_inner(project, resolution, module, imports, ty, seen, builtins)
                }
                TypeArgument::TupleField { label, ty } => format!(
                    "{}{}",
                    label
                        .as_ref()
                        .map_or_else(String::new, |label| format!("{label}:")),
                    canonical_type_inner(project, resolution, module, imports, ty, seen, builtins)
                ),
                TypeArgument::Reference {
                    access, referent, ..
                } => format!(
                    "{access:?} {}",
                    canonical_type_inner(
                        project, resolution, module, imports, referent, seen, builtins
                    )
                ),
                TypeArgument::Integer(integer) => integer.raw.clone(),
                TypeArgument::Const(name) => name.clone(),
            })
            .collect::<Vec<_>>()
            .join(",");
        format!("{path}<{arguments}>")
    };
    if !ty.arguments.is_empty()
        || builtins.contains(&ty.path[0].as_str())
        || templates::lookup_type(ty).is_some()
    {
        return generic_path;
    }
    let Some((target_module, target_name)) = split(&path, project) else {
        return generic_path;
    };
    let key = format!("{target_module}::{target_name}");
    if !seen.insert(key.clone()) {
        return generic_path;
    }
    let alias = resolution.modules.get(&target_module).and_then(|source| {
        source
            .syntax
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Type {
                    name,
                    definition: TypeDefinition::Alias(target),
                    ..
                } if name == &target_name => Some((
                    module_imports(resolution, &target_module, project),
                    target.clone(),
                )),
                _ => None,
            })
    });
    if let Some((alias_imports, target)) = alias {
        let canonical = canonical_type_inner(
            project,
            resolution,
            &target_module,
            &alias_imports,
            &target,
            seen,
            builtins,
        );
        seen.remove(&key);
        return canonical;
    }
    seen.remove(&key);
    generic_path
}

fn module_imports(
    resolution: &Resolution,
    module: &str,
    project: &ModuleIndex<'_>,
) -> BTreeMap<String, String> {
    resolution.modules[module]
        .syntax
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Use { path, alias, .. }
                if !(path.len() == 1 && project.position(&path[0]).is_some()) =>
            {
                alias
                    .as_ref()
                    .or(path.last())
                    .map(|name| (name.clone(), path.join("::")))
            }
            _ => None,
        })
        .chain(
            resolution
                .module_preludes
                .get(module)
                .into_iter()
                .flatten()
                .map(|(alias, path)| (alias.clone(), path.clone())),
        )
        .collect()
}
