use crate::graph::{
    package_key, BinaryPackageArtifact, BinaryPackageExport, BinaryPackageTypeExport,
    PackageDependency, PackageIdentity, PackageNode,
};
use std::collections::BTreeMap;

pub(crate) fn package_abi_contains_list(ty: &memobits_package_abi::ValueType) -> bool {
    ty.contains_list()
}

pub(crate) fn package_abi_type_name(
    ty: &memobits_package_abi::ValueType,
    namespace: &str,
) -> String {
    use memobits_package_abi::ValueType;
    match ty {
        ValueType::Unit => "()".into(),
        ValueType::String => "string".into(),
        ValueType::List(element) => format!("List<{}>", package_abi_type_name(element, namespace)),
        ValueType::Array { element, length } => {
            format!(
                "array<{}, {length}>",
                package_abi_type_name(element, namespace)
            )
        }
        ValueType::Record { module, name }
        | ValueType::BorrowedStringOptionRecord { module, name, .. } => {
            if module.is_empty() {
                format!("{namespace}::{name}")
            } else {
                format!("{namespace}::{module}::{name}")
            }
        }
        ValueType::Enum { module, name }
        | ValueType::BorrowedStringOptionEnum { module, name, .. } => {
            if module.is_empty() {
                format!("{namespace}::{name}")
            } else {
                format!("{namespace}::{module}::{name}")
            }
        }
        ValueType::BorrowedStringOption { .. } => "(borrow string)?".into(),
        ValueType::BorrowedStringOptionChain { depth, .. } => {
            format!(
                "{}(borrow string)?{}",
                "(".repeat(*depth as usize - 1),
                ")?".repeat(*depth as usize - 1)
            )
        }
        ValueType::BorrowedStringOptionArray { depth, length, .. } => {
            let mut element = "(borrow string)?".to_owned();
            for _ in 1..*depth {
                element = format!("({element})?");
            }
            format!("array<{element}, {length}>")
        }
        ValueType::BorrowedStringOptionField { depth } => format!(
            "{}borrow string{}",
            "(".repeat(*depth as usize),
            ")?".repeat(*depth as usize)
        ),
        ValueType::Bool => "bool".into(),
        ValueType::Char => "char".into(),
        ValueType::I8 => "i8".into(),
        ValueType::I16 => "i16".into(),
        ValueType::I32 => "i32".into(),
        ValueType::I64 => "i64".into(),
        ValueType::U8 => "u8".into(),
        ValueType::U16 => "u16".into(),
        ValueType::U32 => "u32".into(),
        ValueType::U64 => "u64".into(),
        ValueType::F32 => "f32".into(),
        ValueType::F64 => "f64".into(),
    }
}

pub(crate) fn append_record_source(
    sources: &mut BTreeMap<String, String>,
    declared: &mut std::collections::BTreeSet<String>,
    namespace: &str,
    _record: &memobits_package_abi::PackageType,
    types: &[memobits_package_abi::PackageType],
) {
    for record in types {
        let identity = format!("{namespace}::{}::{}", record.module, record.name);
        if !declared.insert(identity) {
            continue;
        }
        let module_name = if record.module.is_empty() {
            namespace.to_owned()
        } else {
            format!("{namespace}::{}", record.module)
        };
        let source = sources.entry(module_name).or_default();
        if record.fields.iter().any(|field| field.ty.contains_list())
            && !source.contains("use alloc::List;")
        {
            source.push_str("use alloc::List;\n");
        }
        source.push_str(&format!(
            "pub type {} {{ {} }}\n",
            record.name,
            record
                .fields
                .iter()
                .map(|field| format!(
                    "{}{}: {}",
                    if field.public { "pub " } else { "" },
                    field.name,
                    package_abi_type_name(&field.ty, namespace)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
}

pub(crate) fn append_enum_source(
    sources: &mut BTreeMap<String, String>,
    declared: &mut std::collections::BTreeSet<String>,
    namespace: &str,
    _enumeration: &memobits_package_abi::PackageEnum,
    enums: &[memobits_package_abi::PackageEnum],
) {
    for enumeration in enums {
        let identity = format!("{namespace}::{}::{}", enumeration.module, enumeration.name);
        if !declared.insert(identity) {
            continue;
        }
        let module_name = if enumeration.module.is_empty() {
            namespace.to_owned()
        } else {
            format!("{namespace}::{}", enumeration.module)
        };
        let source = sources.entry(module_name).or_default();
        if enumeration
            .variants
            .iter()
            .flat_map(|variant| &variant.fields)
            .any(|field| field.ty.contains_list())
            && !source.contains("use alloc::List;")
        {
            source.push_str("use alloc::List;\n");
        }
        source.push_str(&format!(
            "pub type {} [ {} ]\n",
            enumeration.name,
            enumeration
                .variants
                .iter()
                .map(|variant| {
                    if variant.fields.is_empty() {
                        variant.name.clone()
                    } else {
                        format!(
                            "{}({})",
                            variant.name,
                            variant
                                .fields
                                .iter()
                                .map(|field| package_abi_type_name(&field.ty, namespace))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    }
                })
                .collect::<Vec<_>>()
                .join(", ")
        ));
    }
}

pub(crate) fn append_binary_exports(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<BinaryPackageExport>,
) {
    for (alias, dependency) in &node.dependencies {
        let child_namespace = if namespace.is_empty() {
            alias.clone()
        } else {
            format!("{namespace}::{alias}")
        };
        match dependency {
            PackageDependency::Source { package, .. } => {
                append_binary_exports(package, &child_namespace, output);
            }
            PackageDependency::Binary {
                imports, interface, ..
            } => {
                let package = PackageIdentity {
                    name: interface.package.name.clone(),
                    version: interface.package.version.clone(),
                };
                for export in &interface.exports {
                    if imports.is_empty() || imports.iter().any(|target| target == &export.target) {
                        output.push(BinaryPackageExport {
                            dependency_alias: child_namespace.clone(),
                            export_alias: export.alias.clone(),
                            path: format!("{child_namespace}::{}", export.target),
                            package: package.clone(),
                            wasm_module: format!("memobits:package:{}", package_key(&package)),
                            signature: export.signature.clone(),
                            types: interface.types.clone(),
                            enums: interface.enums.clone(),
                        });
                    }
                }
            }
        }
    }
}

pub(crate) fn append_binary_type_exports(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<BinaryPackageTypeExport>,
) {
    for (alias, dependency) in &node.dependencies {
        let child_namespace = if namespace.is_empty() {
            alias.clone()
        } else {
            format!("{namespace}::{alias}")
        };
        match dependency {
            PackageDependency::Source { package, .. } => {
                append_binary_type_exports(package, &child_namespace, output);
            }
            PackageDependency::Binary {
                imports, interface, ..
            } => {
                let package = PackageIdentity {
                    name: interface.package.name.clone(),
                    version: interface.package.version.clone(),
                };
                for export in &interface.type_exports {
                    if imports.is_empty() || imports.iter().any(|target| target == &export.target) {
                        let (module, name) = export
                            .target
                            .rsplit_once("::")
                            .unwrap_or(("", export.target.as_str()));
                        let record = interface
                            .types
                            .iter()
                            .find(|record| record.module == module && record.name == name)
                            .cloned();
                        let enumeration = interface
                            .enums
                            .iter()
                            .find(|enumeration| {
                                enumeration.module == module && enumeration.name == name
                            })
                            .cloned();
                        if record.is_none() && enumeration.is_none() {
                            continue;
                        }
                        output.push(BinaryPackageTypeExport {
                            dependency_alias: child_namespace.clone(),
                            export_alias: export.alias.clone(),
                            path: format!("{child_namespace}::{}", export.target),
                            package: package.clone(),
                            wasm_module: format!("memobits:package:{}", package_key(&package)),
                            record,
                            enumeration,
                            types: interface.types.clone(),
                            enums: interface.enums.clone(),
                        });
                    }
                }
            }
        }
    }
}

pub(crate) fn append_binary_artifacts(
    node: &PackageNode,
    namespace: &str,
    output: &mut Vec<BinaryPackageArtifact>,
) {
    for (alias, dependency) in &node.dependencies {
        let child_namespace = if namespace.is_empty() {
            alias.clone()
        } else {
            format!("{namespace}::{alias}")
        };
        match dependency {
            PackageDependency::Source { package, .. } => {
                append_binary_artifacts(package, &child_namespace, output);
            }
            PackageDependency::Binary {
                path,
                bytes,
                external,
                imports,
                interface,
                ..
            } => {
                let package = PackageIdentity {
                    name: interface.package.name.clone(),
                    version: interface.package.version.clone(),
                };
                let mut selected_exports = interface
                    .exports
                    .iter()
                    .filter(|export| {
                        imports.is_empty() || imports.iter().any(|target| target == &export.target)
                    })
                    .map(|export| export.alias.clone())
                    .collect::<Vec<_>>();
                selected_exports.sort();
                append_bundled_binary_artifact(
                    output,
                    BinaryPackageArtifact {
                        dependency_alias: child_namespace.clone(),
                        aliases: vec![child_namespace.clone()],
                        wasm_module: format!("memobits:package:{}", package_key(&package)),
                        selected_exports,
                        external: *external,
                        bytes: bytes.clone(),
                        artifact_path: Some(path.clone()),
                    },
                );
            }
        }
    }
}

fn append_bundled_binary_artifact(
    output: &mut Vec<BinaryPackageArtifact>,
    artifact: BinaryPackageArtifact,
) {
    let embedded = memobits_package_abi::bundled_dependencies(&artifact.bytes)
        .expect("binary artifacts are validated when the package graph loads");
    output.push(artifact);
    for dependency in embedded {
        let dependency_alias = dependency
            .module
            .strip_prefix("memobits:package:")
            .unwrap_or(&dependency.module)
            .to_owned();
        append_bundled_binary_artifact(
            output,
            BinaryPackageArtifact {
                aliases: vec![dependency_alias.clone()],
                dependency_alias,
                wasm_module: dependency.module,
                selected_exports: dependency.exports,
                external: false,
                bytes: dependency.wasm,
                artifact_path: None,
            },
        );
    }
}
