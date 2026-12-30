use super::*;
use std::time::{SystemTime, UNIX_EPOCH};
use std::{
    fs,
    path::{Path, PathBuf},
};

fn wasm_for_interface(interface: &memobits_package_abi::PackageInterface) -> Vec<u8> {
    wasm_for_interface_with_extra_export(interface, None)
}

fn wasm_for_interface_with_extra_export(
    interface: &memobits_package_abi::PackageInterface,
    extra_export: Option<&str>,
) -> Vec<u8> {
    use memobits_package_abi::ValueType;
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
        Module as WasmModule, TypeSection, ValType,
    };

    let export = &interface.exports[0];
    let to_wasm = |ty: ValueType| match ty {
        ValueType::Unit
        | ValueType::String
        | ValueType::List(_)
        | ValueType::Array { .. }
        | ValueType::Record { .. }
        | ValueType::Enum { .. }
        | ValueType::BorrowedStringOption { .. }
        | ValueType::BorrowedStringOptionChain { .. }
        | ValueType::BorrowedStringOptionField { .. }
        | ValueType::BorrowedStringOptionRecord { .. }
        | ValueType::BorrowedStringOptionArray { .. }
        | ValueType::BorrowedStringOptionEnum { .. }
        | ValueType::Bool
        | ValueType::Char
        | ValueType::I8
        | ValueType::I16
        | ValueType::I32
        | ValueType::U8
        | ValueType::U16
        | ValueType::U32 => ValType::I32,
        ValueType::I64 | ValueType::U64 => ValType::I64,
        ValueType::F32 => ValType::F32,
        ValueType::F64 => ValType::F64,
    };
    let mut parameters = export
        .signature
        .parameters
        .iter()
        .map(|parameter| match parameter.access {
            memobits_package_abi::ParameterAccess::Owned => to_wasm(parameter.ty.clone()),
            memobits_package_abi::ParameterAccess::Borrow
            | memobits_package_abi::ParameterAccess::Share => ValType::I32,
        })
        .collect::<Vec<_>>();
    let result_type = export.signature.result.clone();
    if result_type
        .as_ref()
        .is_some_and(ValueType::is_owned_aggregate)
    {
        parameters.push(ValType::I32);
        if result_type.as_ref().is_some_and(|ty| {
            ty.borrowed_string_option().is_some()
                || ty.borrowed_string_record().is_some()
                || ty.borrowed_string_array().is_some()
                || ty.borrowed_string_enum().is_some()
        }) {
            parameters.push(ValType::I32);
        }
    }
    let results = if result_type
        .as_ref()
        .is_some_and(ValueType::is_owned_aggregate)
    {
        Vec::new()
    } else {
        result_type.map(to_wasm).into_iter().collect::<Vec<_>>()
    };
    let mut module = WasmModule::new();
    let mut types = TypeSection::new();
    types.ty().function(parameters.clone(), results.clone());
    module.section(&types);
    let mut functions = FunctionSection::new();
    functions.function(0);
    module.section(&functions);
    let mut exports = ExportSection::new();
    exports.export(&export.alias, ExportKind::Func, 0);
    if let Some(extra_export) = extra_export {
        exports.export(extra_export, ExportKind::Func, 0);
    }
    module.section(&exports);
    let mut body = Function::new([]);
    if let Some(result) = results.first() {
        if parameters.first() == Some(result) {
            body.instruction(&Instruction::LocalGet(0));
        } else {
            match result {
                ValType::I32 => {
                    body.instruction(&Instruction::I32Const(0));
                }
                ValType::I64 => {
                    body.instruction(&Instruction::I64Const(0));
                }
                ValType::F32 => {
                    body.instruction(&Instruction::F32Const(0.0.into()));
                }
                ValType::F64 => {
                    body.instruction(&Instruction::F64Const(0.0.into()));
                }
                _ => unreachable!(),
            }
        }
    }
    body.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&body);
    module.section(&code);
    module.finish()
}

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let unique = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path =
            std::env::temp_dir().join(format!("memobits-project-{}-{unique}", std::process::id()));
        fs::create_dir_all(&path).unwrap();
        Self(path)
    }

    fn project(&self, path: &str, name: &str, extra: &str) -> PathBuf {
        let root = self.0.join(path);
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(
            root.join("project.toml"),
            format!("[package]\nname='{name}'\n[host.cli]\nentry='main::run'\n{extra}"),
        )
        .unwrap();
        fs::write(root.join("src/main.mb"), "fn run() {}\n").unwrap();
        root
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn memory_policy_is_checked_before_loading_files() {
    use memobits_package_abi::artifact::Memory::*;
    for (kind, external, expected) in [
        ("source", false, Internal),
        ("source", true, Isolated),
        ("binary", false, Isolated),
        ("binary", true, Isolated),
    ] {
        let text = format!("[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.math]\ntype='{kind}'\npath='math'\nimport=[]\nexternal={external}\n");
        for suffix in [
            "",
            "memory='auto'",
            "memory='isolated'",
            "memory='internal'",
            "memory='mixed'",
        ] {
            let m = Manifest::parse(&format!("{text}{suffix}"));
            if suffix == "memory='mixed'" || (suffix == "memory='internal'" && expected == Isolated)
            {
                assert!(m.is_err());
            } else {
                assert_eq!(
                    m.unwrap().dependencies["math"].resolved_memory(),
                    if suffix == "memory='isolated'" {
                        Isolated
                    } else {
                        expected
                    }
                );
            }
        }
    }
}

#[test]
fn mandatory_dependency_fields_and_defaults() {
    let text = "[package]\nname='demo'\n[host.cli]\nentry='main::run'\n[dependencies.math]\ntype='binary'\npath='math.wasm'\nimport=[]\n";
    let m = Manifest::parse(text).unwrap();
    assert_eq!(m.package.src, Path::new("./src"));
    assert!(!m.dependencies["math"].external);
    for field in ["type='binary'\n", "path='math.wasm'\n", "import=[]\n"] {
        assert!(Manifest::parse(&text.replace(field, "")).is_err());
    }
}
#[test]
fn dependency_imports_accept_qualified_names() {
    let text = "[package]\nname='demo'\n[host.cli]\nentry='main::run'\n[dependencies.math]\ntype='binary'\npath='math.wasm'\nimport=['cmp::Compare']\n";
    assert!(Manifest::parse(text).is_ok());
    assert!(Manifest::parse(&text.replace("cmp::Compare", "cmp::")).is_err());
    assert!(Manifest::parse(&text.replace("binary", "unknown")).is_err());
}

#[test]
fn loads_local_source_and_binary_dependency_nodes() {
    let temp = TempDir::new();
    let dependency = temp.project(
        "geometry",
        "geometry",
        "[exports]\nPoint='math::Point'\n\
             [dependencies.units]\ntype='source'\npath='../units'\nimport=[]\n",
    );
    fs::write(dependency.join("src/math.mb"), "pub type Point = i32;\n").unwrap();
    temp.project("units", "units", "");
    let binary = temp.0.join("codec.wasm");
    let interface = memobits_package_abi::PackageInterface::new(
        memobits_package_abi::PackageIdentity {
            name: "codec".into(),
            version: Some("2.1".into()),
        },
        vec![memobits_package_abi::PackageExport {
            alias: "encode".into(),
            target: "codec::encode".into(),
            signature: memobits_package_abi::FunctionSignature {
                parameters: vec![memobits_package_abi::Parameter {
                    access: memobits_package_abi::ParameterAccess::Owned,
                    ty: memobits_package_abi::ValueType::U32,
                }],
                result: Some(memobits_package_abi::ValueType::U32),
            },
        }],
    )
    .unwrap();
    let wasm = wasm_for_interface(&interface);
    assert!(interface.validate_wasm(&wasm).is_ok());
    let wasm_with_unlisted_export = wasm_for_interface_with_extra_export(&interface, Some("debug"));
    assert!(interface
        .validate_wasm(&wasm_with_unlisted_export)
        .unwrap_err()
        .to_string()
        .contains("missing from the package interface"));
    fs::write(&binary, interface.append_to_wasm(&wasm).unwrap()).unwrap();
    let root = temp.project(
        "app",
        "app",
        "[dependencies.geometry]\ntype='source'\npath='../geometry'\nimport=['math::Point']\n\
             [dependencies.codec]\ntype='binary'\npath='../codec.wasm'\nimport=[]\nexternal=true\n",
    );
    let project = Project::load(&root, None).unwrap();
    let graph = PackageGraph::load(project).unwrap();
    let PackageDependency::Source {
        package, imports, ..
    } = &graph.root.dependencies["geometry"]
    else {
        panic!("expected source dependency");
    };
    assert_eq!(package.project.manifest.package.name, "geometry");
    assert_eq!(imports, &["math::Point"]);
    let PackageDependency::Binary {
        path,
        imports,
        external,
        interface,
        ..
    } = &graph.root.dependencies["codec"]
    else {
        panic!("expected binary dependency");
    };
    assert_eq!(path, &fs::canonicalize(binary).unwrap());
    assert!(imports.is_empty());
    assert!(*external);
    assert_eq!(interface.package.name, "codec");
    assert_eq!(interface.package.version.as_deref(), Some("2.1"));
    assert_eq!(interface.exports[0].target, "codec::encode");
    let compilation = graph.compilation();
    assert_eq!(compilation.binary_exports.len(), 1);
    assert_eq!(compilation.binary_exports[0].dependency_alias, "codec");
    assert_eq!(compilation.binary_exports[0].path, "codec::codec::encode");
    assert_eq!(compilation.binary_exports[0].package.name, "codec");
    assert_eq!(
        compilation.binary_exports[0].signature.result,
        Some(memobits_package_abi::ValueType::U32)
    );
    assert!(dependency.is_dir());

    let source_module = graph
        .source_modules()
        .into_iter()
        .find(|module| module.name == "geometry::math")
        .unwrap();
    assert_eq!(source_module.package.name, "geometry");
    assert_eq!(
        source_module.path,
        fs::canonicalize(dependency.join("src/math.mb")).unwrap()
    );
    let transitive_module = graph
        .source_modules()
        .into_iter()
        .find(|module| module.name == "geometry::units::main")
        .unwrap();
    assert_eq!(transitive_module.package.name, "units");
    assert_eq!(
        graph.source_exports(),
        vec![SourcePackageExport {
            dependency_alias: "geometry".into(),
            export_alias: "Point".into(),
            path: "geometry::math::Point".into(),
            package: PackageIdentity {
                name: "geometry".into(),
                version: None,
            },
        }]
    );
    let compilation = graph.compilation();
    assert_eq!(
        compilation
            .exports
            .get("geometry::Point")
            .map(String::as_str),
        Some("geometry::math::Point")
    );
    assert_eq!(
        compilation
            .package_for_module
            .get("geometry::math")
            .map(String::as_str),
        Some("geometry")
    );
    assert_eq!(
        compilation
            .namespace_for_module
            .get("geometry::units::main")
            .map(String::as_str),
        Some("geometry::units")
    );
    assert_eq!(
        compilation
            .project
            .modules
            .iter()
            .map(|module| module.name.as_str())
            .collect::<Vec<_>>(),
        [
            "codec::codec",
            "geometry::main",
            "geometry::math",
            "geometry::units::main",
            "main"
        ]
    );
}

#[test]
fn rejects_source_dependency_cycles_and_duplicate_identities() {
    let temp = TempDir::new();
    let root = temp.project(
        "root",
        "root",
        "[dependencies.child]\ntype='source'\npath='../child'\nimport=[]\n",
    );
    temp.project(
        "child",
        "child",
        "[dependencies.root]\ntype='source'\npath='../root'\nimport=[]\n",
    );
    let cycle = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(cycle.to_string().contains("package dependency cycle"));

    let duplicate_root = temp.project(
        "duplicate-root",
        "duplicate-root",
        "[dependencies.first]\ntype='source'\npath='../first'\nimport=[]\n\
             [dependencies.second]\ntype='source'\npath='../second'\nimport=[]\n",
    );
    temp.project("first", "same", "");
    temp.project("second", "same", "");
    let duplicate = PackageGraph::load(Project::load(&duplicate_root, None).unwrap()).unwrap_err();
    assert!(duplicate
        .to_string()
        .contains("resolves to multiple manifests"));
}

#[test]
fn rejects_missing_or_inconsistent_source_export_selections() {
    let temp = TempDir::new();
    let dependency = temp.project(
        "dep",
        "dep",
        "[exports]\nValue='math::value'\nOther='math::other'\n",
    );
    fs::write(
        dependency.join("src/math.mb"),
        "pub fn value() {}\npub fn other() {}\n",
    )
    .unwrap();
    let missing_root = temp.project(
        "missing-root",
        "missing-root",
        "[dependencies.dep]\ntype='source'\npath='../dep'\nimport=['math::absent']\n",
    );
    let missing = PackageGraph::load(Project::load(&missing_root, None).unwrap()).unwrap_err();
    assert!(missing
        .to_string()
        .contains("selects missing export 'math::absent'"));

    let selection_root = temp.project(
        "selection-root",
        "selection-root",
        "[dependencies.first]\ntype='source'\npath='../dep'\nimport=[]\n\
             [dependencies.second]\ntype='source'\npath='../dep'\nimport=['math::value']\n",
    );
    let mismatch = PackageGraph::load(Project::load(&selection_root, None).unwrap()).unwrap_err();
    assert!(mismatch.to_string().contains("select different exports"));
}

fn source_export_fixture(temp: &TempDir) -> (Project, PathBuf, &'static str) {
    let dependency = temp.project(
        "dep",
        "dep",
        "[exports]\nread='api::read'\nValue='api::Value'\nPolicy='self::api::Policy'\n\
         write='api::nested::write'\n",
    );
    fs::create_dir(dependency.join("src/api")).unwrap();
    fs::write(dependency.join("src/api/nested.mb"), "pub fn write() {}\n").unwrap();
    let text = "pub fn read() {}\npub type Value = i32;\n\
                pub interface Policy { fn key_id(borrow self) -> u32; }\n";
    let path = dependency.join("src/api.mb");
    fs::write(&path, text).unwrap();
    let path = fs::canonicalize(path).unwrap();
    let root = temp.project(
        "root",
        "root",
        "[dependencies.first]\ntype='source'\npath='../dep'\nimport=[]\n\
         [dependencies.second]\ntype='source'\npath='../dep'\n\
         import=['self::api::Policy','api::nested::write','api::Value','api::read']\n",
    );
    (Project::load(&root, None).unwrap(), path, text)
}

#[test]
fn source_export_validation_parses_each_selected_module_once_per_graph() {
    let temp = TempDir::new();
    let (root, path, text) = source_export_fixture(&temp);
    graph::EXPORT_PARSES.set(0);
    PackageGraph::load(root.clone()).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 2);

    fs::write(&path, text.replace("pub fn read", "fn read")).unwrap();
    let overlays = [(path, text.to_owned())].into();
    PackageGraph::declared_with_overrides(root.clone(), overlays).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 2);
    let error = PackageGraph::load(root).unwrap_err();
    assert_eq!(
        error.to_string(),
        "dependency 'first' cannot import export 'api::read': declaration is private"
    );
}

#[test]
fn source_export_cache_reuses_only_current_modules_and_rereads_overrides() {
    let temp = TempDir::new();
    let (root, path, text) = source_export_fixture(&temp);
    let mut cache = ExportCache::default();
    graph::EXPORT_PARSES.set(0);
    PackageGraph::declared_cached(root.clone(), Default::default(), &mut cache).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 2);
    assert_eq!(cache.len(), 2);
    assert_eq!(cache.hits(), 0);

    let original = cache.trusted_snapshot();
    let mut cache = ExportCache::from_trusted_snapshot(&original).unwrap();
    PackageGraph::declared_cached(root.clone(), Default::default(), &mut cache).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 0);
    assert_eq!(cache.hits(), 2);
    assert_eq!(cache.trusted_snapshot(), original);

    let overlays = [(path.clone(), text.replace("i32", "u32"))].into();
    PackageGraph::declared_cached(root.clone(), overlays, &mut cache).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 1);
    assert_eq!(cache.hits(), 1);
    assert_eq!(cache.len(), 2);
    assert_ne!(cache.trusted_snapshot(), original);

    // Closing the buffer must discard its text. The original entry expired.
    PackageGraph::declared_cached(root.clone(), Default::default(), &mut cache).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 1);
    assert_eq!(cache.hits(), 1);
    assert_eq!(cache.trusted_snapshot(), original);

    // A same-length private declaration, invalid syntax and a disk decoding
    // error must still fail in exactly the same way as a fresh graph.
    for changed in [
        text.replacen("pub", "   ", 1).into_bytes(),
        text.trim_end_matches(['\n', '}']).as_bytes().to_vec(),
        vec![0xff],
    ] {
        fs::write(&path, changed).unwrap();
        let cold = PackageGraph::declared(root.clone()).unwrap_err();
        let warm = PackageGraph::declared_cached(root.clone(), Default::default(), &mut cache)
            .unwrap_err();
        assert_eq!(warm.to_string(), cold.to_string());
        assert_eq!(cache.trusted_snapshot(), original);
    }
    graph::EXPORT_PARSES.set(0);
    let overlays = [(path.clone(), text.to_owned())].into();
    PackageGraph::declared_cached(root.clone(), overlays, &mut cache).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 0);
    assert_eq!(cache.hits(), 2);

    let mut root = root;
    root.manifest.dependencies.clear();
    PackageGraph::declared_cached(root, Default::default(), &mut cache).unwrap();
    assert!(cache.is_empty());
    assert_eq!(cache.hits(), 0);
}

#[test]
fn source_export_cache_shares_identical_text_but_rechecks_selected_names() {
    let temp = TempDir::new();
    let (root, path, text) = source_export_fixture(&temp);
    let nested = path.with_extension("").join("nested.mb");
    let combined = format!("{text}{}", fs::read_to_string(&nested).unwrap());
    fs::write(&nested, &combined).unwrap();
    fs::write(&path, combined).unwrap();
    graph::EXPORT_PARSES.set(0);
    let mut cache = ExportCache::default();
    PackageGraph::declared_cached(root.clone(), Default::default(), &mut cache).unwrap();
    assert_eq!(graph::EXPORT_PARSES.take(), 1);
    assert_eq!(cache.len(), 1);
    assert_eq!(cache.hits(), 0);
    let mut root = root;
    root.manifest.dependencies.remove("second");
    let manifest = temp.0.join("dep/project.toml");
    let changed = fs::read_to_string(&manifest)
        .unwrap()
        .replace("api::read", "api::missing");
    fs::write(manifest, changed).unwrap();
    let error = PackageGraph::declared_cached(root, Default::default(), &mut cache).unwrap_err();
    assert!(error
        .to_string()
        .contains("cannot import export 'api::missing'"));
    assert_eq!(graph::EXPORT_PARSES.take(), 0);
}

#[test]
fn source_export_validation_keeps_target_order_and_first_declaration() {
    let temp = TempDir::new();
    let dep = temp.project(
        "dep",
        "dep",
        "[exports]\nlast='api::read'\nfirst='broken::write'\n",
    );
    let api = dep.join("src/api.mb");
    fs::write(&api, "fn read() {}\npub fn read() {}\n").unwrap();
    fs::write(dep.join("src/broken.mb"), "pub fn write(\n").unwrap();
    let root = temp.project(
        "root",
        "root",
        "[dependencies.dep]\ntype='source'\npath='../dep'\n\
         import=['missing::later','broken::write','api::read']\n",
    );
    let root = Project::load(&root, None).unwrap();
    graph::EXPORT_PARSES.set(0);
    let error = PackageGraph::load(root.clone()).unwrap_err();
    assert_eq!(
        error.to_string(),
        "dependency 'dep' cannot import export 'api::read': declaration is private"
    );
    assert_eq!(graph::EXPORT_PARSES.take(), 1);

    fs::write(api, "pub fn read() {}\nfn read() {}\n").unwrap();
    let error = PackageGraph::load(root).unwrap_err();
    assert_eq!(
        error.to_string(),
        "dependency 'dep' cannot import export 'broken::write': module 'broken' has syntax errors"
    );
    assert_eq!(graph::EXPORT_PARSES.take(), 2);
}

#[test]
fn source_dependencies_require_selected_exports_to_be_public_functions_types_or_interfaces() {
    let temp = TempDir::new();
    let dependency = temp.project("dep", "dep", "[exports]\nThing='api::Thing'\n");
    fs::write(dependency.join("src/api.mb"), "type Thing = i32;\n").unwrap();
    let root = temp.project(
        "root",
        "root",
        "[dependencies.dep]\ntype='source'\npath='../dep'\nimport=[]\n",
    );
    let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(error.to_string().contains("declaration is private"));

    fs::write(dependency.join("src/api.mb"), "pub const Thing: i32 = 1;\n").unwrap();
    let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(error
        .to_string()
        .contains("not a public function, type or interface"));

    fs::write(dependency.join("src/api.mb"), "pub type Thing = i32;\n").unwrap();
    assert!(PackageGraph::load(Project::load(&root, None).unwrap()).is_ok());

    fs::write(
        dependency.join("src/api.mb"),
        "interface Thing { fn key_id(borrow self) -> u32; }\n",
    )
    .unwrap();
    let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(error.to_string().contains("declaration is private"));

    fs::write(
        dependency.join("src/api.mb"),
        "pub interface Thing { fn key_id(borrow self) -> u32; }\n",
    )
    .unwrap();
    assert!(PackageGraph::load(Project::load(&root, None).unwrap()).is_ok());
}

#[test]
fn external_source_dependencies_require_a_prebuilt_package_artifact() {
    let temp = TempDir::new();
    temp.project("dependency", "dependency", "");
    let root = temp.project(
        "root",
        "root",
        "[dependencies.dependency]\ntype='source'\npath='../dependency'\nimport=[]\nexternal=true\n",
    );
    let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(error
        .to_string()
        .contains("has not been compiled to a package artifact"));
}

#[test]
fn binary_dependencies_require_valid_metadata_and_selected_targets() {
    let temp = TempDir::new();
    let binary = temp.0.join("codec.wasm");
    fs::write(&binary, b"not wasm").unwrap();
    let root = temp.project(
        "root",
        "root",
        "[dependencies.codec]\ntype='binary'\npath='../codec.wasm'\nimport=[]\n",
    );
    let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(error
        .to_string()
        .contains("invalid package interface metadata"));

    let interface = memobits_package_abi::PackageInterface::new(
        memobits_package_abi::PackageIdentity {
            name: "codec".into(),
            version: Some("1".into()),
        },
        vec![memobits_package_abi::PackageExport {
            alias: "encode".into(),
            target: "api::encode".into(),
            signature: memobits_package_abi::FunctionSignature {
                parameters: Vec::new(),
                result: None,
            },
        }],
    )
    .unwrap();
    let wasm = wasm_for_interface(&interface);
    fs::write(&binary, interface.append_to_wasm(&wasm).unwrap()).unwrap();
    fs::write(
        root.join("project.toml"),
        "[package]\nname='root'\n[host.cli]\nentry='main::run'\n\
             [dependencies.codec]\ntype='binary'\npath='../codec.wasm'\nimport=['api::missing']\n",
    )
    .unwrap();
    let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(error
        .to_string()
        .contains("selects missing export 'api::missing'"));

    let mut mismatched = interface;
    mismatched.exports[0].signature.result = Some(memobits_package_abi::ValueType::I32);
    fs::write(&binary, mismatched.append_to_wasm(&wasm).unwrap()).unwrap();
    fs::write(
        root.join("project.toml"),
        "[package]\nname='root'\n[host.cli]\nentry='main::run'\n\
             [dependencies.codec]\ntype='binary'\npath='../codec.wasm'\nimport=['api::encode']\n",
    )
    .unwrap();
    let error = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(error
        .to_string()
        .contains("does not match its package interface"));
}
#[test]
fn validates_roots_aliases_and_typos() {
    assert!(Manifest::parse("[package]\nname='demo'").is_err());
    assert!(Manifest::parse("[package]\nname='demo'\n[exports]\nVector='math::Vec'").is_ok());
    assert!(Manifest::parse("[package]\nname='demo'\n[host.cli]\nentry='main::' ").is_err());
    assert!(
        Manifest::parse("[package]\nname='demo'\n[host.cli]\nentry='main::run'\nscr='src'")
            .is_err()
    );
}
#[test]
fn build_stack_size_defaults_and_validates() {
    let base = "[package]\nname='demo'\n[host.cli]\nentry='main::run'\n";
    assert_eq!(Manifest::parse(base).unwrap().stack_size(), 1_048_576);
    let with = |v: &str| Manifest::parse(&format!("{base}stack_size={v}\n"));
    assert_eq!(with("4194304").unwrap().stack_size(), 4_194_304);
    assert_eq!(with("4096").unwrap().stack_size(), 4096);
    assert_eq!(with("268435456").unwrap().stack_size(), MAX_STACK_SIZE);
    for bad in ["0", "-16", "4080", "4100", "268435472", "99999999999"] {
        assert!(matches!(with(bad), Err(Error::Build(_))), "{bad}");
    }
    assert!(matches!(with("'big'"), Err(Error::Toml(_))));
    assert!(matches!(with("1.5"), Err(Error::Toml(_))));
    assert!(Manifest::parse(&format!("{base}stack=1\n")).is_err());
    assert_eq!(
        Manifest::parse(base).unwrap().stack_size(),
        DEFAULT_STACK_SIZE
    );
}

#[test]
fn local_lock_is_stable_round_trips_and_tracks_source_inputs() {
    let temp = TempDir::new();
    temp.project("geometry", "geometry", "[exports]\npoint='main::point'\n");
    fs::write(
        temp.0.join("geometry/src/main.mb"),
        "pub fn point() -> i32 { 42 }\n",
    )
    .unwrap();
    let root = temp.project(
        "app",
        "app",
        "[dependencies.geometry]\ntype='source'\npath='../geometry'\nimport=['main::point']\n",
    );
    let graph = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap();
    let lock = Lockfile::from_graph(&graph).unwrap();
    assert_eq!(lock.format_version, LOCK_FORMAT_VERSION);
    assert_eq!(lock.packages.len(), 2);
    assert_eq!(lock.dependencies.len(), 1);
    assert_eq!(lock.dependencies[0].source, "../geometry");
    assert_eq!(lock.dependencies[0].imports, ["main::point"]);
    let encoded = lock.encode().unwrap();
    assert_eq!(Lockfile::decode(&encoded).unwrap(), lock);
    assert_eq!(
        Lockfile::from_graph(&graph).unwrap().encode().unwrap(),
        encoded
    );

    fs::write(
        temp.0.join("geometry/src/main.mb"),
        "pub fn point() -> i32 { 43 }\n",
    )
    .unwrap();
    let changed = PackageGraph::load(Project::load(&root, None).unwrap()).unwrap();
    let changed_lock = Lockfile::from_graph(&changed).unwrap();
    let old_geometry = lock
        .packages
        .iter()
        .find(|package| package.identity.name == "geometry")
        .unwrap();
    let new_geometry = changed_lock
        .packages
        .iter()
        .find(|package| package.identity.name == "geometry")
        .unwrap();
    assert_ne!(old_geometry.inputs_sha256, new_geometry.inputs_sha256);
}

#[test]
fn fixed_heap_pages_are_only_for_fixed_memory() {
    let base = "[package]\nname='demo'\n[host.cli]\nentry='main::run'\n";
    let parse = |v: &str| Manifest::parse(&format!("{base}{v}\n"));
    assert_eq!(parse("allocator='fixed'").unwrap().fixed_heap_pages(), 1);
    assert_eq!(
        parse("allocator='fixed'\nfixed_heap_pages=2")
            .unwrap()
            .fixed_heap_pages(),
        2
    );
    for bad in [
        "fixed_heap_pages=1",
        "allocator='growable'\nfixed_heap_pages=2",
        "allocator='fixed'\nfixed_heap_pages=0",
        "allocator='fixed'\nfixed_heap_pages=65535",
        "allocator='fixed'\nfixed_heap_pages=-1",
    ] {
        assert!(parse(bad).is_err(), "{bad}");
    }
}

#[test]
fn host_selection_keeps_shared_exports_and_isolates_per_host_edges() {
    let source = r#"
[package]
name = "demo"
default_host = "core"
[exports]
KeyIdentity = "api::KeyIdentity"
[host.core]
entry = "main::compute"
allocator = "fixed"
fixed_heap_pages = 2
[host.cli]
entry = "main::run"
strip = true
permissions.required = ["console"]
[host.cli.dependencies.io]
type = "source"
path = "../io"
import = ["io::show"]
[host.cli.exports]
Show = "io::show"
"#;
    let core = Manifest::parse(source).unwrap();
    assert_eq!(core.package.entry.as_deref(), Some("main::compute"));
    assert!(!core.alloc());
    assert_eq!(core.fixed_heap_pages(), 2);
    assert!(core.dependencies.is_empty());
    assert_eq!(core.export.len(), 1);
    let cli = Manifest::parse_host(source, Some("cli")).unwrap();
    assert_eq!(cli.export.len(), 2);
    assert!(cli.alloc());
    assert_eq!(cli.dependencies["io"].src, "../io");
    let host = cli.host.unwrap();
    assert!(host.strip);
    assert_eq!(host.permissions.required, ["console"]);
    assert!(Manifest::parse_host(source, Some("missing")).is_err());
    for change in [
        source.replace("Show =", "KeyIdentity ="),
        source.replace("path =", "src ="),
        source.replace("required", "unknown"),
        source.replace("strip = true", "permissions.optional = ['console']"),
        source.replace("strip = true", "stack_size = 0"),
        source.replace("default_host = \"core\"", "default_host = 'absent'"),
    ] {
        assert!(Manifest::parse(&change).is_err(), "{change}");
    }
}

#[test]
fn retired_manifest_tables_are_not_silently_accepted() {
    for extra in [
        "entry='main::run'",
        "[build]\nalloc=true",
        "[export]\nValue='api::value'",
        "[host]\nprofile='cli'",
        "[[host.imports]]\nname='write_str'",
    ] {
        let source = format!("[package]\nname='app'\n{extra}\n[host.cli]\nentry='main::run'");
        assert!(Manifest::parse(&source).is_err(), "{extra}");
    }
}

#[test]
fn selected_host_reaches_source_dependencies_instead_of_using_their_default() {
    let temp = TempDir::new();
    let root = temp.project("root", "root",
        "[host.core]\nentry='main::run'\n[dependencies.lib]\ntype='source'\npath='../lib'\nimport=['main::compute']\n");
    temp.project(
        "lib",
        "lib",
        "[host.cli.exports]\nStart='main::start'\n[host.core.exports]\nCompute='main::compute'\n",
    );
    fs::write(
        temp.0.join("lib/src/main.mb"),
        "pub fn compute() {}\npub fn start() {}\n",
    )
    .unwrap();
    let core = Project::load_host(&root, None, Some("core")).unwrap();
    let graph = PackageGraph::load(core).unwrap();
    assert_eq!(
        graph.compilation().project.manifest.host_name(),
        Some("core")
    );
    let cli = Project::load(&root, None).unwrap();
    assert!(PackageGraph::load(cli)
        .unwrap_err()
        .to_string()
        .contains("missing export 'main::compute'"));
}

#[test]
fn validate_selected_host_and_safe_identity_after_mutation() {
    let library = "[package]\nname='api'\n[exports]\nX='api::X'";
    for target in ["cli", "core"] {
        let mut selected = Manifest::parse_host(library, Some(target)).unwrap();
        assert_eq!(selected.host_name(), Some(target));
        selected
            .host
            .as_mut()
            .unwrap()
            .permissions
            .required
            .push("unknown".into());
        assert!(selected.validate().is_err());
    }
    for name in [".", "..", "../api", "api@1", "c:drive"] {
        assert!(Manifest::parse(&library.replace("'api'", &format!("'{name}'"))).is_err());
    }
}

#[test]
fn aliases_must_resolve_to_the_same_memory() {
    let temp = TempDir::new();
    temp.project("dependency", "dependency", "");
    let root = temp.project("root","root","[dependencies.a]\ntype='source'\npath='../dependency'\nimport=[]\n[dependencies.b]\ntype='source'\npath='../dependency'\nimport=[]\nmemory='isolated'\n");
    let err = PackageGraph::declared(Project::load(&root, None).unwrap()).unwrap_err();
    assert!(err.to_string().contains("memory models"));
}

#[test]
fn export_batch_preserves_private_before_syntax_and_overlay_order() {
    let temp = TempDir::new();
    let dep = temp.project(
        "dep",
        "dep",
        "[exports]\na='a::read'\nb='b::read'\nc='c::read'\nd='d::read'\n",
    );
    let root = temp.project(
        "root",
        "root",
        "[dependencies.dep]\ntype='source'\npath='../dep'\nimport=[]\n",
    );
    let root = Project::load(&root, None).unwrap();
    let padding = format!("//{}\n", "a".repeat(17000));
    for (name, body) in [
        ("a", "fn read() {}"),
        ("b", "pub fn"),
        ("c", "pub fn read() {}"),
        ("d", "pub fn read() {}"),
    ] {
        fs::write(
            dep.join(format!("src/{name}.mb")),
            format!("{padding}{body}"),
        )
        .unwrap();
    }
    let error = PackageGraph::load(root.clone()).unwrap_err().to_string();
    assert!(error.contains("declaration is private"), "{error}");
    let path = fs::canonicalize(dep.join("src/a.mb")).unwrap();
    let public = format!("{padding}pub fn read() {{}}");
    let overrides = [(path.clone(), public.clone())].into();
    let error = PackageGraph::declared_with_overrides(root.clone(), overrides)
        .unwrap_err()
        .to_string();
    assert!(error.contains("module 'b' has syntax errors"), "{error}");
    fs::write(path, &public).unwrap();
    fs::write(dep.join("src/b.mb"), &public).unwrap();
    PackageGraph::load(root).unwrap();
}
