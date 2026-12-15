use memobits_project::{PackageGraph, Project};
use memobits_resolve::{resolve_packages, Target};
use std::{
    fs,
    io::ErrorKind,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
    time::{SystemTime, UNIX_EPOCH},
};

static NEXT_TEMP_DIR: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new() -> Self {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let prefix = format!("memobits-analysis-packages-{}-{nonce}", std::process::id());
        Self::reserve(&std::env::temp_dir(), &prefix, &NEXT_TEMP_DIR)
    }

    fn reserve(parent: &Path, prefix: &str, next: &AtomicU64) -> Self {
        loop {
            let sequence = next.fetch_add(1, Ordering::Relaxed);
            let path = parent.join(format!("{prefix}-{sequence}"));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("failed to create test directory {path:?}: {error}"),
            }
        }
    }

    fn write(&self, path: &str, text: &str) {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn temp_dir_reservation_skips_existing_directories_without_removing_them() {
    let parent = TempDir::new();
    let occupied = parent.0.join("fixture-0");
    fs::create_dir(&occupied).unwrap();
    fs::write(occupied.join("sentinel"), "untouched").unwrap();

    let next = AtomicU64::new(0);
    let first = TempDir::reserve(&parent.0, "fixture", &next);
    let second = TempDir::reserve(&parent.0, "fixture", &next);
    assert_eq!(first.0, parent.0.join("fixture-1"));
    assert_eq!(second.0, parent.0.join("fixture-2"));
    drop(first);
    assert!(second.0.is_dir());
    drop(second);
    assert_eq!(
        fs::read_to_string(occupied.join("sentinel")).unwrap(),
        "untouched"
    );
}

#[test]
fn linked_source_functions_and_types_keep_their_declaring_package_identity() {
    let temp = TempDir::new();
    temp.write(
        "project.toml",
        "[package]\nname='app'\nversion='2.0.0'\n[host.cli]\nentry='main::run'\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\n\
         import=['api::Point', 'api::make_point']\n",
    );
    temp.write(
        "src/main.mb",
        "use geometry::Point;\nuse geometry::make_point;\n\
         fn run() -> i32 { let point := make_point(); point.value }\n",
    );
    temp.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\nversion='1.4.2'\n[host.cli]\nentry='api::make_point'\n\
         [exports]\nPoint='api::Point'\nmake_point='api::make_point'\n",
    );
    temp.write(
        "geometry/src/api.mb",
        "pub type Point { pub value: i32 }\n\
         pub fn make_point() -> Point { Point { value: 42 } }\n",
    );

    let graph = PackageGraph::load(Project::load(&temp.0, None).unwrap()).unwrap();
    let compilation = graph.compilation();
    let resolution = resolve_packages(&compilation, Target::Application);
    assert!(
        resolution.diagnostics.is_empty(),
        "{:?}",
        resolution.diagnostics
    );
    let program = memobits_analysis::lower_resolved(&compilation.project, &resolution).unwrap();

    let root = program
        .functions
        .iter()
        .find(|function| function.path.name == "run")
        .unwrap();
    assert_eq!(root.path.package, "app@2.0.0");
    assert_eq!(root.path.module, ["main"]);

    let dependency = program
        .functions
        .iter()
        .find(|function| function.path.name == "make_point")
        .unwrap();
    assert_eq!(dependency.path.package, "geometry@1.4.2");
    assert_eq!(dependency.path.module, ["api"]);

    let point = program
        .types
        .iter()
        .find(|ty| ty.path.name == "Point")
        .unwrap();
    assert_eq!(point.path.package, "geometry@1.4.2");
    assert_eq!(point.path.module, ["api"]);
}

#[test]
fn selected_binary_function_exports_resolve_and_type_check_in_their_package_namespace() {
    use memobits_package_abi::{
        FunctionSignature, PackageExport, PackageIdentity, PackageInterface, Parameter,
        ParameterAccess, ValueType,
    };
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
        Module as WasmModule, TypeSection, ValType,
    };

    let temp = TempDir::new();
    temp.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::double']\n",
    );
    temp.write(
        "src/main.mb",
        "use codec::double;\nfn run() -> i32 { double(21) }\n",
    );

    let interface = PackageInterface::new(
        PackageIdentity {
            name: "codec".into(),
            version: Some("1.0".into()),
        },
        ["double", "hidden"]
            .into_iter()
            .map(|name| PackageExport {
                alias: name.into(),
                target: format!("api::{name}"),
                signature: FunctionSignature {
                    parameters: vec![Parameter {
                        access: ParameterAccess::Owned,
                        ty: ValueType::I32,
                    }],
                    result: Some(ValueType::I32),
                },
            })
            .collect(),
    )
    .unwrap();
    let mut module = WasmModule::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0);
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("double", ExportKind::Func, 0);
    exports.export("hidden", ExportKind::Func, 1);
    let mut function = Function::new([]);
    function.instruction(&Instruction::LocalGet(0));
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    code.function(&function);
    module
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let wasm = interface.append_to_wasm(&module.finish()).unwrap();
    fs::write(temp.0.join("codec.wasm"), wasm).unwrap();

    let graph = PackageGraph::load(Project::load(&temp.0, None).unwrap()).unwrap();
    let compilation = graph.compilation();
    assert_eq!(compilation.binary_exports.len(), 1);
    assert_eq!(compilation.binary_exports[0].export_alias, "double");
    assert!(!compilation.exports.contains_key("codec::hidden"));
    assert_eq!(
        compilation
            .project
            .modules
            .iter()
            .map(|module| module.name.as_str())
            .collect::<Vec<_>>(),
        ["codec::api", "main"]
    );
    let resolution = resolve_packages(&compilation, Target::Application);
    assert!(
        resolution.diagnostics.is_empty(),
        "{:?}",
        resolution.diagnostics
    );
    let module = resolution.modules.get("codec::api").unwrap();
    assert!(module
        .text
        .contains("pub extern fn double(arg0: i32) -> i32;"));
    assert!(!module.text.contains("fn hidden"));
    assert_eq!(resolution.package_for_module("codec::api"), "codec@1.0");
    assert!(
        memobits_analysis::check_resolved_types(&compilation.project, &resolution).is_empty(),
        "binary function signature did not type-check"
    );
    let program = memobits_analysis::lower_resolved(&compilation.project, &resolution).unwrap();
    let imported = program
        .functions
        .iter()
        .find(|function| {
            function.path.module.first().map(String::as_str)
                == Some(memobits_ir::HOST_IMPORT_MODULE)
        })
        .unwrap();
    assert_eq!(imported.path.package, "codec@1.0");
    assert_eq!(imported.path.module[1], "memobits:package:codec@1.0");
    assert_eq!(imported.path.name, "double");
    let entry = program
        .functions
        .iter()
        .position(|function| function.path.module == ["main"] && function.path.name == "run")
        .unwrap();
    let wasm = memobits_wasm::compile(
        &program,
        &[("main".to_owned(), memobits_ir::FunctionId(entry as u32))]
            .into_iter()
            .collect(),
    )
    .unwrap();
    let imports = wasmparser::Parser::new(0)
        .parse_all(&wasm)
        .filter_map(|payload| match payload.unwrap() {
            wasmparser::Payload::ImportSection(section) => Some(
                section
                    .into_imports()
                    .map(|import| {
                        let import = import.unwrap();
                        (import.module.to_owned(), import.name.to_owned())
                    })
                    .collect::<Vec<_>>(),
            ),
            _ => None,
        })
        .flatten()
        .collect::<Vec<_>>();
    assert!(imports.contains(&("memobits:package:codec@1.0".into(), "double".into())));
}
