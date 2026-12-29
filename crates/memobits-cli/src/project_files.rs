use super::artifacts::{default_build_output, default_test_output};
use super::errors::{CliError, CliResult};
use super::outcome::CommandOutcome;
use memobits_package_abi::artifact::Header;
use memobits_project::Project;
use std::{ffi::OsString, fs, io::Write, path::Path};

pub(super) fn init(mut args: impl Iterator<Item = OsString>) -> CliResult<CommandOutcome> {
    let mut first = args.next();
    let library = first.as_deref().is_some_and(|arg| arg == "--lib");
    if library {
        first = args.next();
    }
    if first.as_deref().is_some_and(super::args::is_help) {
        super::args::ensure_help_end(args.next().is_some())?;
        return Ok(CommandOutcome::success(super::help()));
    }
    if args.next().is_some()
        || first
            .as_ref()
            .is_some_and(|p| p.to_string_lossy().starts_with('-'))
    {
        return Err(CliError::usage("expected mb init [DIRECTORY]"));
    }
    let root = first.as_deref().map(Path::new).unwrap_or(Path::new("."));
    fs::create_dir_all(root).map_err(|e| CliError::file(root.display(), e))?;
    let absolute = root
        .canonicalize()
        .map_err(|e| CliError::file(root.display(), e))?;
    let name = absolute
        .file_name()
        .and_then(|n| n.to_str())
        .filter(|s| memobits_package_abi::artifact::valid_identity_atom(s))
        .unwrap_or("app");
    let source = absolute.join("src");
    let manifest = absolute.join("project.toml");
    if source.is_symlink() || source.join("main.mb").exists() || manifest.exists() {
        return Err(CliError::usage(
            "init requires a new project.toml and src/main.mb in a local source directory",
        ));
    }
    fs::create_dir_all(&source).map_err(|e| CliError::file(source.display(), e))?;
    let create = |path: &Path, text: &str| -> CliResult<()> {
        let mut file = fs::File::create_new(path).map_err(|e| CliError::file(path.display(), e))?;
        file.write_all(text.as_bytes()).map_err(|e| {
            drop(file);
            let _ = fs::remove_file(path);
            CliError::file(path.display(), e)
        })
    };
    let settings = if library {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n\n[exports]\nanswer = \"main::answer\"\n")
    } else {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\ndefault_host = \"cli\"\n\n[host.cli]\nentry = \"main::main\"\n")
    };
    create(&manifest, &settings)?;
    let starter = if library {
        "pub fn answer() -> i32 {\n    42\n}\n\ntest fn exported_answer() {\n    assert(answer() == 42);\n}\n"
    } else {
        "fn main() -> i32 {\n    42\n}\n\ntest fn main_returns_the_answer() {\n    assert(main() == 42);\n}\n"
    };
    create(&source.join("main.mb"), starter).inspect_err(|_| {
        let _ = fs::remove_file(&manifest);
    })?;
    Ok(CommandOutcome::success(format!("Initialized {name}\n")))
}

/// Remove verified default outputs only. Keep custom paths and unrelated
/// files, even when they happen to lie under the same target directory.
pub(super) fn clean(project: &Project) -> CliResult<CommandOutcome> {
    let mut count = 0;
    use memobits_package_abi::artifact::Kind;
    for (path, kind, component) in [
        (
            default_build_output(project, false, false),
            Kind::Application,
            false,
        ),
        (
            default_build_output(project, true, false),
            Kind::Library,
            false,
        ),
        (
            default_build_output(project, false, true),
            Kind::Application,
            true,
        ),
        (
            default_build_output(project, true, true),
            Kind::Library,
            true,
        ),
        (default_test_output(project), Kind::Tests, false),
    ] {
        let parent = path.parent().expect("default target has a parent");
        if parent.is_symlink() || parent.parent().is_some_and(Path::is_symlink) {
            return Err(CliError::usage(
                "refusing to clean through a target symlink",
            ));
        }
        if !path.is_file() || path.is_symlink() {
            continue;
        }
        let wasm = super::artifacts::read_bytes(&path)?;
        let Some(header) = Header::read(&wasm).ok().flatten() else {
            continue;
        };
        if header.kind != kind
            || wasmparser::Parser::is_component(&wasm) != component
            || header.package.version != project.manifest.package.version
            || header.package.name != project.manifest.package.name
            || Some(header.host.as_str()) != project.manifest.host_name()
        {
            continue;
        }
        super::publication::verify(&path, &wasm, &header)?;
        // Validate all generated companions before deleting the only copy
        // of the source locations for this artifact.
        let remove_wit = component && super::publication::generated_wit(&path, &wasm)?;
        let external = if header.dependencies.iter().any(|d| d.external) {
            let deps = super::artifacts::load_external_dependencies(&path)?;
            super::publication::verify_linked(&header, &deps, true)?;
            Some(deps.len())
        } else {
            None
        };
        let debug = super::artifacts::debug_path(&path);
        if memobits_runner::debug_file::read(&debug)
            .and_then(|data| memobits_runner::debug_file::verify(&wasm, &data))
            .is_ok()
        {
            fs::remove_file(&debug).map_err(|e| CliError::file(debug.display(), e))?;
        }
        if remove_wit {
            let wit = path.with_extension("wit");
            fs::remove_file(&wit).map_err(|e| CliError::file(wit.display(), e))?;
        }
        let sidecar = super::artifacts::dependency_directory(&path);
        if let Some(length) = external {
            for index in 0..length {
                let file = sidecar.join(format!("dependency-{index:04}.wasm"));
                fs::remove_file(&file).map_err(|e| CliError::file(file.display(), e))?;
            }
            let manifest = sidecar.join("manifest.json");
            fs::remove_file(&manifest).map_err(|e| CliError::file(manifest.display(), e))?;
            let _ = fs::remove_dir(&sidecar);
        }
        let locator = path.with_extension("json");
        if locator.is_file() {
            fs::remove_file(&locator).map_err(|e| CliError::file(locator.display(), e))?;
        }
        fs::remove_file(&path).map_err(|e| CliError::file(path.display(), e))?;
        count += 1;
    }
    Ok(CommandOutcome::success(format!(
        "Removed {}\n",
        super::plural(count, "artifact")
    )))
}
