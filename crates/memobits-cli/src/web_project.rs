//! Resolve a manifest-free Web app without writing into its workspace.
//! Only host signatures come from the SDK. policy.json belongs to the broker.
use super::errors::{CliError, CliResult};
use super::outcome::CommandOutcome;
use memobits_project::{discover_modules, Error, Manifest, Module, Project, DEFAULT_MANIFEST};
use std::ffi::OsString;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

fn sdk_root() -> Result<PathBuf, Error> {
    let exe = std::env::current_exe().map_err(|source| Error::Io {
        path: "mb".into(),
        source,
    })?;
    let bin = exe
        .parent()
        .expect("executable path has a parent")
        .canonicalize()
        .map_err(|source| Error::Io {
            path: exe.clone(),
            source,
        })?;
    let installed = bin.join("share/memobits/web/platform");
    if installed.is_dir() {
        return Ok(installed);
    }
    // A copied binary must never execute a script from its build machine.
    // Allow the checkout layout only for binaries in that checkout's target.
    let dev = Path::new(env!("OUT_DIR")).ancestors().nth(3);
    if dev.and_then(|p| p.canonicalize().ok()).as_ref() == Some(&bin) {
        return Ok(Path::new(env!("CARGO_MANIFEST_DIR")).join("../memobits-runner/web/platform"));
    }
    Err(Error::Invalid(
        "Web SDK unavailable. Install share/memobits/web beside mb from the same distribution."
            .into(),
    ))
}

pub(super) fn sdk() -> CliResult<PathBuf> {
    sdk_root().map_err(CliError::project)
}

pub(super) fn load(
    root: impl AsRef<Path>,
    selected: Option<&Path>,
    host: Option<&str>,
) -> Result<Project, Error> {
    resolve(root.as_ref(), selected, host).map(|(project, _)| project)
}

fn sdk_manifest(sdk: &Path) -> Result<String, Error> {
    let path = sdk.join("imports.toml");
    let imports = fs::read_to_string(&path).map_err(|source| Error::Io { path, source })?;
    Ok(format!(
        "[package]\nname = \"web-application\"\n\n{imports}"
    ))
}

pub(super) fn manifest_text(project: &Project) -> Option<String> {
    match fs::read_to_string(&project.manifest_path) {
        Ok(text) => Some(text),
        Err(e)
            if e.kind() == io::ErrorKind::NotFound
                && project
                    .modules
                    .iter()
                    .any(|m| !m.path.starts_with(&project.source_root)) =>
        {
            sdk_manifest(&sdk_root().ok()?).ok()
        }
        _ => None,
    }
}

/// The boolean distinguishes an implicit browser project from a native
/// manifest, including a native project with its own custom imports.
pub(super) fn resolve(
    root: &Path,
    selected: Option<&Path>,
    host: Option<&str>,
) -> Result<(Project, bool), Error> {
    let path = root.join(selected.unwrap_or(Path::new(DEFAULT_MANIFEST)));
    // Mirror build --web's directory selection only for an implicit
    // workspace. Keep explicit manifests and symlink errors authoritative.
    let candidate = path.join(DEFAULT_MANIFEST);
    let directory = selected.is_some()
        && !path.ends_with(DEFAULT_MANIFEST)
        && path.symlink_metadata().is_ok_and(|m| m.is_dir())
        && matches!(candidate.symlink_metadata(), Err(e) if e.kind() == io::ErrorKind::NotFound)
        && path.join("policy.json").is_file()
        && path.join("src/main.mb").is_file();
    let path = if directory { candidate } else { path };
    // Never replace a real manifest or a broken symlink with an implicit one.
    if !path.ends_with(DEFAULT_MANIFEST)
        || !matches!(path.symlink_metadata(), Err(e) if e.kind() == io::ErrorKind::NotFound)
    {
        return Project::load_host(root, selected, host).map(|p| (p, false));
    }
    let parent = path.parent().unwrap_or(root);
    let policy = parent.join("policy.json");
    let src = parent.join("src");
    if !policy.is_file() || !src.join("main.mb").is_file() {
        return Project::load_host(root, selected, host).map(|p| (p, false));
    }
    if policy.is_symlink() || src.is_symlink() {
        return Err(Error::Invalid(
            "Web policy and source directory cannot be symlinks".into(),
        ));
    }
    let read = |p: &Path| {
        fs::read_to_string(p).map_err(|source| Error::Io {
            path: p.to_owned(),
            source,
        })
    };
    let policy_text = read(&policy)?;
    let config: serde_json::Value = serde_json::from_str(&policy_text)
        .map_err(|e| Error::Invalid(format!("invalid policy.json: {e}")))?;
    if !config["grants"]
        .as_array()
        .is_some_and(|items| items.iter().all(|item| item.is_string()))
    {
        return Err(Error::Invalid("policy must contain a grants list".into()));
    }
    if [
        "nativeNetwork",
        "commands",
        "dirs",
        "tlsRoots",
        "stopOnResult",
    ]
    .iter()
    .any(|key| config.get(*key).is_some())
        || ["path", "statements"]
            .iter()
            .any(|key| config["storage"].get(*key).is_some())
    {
        return Err(Error::Invalid(
            "native operator settings cannot be published as a Web policy".into(),
        ));
    }
    let sdk = sdk_root()?;
    let manifest = Manifest::parse_host(&sdk_manifest(&sdk)?, host)?;
    let source_root = src
        .canonicalize()
        .map_err(|source| Error::Io { path: src, source })?;
    let mut modules = discover_modules(&source_root)?;
    let files = |p: &Path| {
        fs::read_dir(p).map_err(|source| Error::Io {
            path: p.to_owned(),
            source,
        })
    };
    for item in files(&source_root)? {
        let file = item
            .map_err(|source| Error::Io {
                path: source_root.clone(),
                source,
            })?
            .path();
        if !file.is_file() || file.extension().is_none_or(|ext| ext != "mb") {
            return Err(Error::Invalid(format!(
                "Web sources must be flat .mb files: {}",
                file.display()
            )));
        }
    }
    for item in files(&sdk)? {
        let file = item
            .map_err(|source| Error::Io {
                path: sdk.clone(),
                source,
            })?
            .path();
        if file.extension().is_none_or(|ext| ext != "mb") {
            continue;
        }
        let name = file
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or_else(|| Error::Invalid("invalid Web SDK module".into()))?;
        let local = source_root.join(file.file_name().unwrap());
        if local.try_exists().map_err(|source| Error::Io {
            path: local,
            source,
        })? {
            return Err(Error::Invalid(format!(
                "source conflicts with Web SDK module '{name}'"
            )));
        }
        let path = file.canonicalize().map_err(|source| Error::Io {
            path: file.clone(),
            source,
        })?;
        modules.push(Module {
            name: name.to_owned(),
            path,
        });
    }
    modules.sort_by(|a, b| a.name.cmp(&b.name));
    Ok((
        Project {
            manifest_path: source_root.with_file_name(DEFAULT_MANIFEST),
            source_root,
            manifest,
            modules,
        },
        true,
    ))
}

pub(super) fn init(mut args: impl Iterator<Item = OsString>) -> CliResult<CommandOutcome> {
    let dest = args
        .next()
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    if super::args::is_help(dest.as_os_str()) {
        super::args::ensure_help_end(args.next().is_some())?;
        return Ok(CommandOutcome::success(super::help()));
    }
    if dest.as_os_str().is_empty()
        || dest.to_string_lossy().starts_with('-')
        || args.next().is_some()
    {
        return Err(CliError::usage("expected mb init --web [DIRECTORY]"));
    }
    let template = sdk()?.join("example");
    let read = |file: &str| {
        let path = template.join(file);
        fs::read(&path).map_err(|e| CliError::file(path.display(), e))
    };
    let main = read("src/main.mb")?;
    let policy = read("policy.json")?;
    let err = |e| CliError::file(dest.display(), e);
    fs::create_dir_all(&dest).map_err(err)?;
    if dest.is_symlink() || fs::read_dir(&dest).map_err(err)?.next().is_some() {
        return Err(CliError::usage(
            "Web initialization requires an empty local directory",
        ));
    }
    let src = dest.join("src");
    fs::create_dir(&src).map_err(err)?;
    let write = |path: &Path, data: &[u8]| -> io::Result<()> {
        let mut file = fs::File::create_new(path)?;
        file.write_all(data).inspect_err(|_| {
            drop(file);
            let _ = fs::remove_file(path);
        })
    };
    let main_path = src.join("main.mb");
    write(&main_path, &main)
        .and_then(|_| {
            write(&dest.join("policy.json"), &policy).inspect_err(|_| {
                let _ = fs::remove_file(&main_path);
            })
        })
        .inspect_err(|_| {
            let _ = fs::remove_dir(&src);
        })
        .map_err(err)?;
    Ok(CommandOutcome::success(format!("Initialized Web app in {}\nRun mb check and mb build --web --output ../site from the project directory.\n", dest.display())))
}

/// Only the implicit browser project has a separate import-free unit test
/// target. Derive its permissions after inspecting the final test module.
/// Explicit manifests and all application targets retain their requirements.
pub(super) fn test_target<'a>(
    project: &'a Project,
    web: bool,
    bytes: &[u8],
) -> CliResult<std::borrow::Cow<'a, Project>> {
    if !web {
        return Ok(std::borrow::Cow::Borrowed(project));
    }
    for part in wasmparser::Parser::new(0).parse_all(bytes) {
        if matches!(part.map_err(|e| CliError::export(e.to_string()))?, wasmparser::Payload::ImportSection(section) if section.count() != 0)
        {
            return Err(CliError::usage(
                "Web unit tests must be import-free. Test browser calls in a browser.",
            ));
        }
    }
    let mut target = project.clone();
    if let Some(host) = target.manifest.host.as_mut() {
        host.permissions = Default::default();
    }
    Ok(std::borrow::Cow::Owned(target))
}
