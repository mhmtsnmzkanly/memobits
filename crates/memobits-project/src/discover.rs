use crate::manifest::{identifier, invalid, io, Error, Manifest, DEFAULT_MANIFEST};
use std::{
    fs,
    path::{Path, PathBuf},
};

#[derive(Hash, Debug, Clone, PartialEq, Eq)]
pub struct Module {
    /// Source-root-relative module name, for example `math::vector`.
    pub name: String,
    /// Canonical source path.
    pub path: PathBuf,
}
#[derive(Hash, Debug, Clone, PartialEq, Eq)]
pub struct Project {
    pub manifest_path: PathBuf,
    pub source_root: PathBuf,
    pub manifest: Manifest,
    pub modules: Vec<Module>,
}

pub fn load_source_project(path: &Path, host: Option<&str>) -> Result<Project, Error> {
    if path.is_dir() {
        return Project::load_host(path, None, host);
    }
    let canonical = fs::canonicalize(path).map_err(|error| io(path, error))?;
    if !canonical.is_file() {
        return Err(invalid(format!(
            "source dependency is not a manifest or directory: {}",
            canonical.display()
        )));
    }
    let parent = canonical.parent().expect("canonical manifest has a parent");
    let name = canonical
        .file_name()
        .expect("canonical manifest has a filename");
    Project::load_host(parent, Some(Path::new(name)), host)
}

impl Project {
    /// Resolve a relative override against `directory`; source paths are relative
    /// to the selected manifest's parent, independently of the process directory.
    pub fn load(
        directory: impl AsRef<Path>,
        manifest_override: Option<&Path>,
    ) -> Result<Self, Error> {
        Self::load_host(directory, manifest_override, None)
    }

    pub fn load_host(
        directory: impl AsRef<Path>,
        manifest_override: Option<&Path>,
        requested: Option<&str>,
    ) -> Result<Self, Error> {
        let selected = directory
            .as_ref()
            .join(manifest_override.unwrap_or(Path::new(DEFAULT_MANIFEST)));
        let manifest_path = fs::canonicalize(&selected).map_err(|e| io(&selected, e))?;
        let text = fs::read_to_string(&manifest_path).map_err(|e| io(&manifest_path, e))?;
        let manifest = Manifest::parse_host(&text, requested)?;
        let source = manifest_path
            .parent()
            .expect("canonical manifest has a parent")
            .join(&manifest.package.src);
        let source_root = fs::canonicalize(&source).map_err(|e| io(&source, e))?;
        let modules = discover_modules(&source_root)?;
        Ok(Self {
            manifest_path,
            source_root,
            manifest,
            modules,
        })
    }
}

/// Inventory `.mb` files recursively. Every path component must be an ASCII
/// identifier. Symlinks are rejected to avoid loops, aliases and root escapes.
/// `a.mb` and `a/b.mb` map to `a` and `a::b`; there is no special `mod.mb` rule.
pub fn discover_modules(root: impl AsRef<Path>) -> Result<Vec<Module>, Error> {
    let supplied = root.as_ref();
    let root = fs::canonicalize(supplied).map_err(|e| io(supplied, e))?;
    if !root.is_dir() {
        return Err(invalid(format!(
            "source root is not a directory: {}",
            root.display()
        )));
    }
    let mut modules = Vec::new();
    visit(&root, &root, &mut modules)?;
    modules.sort_by(|a, b| a.name.cmp(&b.name));
    Ok(modules)
}
fn visit(root: &Path, directory: &Path, modules: &mut Vec<Module>) -> Result<(), Error> {
    let mut entries = fs::read_dir(directory)
        .map_err(|e| io(directory, e))?
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| io(directory, e))?;
    entries.sort_by_key(|e| e.file_name());
    for entry in entries {
        let path = entry.path();
        let kind = entry.file_type().map_err(|e| io(&path, e))?;
        if kind.is_symlink() {
            return Err(invalid(format!(
                "source symlinks are unsupported: {}",
                path.display()
            )));
        }
        if kind.is_dir() {
            visit(root, &path, modules)?;
        } else if kind.is_file() && path.extension().is_some_and(|e| e == "mb") {
            let relative = path
                .strip_prefix(root)
                .expect("visited path is within source root")
                .with_extension("");
            let parts = relative
                .iter()
                .map(|p| p.to_str().filter(|s| identifier(s)))
                .collect::<Option<Vec<_>>>()
                .ok_or_else(|| invalid(format!("invalid module path: {}", path.display())))?;
            modules.push(Module {
                name: parts.join("::"),
                path,
            });
        }
    }
    Ok(())
}
