//! Source loading, virtual modules, in-memory LSP overrides, and parsing.

use std::collections::BTreeMap;
use std::path::PathBuf;

use memobits_diagnostics::{Diagnostic, SourceId};
use memobits_project::{PackageCompilation, Project};
use memobits_syntax::{templates, ItemKind, Module};

use crate::{error, Target, CORE_COLLECTIONS_MODULE};

const CORE_OPS_SOURCE: &str = "pub interface Add { type Rhs; type Output; fn add(self, rhs: Rhs) -> Output; }\npub interface Sub { type Rhs; type Output; fn sub(self, rhs: Rhs) -> Output; }\npub interface Mul { type Rhs; type Output; fn mul(self, rhs: Rhs) -> Output; }\npub interface Div { type Rhs; type Output; fn div(self, rhs: Rhs) -> Output; }\npub interface Rem { type Rhs; type Output; fn rem(self, rhs: Rhs) -> Output; }\npub interface BitAnd { type Rhs; type Output; fn bitand(self, rhs: Rhs) -> Output; }\npub interface BitOr { type Rhs; type Output; fn bitor(self, rhs: Rhs) -> Output; }\npub interface BitXor { type Rhs; type Output; fn bitxor(self, rhs: Rhs) -> Output; }\npub interface Shl { type Rhs; type Output; fn shl(self, rhs: Rhs) -> Output; }\npub interface Shr { type Rhs; type Output; fn shr(self, rhs: Rhs) -> Output; }\npub interface Neg { type Output; fn neg(self) -> Output; }\npub interface PartialEq { type Rhs; fn eq(borrow self, rhs: Rhs) -> bool; }\npub interface PartialOrd { type Rhs; fn lt(borrow self, rhs: Rhs) -> bool; fn le(borrow self, rhs: Rhs) -> bool; fn gt(borrow self, rhs: Rhs) -> bool; fn ge(borrow self, rhs: Rhs) -> bool; }\npub interface AddAssign { type Rhs; fn add_assign(share self, rhs: Rhs); }\npub interface SubAssign { type Rhs; fn sub_assign(share self, rhs: Rhs); }\npub interface MulAssign { type Rhs; fn mul_assign(share self, rhs: Rhs); }\npub interface DivAssign { type Rhs; fn div_assign(share self, rhs: Rhs); }\npub interface RemAssign { type Rhs; fn rem_assign(share self, rhs: Rhs); }\npub interface BitAndAssign { type Rhs; fn bitand_assign(share self, rhs: Rhs); }\npub interface BitOrAssign { type Rhs; fn bitor_assign(share self, rhs: Rhs); }\npub interface BitXorAssign { type Rhs; fn bitxor_assign(share self, rhs: Rhs); }\npub interface ShlAssign { type Rhs; fn shl_assign(share self, rhs: Rhs); }\npub interface ShrAssign { type Rhs; fn shr_assign(share self, rhs: Rhs); }";
const ALLOC_SOURCE: &str = "pub type List;\npub type Box;";
const COLLECTIONS_SOURCE: &str = include_str!("../../../libraries/collections/src/api.mb");

// Only the five prelude collections belong to the virtual module. Keep
// their original source offsets and leave the complete package available
// to explicit source dependencies.
fn core_collections_source() -> &'static str {
    COLLECTIONS_SOURCE
        .split_once("// End of embedded Core collections.")
        .map_or(COLLECTIONS_SOURCE, |(core, _)| core)
}

/// Source text of a Rust-owned virtual module. `alloc` declares `List` only so
/// that imports validate; the type itself is compiler-implemented and the
/// module is removed from the resolution once references are checked.
pub(crate) fn virtual_source(name: &str) -> Option<&'static str> {
    match name {
        "core::ops" => Some(CORE_OPS_SOURCE),
        CORE_COLLECTIONS_MODULE => Some(core_collections_source()),
        templates::ALLOC_MODULE => Some(ALLOC_SOURCE),
        _ => None,
    }
}

pub(crate) struct LoadedModule {
    pub(crate) id: SourceId,
    pub(crate) path: PathBuf,
    pub(crate) text: String,
    pub(crate) syntax: Module,
    pub(crate) diagnostics: Vec<Diagnostic>,
    pub(crate) warnings: Vec<Diagnostic>,
}

pub(crate) struct SourceLoader<'a> {
    project: &'a Project,
    packages: Option<&'a PackageCompilation>,
    overrides: &'a BTreeMap<PathBuf, String>,
    target: Target,
}

impl<'a> SourceLoader<'a> {
    pub(crate) fn new(
        project: &'a Project,
        packages: Option<&'a PackageCompilation>,
        overrides: &'a BTreeMap<PathBuf, String>,
        target: Target,
    ) -> Self {
        Self {
            project,
            packages,
            overrides,
            target,
        }
    }

    pub(crate) fn load(&self, module: &str) -> Result<LoadedModule, Diagnostic> {
        let candidate = self.project.modules.iter().find(|m| m.name == module);
        let text = if let Some(source) = virtual_source(module) {
            source.to_owned()
        } else if let Some(source) = self
            .packages
            .and_then(|packages| packages.binary_module_sources.get(module))
        {
            source.clone()
        } else if let Some(candidate) = candidate {
            if let Some(text) = self.overrides.get(&candidate.path) {
                text.clone()
            } else {
                std::fs::read_to_string(&candidate.path)
                    .map_err(|e| error(4, format!("{}: {e}", candidate.path.display()), None))?
            }
        } else {
            return Err(error(
                3,
                format!("module '{module}' is unavailable (external dependency loading is not implemented)"),
                None,
            ));
        };

        let id = SourceId(
            if let Some(position) = self.project.modules.iter().position(|m| m.name == module) {
                position as u32
            } else {
                self.project.modules.len() as u32
                    + match module {
                        "core::ops" => 0,
                        templates::ALLOC_MODULE => 1,
                        CORE_COLLECTIONS_MODULE => 2,
                        _ => 3,
                    }
            },
        );
        let mut parsed = memobits_syntax::parse(id, &text);
        if !matches!(self.target, Target::Test) {
            // Tests never take part in normal builds or reachability.
            parsed
                .module
                .items
                .retain(|item| !matches!(item.kind, ItemKind::Function { test: true, .. }));
        }
        if self.project.manifest.entry_module() == Some(module) {
            if let Some(host) = &self.project.manifest.host {
                if !host.imports().is_empty() && parsed.diagnostics.is_empty() {
                    if let Err(error) = crate::permissions::install(
                        id,
                        &mut parsed.module,
                        !host.permissions.optional.is_empty(),
                    ) {
                        parsed.diagnostics.push(error);
                    }
                }
            }
        }
        Ok(LoadedModule {
            id,
            path: candidate
                .map(|candidate| candidate.path.clone())
                .unwrap_or_default(),
            text,
            syntax: parsed.module,
            diagnostics: parsed.diagnostics,
            warnings: parsed.warnings,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_project::{Build, Manifest, Module as ProjectModule, Package};

    fn test_project(module_path: PathBuf) -> Project {
        Project {
            manifest_path: PathBuf::from("./project.toml"),
            source_root: PathBuf::from("./src"),
            manifest: Manifest {
                package: Package {
                    name: "app".into(),
                    version: None,
                    entry: Some("main::main".into()),
                    src: PathBuf::from("./src"),
                },
                dependencies: BTreeMap::new(),
                build: Build::default(),
                host: None,
                prelude: BTreeMap::new(),
                export: BTreeMap::new(),
            },
            modules: vec![ProjectModule {
                name: "main".into(),
                path: module_path,
            }],
        }
    }

    #[test]
    fn override_takes_precedence_and_target_controls_test_filtering() {
        let virtual_path = PathBuf::from("/nonexistent/memobits/main.mb");
        let project = test_project(virtual_path.clone());
        let mut overrides = BTreeMap::new();
        overrides.insert(
            virtual_path,
            "fn main() -> i32 { 42 }\ntest fn check_it() {}\n".to_string(),
        );

        let app_loader = SourceLoader::new(&project, None, &overrides, Target::Application);
        let app_mod = app_loader.load("main").expect("override should load");
        assert_eq!(app_mod.id, SourceId(0));
        assert_eq!(app_mod.syntax.items.len(), 1);

        let test_loader = SourceLoader::new(&project, None, &overrides, Target::Test);
        let test_mod = test_loader.load("main").expect("override should load");
        assert_eq!(test_mod.syntax.items.len(), 2);

        let missing = app_loader.load("missing::mod");
        assert!(missing.is_err());
    }

    #[test]
    fn embedded_collections_exclude_explicit_package_declarations() {
        let core = virtual_source(CORE_COLLECTIONS_MODULE).unwrap();
        for name in crate::CORE_COLLECTION_NAMES {
            assert!(core.contains(&format!("pub type {name}")));
        }
        for name in [
            "KeyIdentity",
            "KeyEquality",
            "KeySet",
            "KeyMap",
            "EqSet",
            "EqMap",
        ] {
            assert!(COLLECTIONS_SOURCE.contains(name));
            assert!(!core.contains(name));
        }
    }
}
