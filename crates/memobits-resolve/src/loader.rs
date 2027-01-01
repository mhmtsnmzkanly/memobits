//! Source loading, virtual modules, in-memory LSP overrides, and parsing.

use std::collections::BTreeMap;
use std::path::PathBuf;

use memobits_diagnostics::{Diagnostic, SourceId};
use memobits_project::{PackageCompilation, Project};
use memobits_syntax::{templates, ItemKind, Module};

use crate::{error, Target};
use memobits_core::library;

const CORE_OPS_SOURCE: &str = "pub interface Construct {}\npub interface Add { type Rhs; type Output; fn add(self, rhs: Rhs) -> Output; }\npub interface Sub { type Rhs; type Output; fn sub(self, rhs: Rhs) -> Output; }\npub interface Mul { type Rhs; type Output; fn mul(self, rhs: Rhs) -> Output; }\npub interface Div { type Rhs; type Output; fn div(self, rhs: Rhs) -> Output; }\npub interface Rem { type Rhs; type Output; fn rem(self, rhs: Rhs) -> Output; }\npub interface BitAnd { type Rhs; type Output; fn bitand(self, rhs: Rhs) -> Output; }\npub interface BitOr { type Rhs; type Output; fn bitor(self, rhs: Rhs) -> Output; }\npub interface BitXor { type Rhs; type Output; fn bitxor(self, rhs: Rhs) -> Output; }\npub interface Shl { type Rhs; type Output; fn shl(self, rhs: Rhs) -> Output; }\npub interface Shr { type Rhs; type Output; fn shr(self, rhs: Rhs) -> Output; }\npub interface Neg { type Output; fn neg(self) -> Output; }\npub interface PartialEq { type Rhs; fn eq(borrow self, rhs: Rhs) -> bool; }\npub interface PartialOrd { type Rhs; fn lt(borrow self, rhs: Rhs) -> bool; fn le(borrow self, rhs: Rhs) -> bool; fn gt(borrow self, rhs: Rhs) -> bool; fn ge(borrow self, rhs: Rhs) -> bool; }\npub interface AddAssign { type Rhs; fn add_assign(share self, rhs: Rhs); }\npub interface SubAssign { type Rhs; fn sub_assign(share self, rhs: Rhs); }\npub interface MulAssign { type Rhs; fn mul_assign(share self, rhs: Rhs); }\npub interface DivAssign { type Rhs; fn div_assign(share self, rhs: Rhs); }\npub interface RemAssign { type Rhs; fn rem_assign(share self, rhs: Rhs); }\npub interface BitAndAssign { type Rhs; fn bitand_assign(share self, rhs: Rhs); }\npub interface BitOrAssign { type Rhs; fn bitor_assign(share self, rhs: Rhs); }\npub interface BitXorAssign { type Rhs; fn bitxor_assign(share self, rhs: Rhs); }\npub interface ShlAssign { type Rhs; fn shl_assign(share self, rhs: Rhs); }\npub interface ShrAssign { type Rhs; fn shr_assign(share self, rhs: Rhs); }";
const ALLOC_SOURCE: &str = "pub type List;\npub type Box;";
/// Source text of a Rust-owned virtual module. `alloc` declares `List` only so
/// that imports validate; the type itself is compiler-implemented and the
/// module is removed from the resolution once references are checked.
pub(crate) fn virtual_source(name: &str) -> Option<&'static str> {
    match name {
        "core::ops" => Some(CORE_OPS_SOURCE),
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

/// Discovered modules are sorted. Synthetic projects may have a different
/// order, which must still determine source IDs and duplicate precedence.
pub(crate) enum ModuleIndex<'a> {
    Sorted(&'a [memobits_project::Module]),
    Other(BTreeMap<&'a str, usize>),
}

impl<'a> ModuleIndex<'a> {
    fn new(project: &'a Project) -> Self {
        if project.modules.is_sorted_by(|a, b| a.name <= b.name) {
            Self::Sorted(&project.modules)
        } else {
            let mut positions = BTreeMap::new();
            for (position, module) in project.modules.iter().enumerate() {
                positions.entry(module.name.as_str()).or_insert(position);
            }
            Self::Other(positions)
        }
    }

    pub(crate) fn position(&self, name: &str) -> Option<usize> {
        match self {
            Self::Sorted(modules) => {
                let i = modules.partition_point(|m| m.name.as_str() < name);
                modules.get(i).filter(|m| m.name == name).map(|_| i)
            }
            Self::Other(positions) => positions.get(name).copied(),
        }
    }
}

pub(crate) struct SourceLoader<'a> {
    pub(crate) index: ModuleIndex<'a>,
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
            index: ModuleIndex::new(project),
            project,
            packages,
            overrides,
            target,
        }
    }

    pub(crate) fn load(
        &self,
        module: &str,
        cache: Option<&mut (dyn crate::ParseSource + '_)>,
    ) -> Result<LoadedModule, Diagnostic> {
        let position = self.index.position(module);
        let candidate = position.map(|i| &self.project.modules[i]);
        let id = SourceId(if let Some(position) = position {
            position as u32
        } else {
            self.project.modules.len() as u32
                + match module {
                    "core::ops" => 0,
                    templates::ALLOC_MODULE => 1,
                    _ => {
                        2 + library::MODULES
                            .iter()
                            .position(|m| m.path == module)
                            .unwrap_or_else(|| {
                                library::MODULES.len()
                                    + crate::PROVIDERS
                                        .iter()
                                        .position(|p| p.path == module)
                                        .unwrap_or_else(|| {
                                            crate::PROVIDERS.len()
                                                + memobits_core::host::CLI_MODULES
                                                    .iter()
                                                    .position(|&m| m == module)
                                                    .unwrap_or(
                                                        memobits_core::host::CLI_MODULES.len(),
                                                    )
                                        })
                            }) as u32
                    }
                }
        });
        let (text, mut parsed) = if let Some(provider) = crate::provider(module) {
            let optional = self.project.manifest.host.as_ref().is_some_and(|h| {
                h.permissions
                    .optional
                    .iter()
                    .any(|s| s == provider.capability)
            });
            crate::permissions::provider_module(
                provider,
                id,
                self.project.manifest.alloc(),
                self.project.manifest.host.as_ref(),
                optional,
            )
        } else if memobits_core::host::CLI_MODULES.contains(&module) {
            let text = crate::permissions::cli_source(
                module,
                self.project.manifest.host.as_ref().expect("checked host"),
                self.project.manifest.alloc(),
            );
            let mut parsed = memobits_syntax::parse(id, &text);
            for item in &mut parsed.module.items {
                if let ItemKind::Function { name, .. } = &mut item.kind {
                    if let Some(service) = name.strip_prefix("check_") {
                        let permission = crate::permissions::permission_type(service);
                        *name = format!("{permission}::{service}");
                    }
                }
            }
            (text, parsed)
        } else if let Some(lib) = library::lookup(module) {
            memobits_syntax::core_module(id, lib)
        } else {
            let (text, from_disk) = if let Some(source) = virtual_source(module) {
                (source.to_owned(), false)
            } else if let Some(source) = self
                .packages
                .and_then(|packages| packages.binary_module_sources.get(module))
            {
                (source.clone(), false)
            } else if let Some(candidate) = candidate {
                if let Some(text) = self.overrides.get(&candidate.path) {
                    (text.clone(), false)
                } else {
                    let text = std::fs::read_to_string(&candidate.path).map_err(|e| {
                        error(4, format!("{}: {e}", candidate.path.display()), None)
                    })?;
                    (text, true)
                }
            } else {
                return Err(error(
                3,
                format!("module '{module}' is unavailable (external dependency loading is not implemented)"),
                None,
            ));
            };

            let parsed = match cache {
                Some(cache) => cache.parse(module, id, &text, from_disk),
                None => memobits_syntax::parse(id, &text),
            };
            (text, parsed)
        };
        if !matches!(self.target, Target::Test) {
            // Tests never take part in normal builds or reachability.
            parsed
                .module
                .items
                .retain(|item| !matches!(item.kind, ItemKind::Function { test: true, .. }));
        }
        if candidate.is_some()
            && !self
                .packages
                .is_some_and(|p| p.binary_module_sources.contains_key(module))
        {
            for item in &parsed.module.items {
                if matches!(item.kind, ItemKind::Function { external: true, .. }) {
                    parsed.diagnostics.push(error(4, "obsolete host extern fn declaration, import the operation from host::cli::io".into(), Some(item.span)));
                }
            }
            parsed
                .module
                .items
                .retain(|i| !matches!(i.kind, ItemKind::Function { external: true, .. }));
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
    fn module_lookup_preserves_positions_and_longest_path_boundaries() {
        for names in [["a", "a", "a::b", "aa"], ["aa", "a", "a::b", "a"]] {
            let mut project = test_project(PathBuf::new());
            project.modules = names
                .iter()
                .map(|name| ProjectModule {
                    name: name.to_string(),
                    path: PathBuf::new(),
                })
                .collect();
            let index = ModuleIndex::new(&project);
            for name in ["a", "aa", "a::b", "a::bb", "missing"] {
                assert_eq!(index.position(name), names.iter().position(|n| *n == name));
            }
            for (path, module, member) in [
                ("self::a::b::Type::Case", "a::b", "Type::Case"),
                ("a::bb::Case", "a", "bb::Case"),
                ("aaa::b::Case", "aaa::b", "Case"),
                ("a::b", "a", "b"),
            ] {
                assert_eq!(
                    crate::split(path, &index),
                    Some((module.into(), member.into()))
                );
            }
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
        let app_mod = app_loader.load("main", None).expect("override should load");
        assert_eq!(app_mod.id, SourceId(0));
        assert_eq!(app_mod.syntax.items.len(), 1);

        let test_loader = SourceLoader::new(&project, None, &overrides, Target::Test);
        let test_mod = test_loader
            .load("main", None)
            .expect("override should load");
        assert_eq!(test_mod.syntax.items.len(), 2);

        let missing = app_loader.load("missing::mod", None);
        assert!(missing.is_err());
    }

    #[test]
    fn native_core_names_have_unique_public_declarations_without_source() {
        let mut names = std::collections::BTreeSet::new();
        for module in &library::MODULES {
            assert!(virtual_source(module.path).is_none());
            let (labels, parsed) = memobits_syntax::core_module(SourceId(0), module);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let mut actual = vec![];
            let mut spans = std::collections::BTreeSet::new();
            for item in &parsed.module.items {
                assert!(item.span.end <= labels.len());
                assert!(spans.insert(item.span.start));
                match &item.kind {
                    ItemKind::Type {
                        public: true, name, ..
                    }
                    | ItemKind::Interface {
                        public: true, name, ..
                    } => {
                        assert!(names.insert(name.clone()));
                        actual.push(name.as_str());
                    }
                    _ => {}
                }
            }
            let mut expected = module.names.to_vec();
            actual.sort_unstable();
            expected.sort_unstable();
            assert_eq!(actual, expected);
        }
    }
}
