//! Target-rooted module loading and import visibility validation.
//! Includes alias-aware source package loading and lexical expression-name
//! checking; type checking is a later pass.
// Emission, lowering and ABI helpers carry their context explicitly (layout, frame,
// function, locals, ...). Bundling those into one-use parameter structs would
// add indirection without clarifying the code, so the lint is allowed here.
#![allow(clippy::too_many_arguments)]

mod calls;
pub use calls::expand_field_defaults;
mod consts;
mod extensions;
mod field_defaults;
pub use field_defaults::default_initializer;
pub use field_defaults::PREFIX as FIELD_DEFAULT_PREFIX;
mod loader;
#[cfg(feature = "syntax-cache")]
mod module_cache;
#[cfg(feature = "syntax-cache")]
pub use module_cache::ModuleCache;
mod names;
mod permissions;
pub use permissions::{operation_name, RAW_CONSOLE};
mod symbols;
use loader::{virtual_source, ModuleIndex, SourceLoader};
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, SourceId, Span};
use memobits_project::{PackageCompilation, Project};
use memobits_syntax::{
    templates, AssociatedTypeBinding, InterfaceMethod, ItemKind, Module, Type, TypeArgument,
    TypeDefinition,
};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::rc::Rc;
type ImportMap = Rc<BTreeMap<String, String>>;
pub use symbols::{Symbol, SymbolId, SymbolKind, SymbolReference, SymbolTable};

pub use memobits_core::host::{console_api, provider, provider_path, CONSOLE_PATH, PROVIDERS};
use memobits_core::library;
pub use memobits_core::library::COLLECTIONS as CORE_COLLECTIONS_MODULE;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    Application,
    Library,
    /// Every project module, including its `test fn` items.
    Test,
}
#[derive(Hash, PartialEq)]
pub struct SourceModule {
    /// Qualified values mapped into a package namespace or resolved ahead of an
    /// implicit Core type with the same first segment.
    pub qualified_overrides: BTreeMap<String, String>,
    pub id: SourceId,
    pub path: std::path::PathBuf,
    pub text: String,
    pub syntax: Module,
}
#[derive(PartialEq)]
pub struct Resolution {
    pub package: String,
    /// Canonical package identity for each loaded source module.
    pub module_packages: BTreeMap<String, String>,
    /// Dependency alias namespace removed when assigning canonical module paths.
    pub module_namespaces: BTreeMap<String, String>,
    /// Fully-qualified package-local prelude mappings for each module.
    pub module_preludes: BTreeMap<String, BTreeMap<String, String>>,
    /// Selected binary function targets mapped to their Wasm import module and
    /// export name.
    pub binary_imports: BTreeMap<String, BinaryFunctionImport>,
    pub modules: BTreeMap<String, SourceModule>,
    pub diagnostics: Vec<Diagnostic>,
    /// Non-failing warnings from every parsed module (never abort a command).
    pub warnings: Vec<Diagnostic>,
    /// Explicit direct module imports, kept separate from symbol imports and preludes.
    pub module_imports: BTreeMap<String, BTreeSet<String>>,
    /// Canonical table of declared top-level symbols across loaded modules.
    pub symbols: SymbolTable,
}
#[derive(Hash, Clone, Debug, PartialEq, Eq)]
pub struct BinaryFunctionImport {
    pub module: String,
    pub name: String,
}
/// One extension declaration visible to a module under IFACE-04.
#[derive(Clone, Debug)]
pub struct ExtensionCandidate {
    pub package: String,
    pub module: String,
    pub public: bool,
    pub span: Span,
    pub target: Type,
    pub interface: Type,
    pub associated_types: Vec<AssociatedTypeBinding>,
    pub methods: Vec<InterfaceMethod>,
}
/// One inherent extension declaration visible to a module.
#[derive(Clone, Debug)]
pub struct InherentExtensionCandidate {
    pub package: String,
    pub module: String,
    pub public: bool,
    pub span: Span,
    pub target: Type,
    pub generic_parameters: Vec<memobits_syntax::GenericParameter>,
    pub methods: Vec<InterfaceMethod>,
}
impl Resolution {
    /// Follow `pub use` re-exports from `module::name` to the defining `(module, name)`.
    pub fn resolve_reexport(&self, module: &str, name: &str) -> Option<(String, String)> {
        resolve_reexport_in(&self.modules, module, name)
    }

    pub fn package_for_module(&self, module: &str) -> &str {
        // Keep provider declarations distinct from legacy externs with the same ABI name.
        if let Some(p) = provider(module) {
            return p.path;
        }
        self.module_packages
            .get(module)
            .map(String::as_str)
            .unwrap_or(&self.package)
    }

    /// Return extension declarations from every loaded module. Callers still
    /// need to apply direct-edge and visibility rules.
    pub fn all_extension_candidates(&self) -> Vec<ExtensionCandidate> {
        let mut candidates = Vec::new();
        for (declaring_module, source) in &self.modules {
            for item in &source.syntax.items {
                if let ItemKind::Extension {
                    public,
                    target,
                    interface,
                    associated_types,
                    methods,
                } = &item.kind
                {
                    candidates.push(ExtensionCandidate {
                        package: self
                            .module_packages
                            .get(declaring_module)
                            .cloned()
                            .unwrap_or_else(|| self.package.clone()),
                        module: declaring_module.clone(),
                        public: *public,
                        span: item.span,
                        target: target.clone(),
                        interface: interface.clone(),
                        associated_types: associated_types.clone(),
                        methods: methods.clone(),
                    });
                }
            }
        }
        candidates
    }

    /// Return local extension declarations plus public declarations from
    /// explicitly and directly imported modules. Symbol imports, preludes and
    /// transitive loads do not contribute candidates.
    pub fn extension_candidates(&self, module: &str) -> Vec<ExtensionCandidate> {
        let directly_imported = self.module_imports.get(module);
        self.all_extension_candidates()
            .into_iter()
            .filter(|candidate| {
                candidate.module == module
                    || (candidate.public
                        && directly_imported
                            .is_some_and(|imports| imports.contains(&candidate.module)))
            })
            .collect()
    }

    pub fn all_inherent_extension_candidates(&self) -> Vec<InherentExtensionCandidate> {
        self.modules
            .iter()
            .flat_map(|(module, source)| {
                source.syntax.items.iter().filter_map(|item| {
                    let ItemKind::InherentExtension {
                        public,
                        target,
                        generic_parameters,
                        methods,
                    } = &item.kind
                    else {
                        return None;
                    };
                    Some(InherentExtensionCandidate {
                        package: self
                            .module_packages
                            .get(module)
                            .cloned()
                            .unwrap_or_else(|| self.package.clone()),
                        module: module.clone(),
                        public: *public,
                        span: item.span,
                        target: target.clone(),
                        generic_parameters: generic_parameters.clone(),
                        methods: methods.clone(),
                    })
                })
            })
            .collect()
    }

    /// A Core receiver retains its public methods when its type is inferred.
    /// External packages still need a direct module import.
    pub fn inherent_scope(&self, caller: &str, owner: &str) -> bool {
        library::lookup(owner).is_some()
            || self
                .module_imports
                .get(caller)
                .is_some_and(|imports| imports.contains(owner))
    }

    pub fn inherent_extension_candidates(&self, module: &str) -> Vec<InherentExtensionCandidate> {
        self.all_inherent_extension_candidates()
            .into_iter()
            .filter(|candidate| {
                candidate.module == module
                    || (candidate.public && self.inherent_scope(module, &candidate.module))
            })
            .collect()
    }
}
struct Reference {
    from: Option<String>,
    path: String,
    span: Option<Span>,
    public: bool,
    requires_type: bool,
    /// With `requires_type`: a `const` is also accepted (type argument).
    or_const: bool,
    module_only: bool,
}
pub(crate) fn error(number: u16, message: String, span: Option<Span>) -> Diagnostic {
    let mut d = Diagnostic::new(
        DiagnosticCode::new(Category::Module, number).unwrap(),
        Severity::Error,
        message,
    );
    d.span = span;
    d
}
pub(crate) fn split(path: &str, project: &ModuleIndex<'_>) -> Option<(String, String)> {
    let path = path.strip_prefix("self::").unwrap_or(path);
    if let Some((module, member)) = memobits_core::host::cli_module(path) {
        return Some((module.into(), member.into()));
    }
    if let Some((p, member)) = provider_path(path) {
        return Some((p.path.into(), member.into()));
    }
    if path == "core::ops" {
        return Some(("core::ops".into(), String::new()));
    }
    if path == templates::ALLOC_MODULE {
        return Some((path.into(), String::new()));
    }
    if let Some(name) = path.strip_prefix("alloc::") {
        return Some((templates::ALLOC_MODULE.into(), name.into()));
    }
    if let Some(name) = path.strip_prefix("core::ops::") {
        return Some(("core::ops".into(), name.into()));
    }
    if let Some((module, name)) = library::split(path) {
        return Some((module.path.into(), name.into()));
    }
    // Prefer the longest known module prefix; remaining segments may name an
    // enum variant rather than another module.
    for (end, _) in path.rmatch_indices("::") {
        if project.position(&path[..end]).is_some() {
            return Some((path[..end].into(), path[end + 2..].into()));
        }
    }
    let (module, name) = path.rsplit_once("::")?;
    Some((module.into(), name.into()))
}

fn package_namespace(module: &str, alias: &str, packages: &PackageCompilation) -> String {
    match packages.namespace_for_module.get(module) {
        Some(parent) if !parent.is_empty() => format!("{parent}::{alias}"),
        _ => alias.to_owned(),
    }
}

/// Dependency aliases expose selected names, never private module paths.
fn unselected_package_path(module: &str, path: &[String], packages: &PackageCompilation) -> bool {
    let [alias, name, ..] = path else {
        return false;
    };
    let namespace = package_namespace(module, alias, packages);
    packages.package_namespaces.contains(&namespace)
        && !packages
            .exports
            .contains_key(&format!("{namespace}::{name}"))
}

// Only an exact path or a complete component prefix can be exported.
// Check longest first so a nested export shadows its parent.
fn exported_prefix<'a, 'b>(
    path: &'a str,
    exports: &'b BTreeMap<String, String>,
) -> Option<(&'b str, &'a str)> {
    if exports.is_empty() {
        return None;
    }
    std::iter::once(path.len())
        .chain(path.rmatch_indices("::").map(|(end, _)| end))
        .find_map(|end| {
            exports
                .get(&path[..end])
                .map(|target| (target.as_str(), &path[end..]))
        })
}

#[test]
fn exported_prefix_prefers_the_longest_complete_component() {
    let exports = BTreeMap::from([
        ("lib::item".into(), "outer".into()),
        ("lib::item::Name".into(), "inner".into()),
    ]);
    assert_eq!(
        exported_prefix("lib::item::Name", &exports),
        Some(("inner", ""))
    );
    assert_eq!(
        exported_prefix("lib::item::Name::Tag", &exports),
        Some(("inner", "::Tag"))
    );
    assert_eq!(
        exported_prefix("lib::item::Names", &exports),
        Some(("outer", "::Names"))
    );
    assert_eq!(exported_prefix("lib::items", &exports), None);
}

/// Qualify a source path in the importing module's package namespace.
pub fn expand_package_path(
    module: &str,
    path: &[String],
    packages: &PackageCompilation,
) -> Vec<String> {
    let joined = path.join("::");
    if memobits_core::host::cli_module(&joined).is_some()
        || provider_path(&joined).is_some()
        || joined == "core::ops"
        || joined.starts_with("core::ops::")
        || library::split(&joined).is_some()
        || joined == "alloc"
        || joined.starts_with("alloc::")
        || joined.starts_with("self::")
    {
        return path.to_vec();
    }
    let namespace = packages
        .namespace_for_module
        .get(module)
        .map(String::as_str)
        .unwrap_or("");
    // Binary stubs already use fully qualified paths for their ABI types.
    if packages.binary_module_sources.contains_key(module)
        && joined.starts_with(&format!("{namespace}::"))
    {
        return path.to_vec();
    }
    let candidate = if namespace.is_empty() {
        joined
    } else {
        format!("{namespace}::{joined}")
    };
    if let Some((target, suffix)) = exported_prefix(&candidate, &packages.exports) {
        return format!("{target}{suffix}")
            .split("::")
            .map(str::to_owned)
            .collect();
    }
    // This is a source spelling relative to the declaring package.
    // Its first module may have the same name as the consumer's alias.
    candidate.split("::").map(str::to_owned).collect()
}
// A concrete constant is named Owner::Interface::Member. Expand the
// caller's interface alias independently of the owner type's import.
fn expand_member(
    name: &str,
    owner_module: &str,
    imports: Option<&BTreeMap<String, String>>,
) -> String {
    let Some((owner, rest)) = name.split_once("::") else {
        return name.to_owned();
    };
    let Some((interface, member)) = rest.rsplit_once("::") else {
        return name.to_owned();
    };
    let (base, suffix) = interface.split_at(interface.find('<').unwrap_or(interface.len()));
    let expanded = imports
        .and_then(|map| map.get(base))
        .map(String::as_str)
        .unwrap_or(base);
    let canonical = expanded
        .strip_prefix(owner_module)
        .and_then(|s| s.strip_prefix("::"))
        .unwrap_or(expanded);
    format!("{owner}::{canonical}{suffix}::{member}")
}

pub(crate) fn is_core_module(name: &str) -> bool {
    name == "core::ops" || library::lookup(name).is_some()
}
pub(crate) fn is_project_module(project: &ModuleIndex<'_>, name: &str) -> bool {
    memobits_core::host::CLI_MODULES.contains(&name)
        || provider(name).is_some()
        || library::lookup(name).is_some()
        || virtual_source(name).is_some()
        || project.position(name).is_some()
}

/// Follow a variant's type aliases in their defining modules. The references
/// collected from each alias declaration independently check target visibility.
fn variant_definition<'a>(
    mut module: String,
    mut name: String,
    project: &ModuleIndex<'_>,
    modules: &'a BTreeMap<String, SourceModule>,
    imports: &BTreeMap<String, ImportMap>,
) -> Result<Option<&'a TypeDefinition>, AliasCycle> {
    let mut seen = BTreeSet::new();
    loop {
        if !seen.insert((module.clone(), name.clone())) {
            // Analysis diagnoses alias cycles at the declaration.
            return Err(AliasCycle);
        }
        if let Some((owner, declared)) = resolve_reexport_in(modules, &module, &name) {
            module = owner;
            name = declared;
        }
        let Some(source) = modules.get(&module) else {
            return Ok(None);
        };
        let definition = source
            .syntax
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Type {
                    name: candidate,
                    definition,
                    ..
                } if candidate == &name => Some(definition),
                _ => None,
            });
        match definition {
            Some(TypeDefinition::Enum(_)) => return Ok(definition),
            Some(TypeDefinition::Alias(target)) => {
                if target.path.first().is_some_and(|head| head == "\0enum")
                    || templates::lookup_type(target).is_some()
                {
                    return Ok(definition);
                }
                let [head, tail @ ..] = target.path.as_slice() else {
                    return Ok(None);
                };
                if tail.is_empty()
                    && source.syntax.items.iter().any(
                        |item| matches!(&item.kind, ItemKind::Type { name, .. } if name == head),
                    )
                {
                    name = head.clone();
                    continue;
                }
                let expanded = match imports[&module].get(head) {
                    Some(path) if tail.is_empty() => path.clone(),
                    Some(path) => format!("{}::{}", path, tail.join("::")),
                    None if tail.is_empty() => return Ok(None),
                    None => target.path.join("::"),
                };
                let Some((target_module, target_name)) = split(&expanded, project) else {
                    return Ok(None);
                };
                module = target_module;
                name = target_name;
            }
            _ => return Ok(None),
        }
    }
}

struct AliasCycle;

fn variant_exists(
    module: String,
    name: String,
    variant: &str,
    project: &ModuleIndex<'_>,
    modules: &BTreeMap<String, SourceModule>,
    imports: &BTreeMap<String, ImportMap>,
) -> bool {
    match variant_definition(module, name, project, modules, imports) {
        Err(AliasCycle) => true,
        Ok(Some(TypeDefinition::Enum(variants))) => {
            variants.iter().any(|candidate| candidate.name == variant)
        }
        Ok(Some(TypeDefinition::Alias(target)))
            if target.path.first().is_some_and(|head| head == "\0enum") =>
        {
            target
                .path
                .iter()
                .skip(1)
                .any(|candidate| candidate == variant)
        }
        Ok(Some(TypeDefinition::Alias(target))) => templates::lookup_type(target)
            .is_some_and(|template| template.variant_index(variant).is_some()),
        _ => false,
    }
}

/// Fold module-level constants of one standalone module (no imports): evaluate
/// them, inline their uses and drop the const items.
pub fn fold_standalone_constants(module: &mut Module) -> Vec<Diagnostic> {
    let mut modules = [("source".to_owned(), module)];
    consts::fold(
        &mut modules,
        &|_| None,
        &BTreeSet::new(),
        &BTreeMap::new(),
        None,
    )
}

/// Resolve explicit imports from one package's modules.
pub fn resolve(project: &Project, target: Target) -> Resolution {
    resolve_with_packages(project, target, None, &BTreeMap::new(), None)
}

/// Resolve a package graph using its alias-qualified source compilation view.
pub fn resolve_packages(compilation: &PackageCompilation, target: Target) -> Resolution {
    resolve_packages_with_source_overrides(compilation, target, &BTreeMap::new())
}

/// Resolve a package compilation using in-memory text for matching canonical
/// source paths. Editor clients can analyze unsaved buffers without mutating
/// workspace files.
pub fn resolve_packages_with_source_overrides(
    compilation: &PackageCompilation,
    target: Target,
    source_overrides: &BTreeMap<std::path::PathBuf, String>,
) -> Resolution {
    resolve_with_packages(
        &compilation.project,
        target,
        Some(compilation),
        source_overrides,
        None,
    )
}

/// Cache exact modules and eligible unchanged declaration prefixes by module
/// name. Resolution, resource substitution and test filtering work on
/// fresh copies. Unreachable modules disappear on the next resolve.
#[derive(Default)]
pub struct ParseCache {
    entries: BTreeMap<String, LiveParse>,
    hits: usize,
    rebased: usize,
}

#[derive(Default)]
struct LiveParse {
    parsed: memobits_syntax::ParsedSource,
    visited: bool,
}

impl ParseCache {
    pub fn hits(&self) -> usize {
        self.hits
    }

    /// Whole-file hits moved to a different source ID in the last resolve.
    pub fn rebased(&self) -> usize {
        self.rebased
    }

    pub fn resolve(
        &mut self,
        compilation: &PackageCompilation,
        target: Target,
        sources: &BTreeMap<std::path::PathBuf, String>,
    ) -> Resolution {
        self.hits = 0;
        self.rebased = 0;
        let result = resolve_with_packages(
            &compilation.project,
            target,
            Some(compilation),
            sources,
            Some(self),
        );
        self.entries
            .retain(|_, entry| std::mem::take(&mut entry.visited));
        result
    }
}

trait ParseSource {
    fn parse(
        &mut self,
        module: &str,
        source: SourceId,
        text: &str,
        from_disk: bool,
    ) -> memobits_syntax::ParseResult;
}

impl ParseSource for ParseCache {
    fn parse(
        &mut self,
        module: &str,
        source: SourceId,
        text: &str,
        _: bool,
    ) -> memobits_syntax::ParseResult {
        // The resolved revision already owns a complete tree. Avoid retaining
        // a second raw tree for very large buffers, including on exact hits.
        const MAX_CACHED_BYTES: usize = 1024 * 1024;
        if text.len() >= MAX_CACHED_BYTES {
            self.entries.remove(module);
            return memobits_syntax::parse(source, text);
        }
        // A new file can claim an earlier ID before its previous occupant is
        // visited. Keep each module's revision independent of traversal order.
        let entry = match self.entries.get_mut(module) {
            Some(entry) => entry,
            None => self.entries.entry(module.to_owned()).or_default(),
        };
        entry.visited = true;
        let previous = entry.parsed.source_id();
        let (parsed, exact) = entry.parsed.update(source, text);
        self.hits += usize::from(exact);
        self.rebased += usize::from(exact && previous != Some(source));
        parsed
    }
}

fn scoped_prelude(
    fallback: &ImportMap,
    names: &BTreeSet<String>,
    aliases: &BTreeMap<String, String>,
) -> ImportMap {
    let mut scoped = Rc::clone(fallback);
    for name in names {
        if scoped.contains_key(name) {
            Rc::make_mut(&mut scoped).remove(name);
        }
    }
    if !aliases.is_empty() {
        Rc::make_mut(&mut scoped).extend(aliases.iter().map(|(k, v)| (k.clone(), v.clone())));
    }
    scoped
}

#[test]
fn scoped_preludes_match_independent_maps_without_leaking_shadows_or_aliases() {
    let fallback = Rc::new(BTreeMap::from([
        ("A".to_owned(), "core::A".to_owned()),
        ("B".to_owned(), "core::B".to_owned()),
    ]));
    for names in [
        BTreeSet::from(["other".to_owned()]),
        BTreeSet::from(["A".to_owned()]),
    ] {
        for aliases in [
            BTreeMap::new(),
            BTreeMap::from([("B".to_owned(), "pkg::B".to_owned())]),
        ] {
            let mut expected = aliases.clone();
            for (name, path) in fallback.iter() {
                if !names.contains(name) {
                    expected.entry(name.clone()).or_insert_with(|| path.clone());
                }
            }
            let mut actual = scoped_prelude(&fallback, &names, &aliases);
            assert_eq!(*actual, expected);
            assert_eq!(Rc::ptr_eq(&actual, &fallback), expected == *fallback);
            Rc::make_mut(&mut actual).insert("A".to_owned(), "local::A".to_owned());
            assert_eq!(fallback["A"], "core::A");
        }
    }
}

fn resolve_with_packages(
    project: &Project,
    target: Target,
    packages: Option<&PackageCompilation>,
    source_overrides: &BTreeMap<std::path::PathBuf, String>,
    mut cache: Option<&mut dyn ParseSource>,
) -> Resolution {
    let mut result = Resolution {
        package: project.manifest.package.name.clone(),
        module_packages: packages
            .map(|packages| packages.package_for_module.clone())
            .unwrap_or_default(),
        module_namespaces: packages
            .map(|packages| packages.namespace_for_module.clone())
            .unwrap_or_default(),
        module_preludes: packages
            .map(|packages| packages.preludes.clone())
            .unwrap_or_default(),
        binary_imports: packages
            .map(|packages| {
                packages
                    .binary_exports
                    .iter()
                    .map(|export| {
                        (
                            export.path.clone(),
                            BinaryFunctionImport {
                                module: export.wasm_module.clone(),
                                name: export.export_alias.clone(),
                            },
                        )
                    })
                    .collect()
            })
            .unwrap_or_default(),
        modules: BTreeMap::new(),
        diagnostics: vec![],
        warnings: vec![],
        module_imports: BTreeMap::new(),
        symbols: SymbolTable::default(),
    };
    if project
        .modules
        .iter()
        .any(|m| memobits_core::host::cli_module(&m.name).is_some())
    {
        result.diagnostics.push(error(
            11,
            "CLI service module paths are reserved".into(),
            None,
        ));
        return result;
    }
    // Classify each project module once. Diagnose in provider order even
    // when the first source conflict belongs to a later provider.
    let mut reserved = BTreeSet::new();
    let mut has_host_module = false;
    for module in &project.modules {
        has_host_module |= module.name == "host" || module.name.starts_with("host::");
        if let Some((provider, _)) = provider_path(&module.name) {
            reserved.insert(provider.path);
        }
    }
    for p in PROVIDERS {
        if reserved.contains(p.path)
            || packages.is_some_and(|packages| packages.exports.contains_key(p.path))
        {
            result.diagnostics.push(error(
                11,
                format!(
                    "module path `{}` is reserved for the {} provider",
                    p.path, p.capability
                ),
                None,
            ));
            return result;
        }
    }
    if project
        .modules
        .iter()
        .any(|module| module.name == "core::ops")
    {
        result.diagnostics.push(error(
            11,
            "module path `core::ops` is reserved for the compiler-provided core module".into(),
            None,
        ));
        return result;
    }
    if project
        .modules
        .iter()
        .any(|module| module.name == templates::ALLOC_MODULE)
    {
        result.diagnostics.push(error(
            11,
            "module name `alloc` is reserved for the compiler-provided alloc module".into(),
            None,
        ));
        return result;
    }
    let mut pending = Vec::new();
    match target {
        Target::Application => match &project.manifest.package.entry {
            Some(entry) => pending.push(Reference {
                from: None,
                path: entry.clone(),
                span: None,
                public: false,
                requires_type: false,
                or_const: false,
                module_only: false,
            }),
            None => result.diagnostics.push(error(
                1,
                "application target requires package.entry".into(),
                None,
            )),
        },
        Target::Test => {
            for module in &project.modules {
                pending.push(Reference {
                    from: None,
                    path: module.name.clone(),
                    span: None,
                    public: false,
                    requires_type: false,
                    or_const: false,
                    module_only: true,
                });
            }
        }
        Target::Library => {
            if project.manifest.export.is_empty() {
                result
                    .diagnostics
                    .push(error(1, "library target requires exports".into(), None));
            }
            for path in project.manifest.export.values() {
                pending.push(Reference {
                    from: None,
                    path: path.clone(),
                    span: None,
                    public: true,
                    requires_type: false,
                    or_const: false,
                    module_only: false,
                });
            }
        }
    }
    let mut visited = BTreeSet::new();
    let mut references = Vec::new();
    let mut symbol_uses = Vec::new();
    let mut unresolved_by_module = Vec::new();
    let mut defaults = field_defaults::Defaults::default();
    let mut imports = BTreeMap::new();
    let loader = SourceLoader::new(project, packages, source_overrides, target);
    let index = &loader.index;
    // Most modules have the same Core fallback names. Only local shadows,
    // package preludes and explicit symbol imports require a private map.
    let mut fallback = BTreeMap::new();
    for library in library::MODULES.iter() {
        for &name in library.names {
            fallback
                .entry(name.to_owned())
                .or_insert_with(|| format!("{}::{name}", library.path));
        }
    }
    let fallback = Rc::new(fallback);
    let mut missing_services = BTreeSet::new();
    while let Some(reference) = pending.pop() {
        if let Some((provider, _)) = provider_path(&reference.path) {
            if !reference
                .from
                .as_deref()
                .is_some_and(|m| memobits_core::host::CLI_MODULES.contains(&m))
            {
                result.diagnostics.push(error(
                    4,
                    format!("obsolete host import, use {}", provider.cli_module()),
                    reference.span,
                ));
                continue;
            }
        }
        if let Some(path) = reference.path.strip_prefix("host::").filter(|path| {
            PROVIDERS
                .iter()
                .any(|p| path.split("::").next() == Some(p.capability))
                || (!has_host_module
                    && !packages.is_some_and(|p| p.package_namespaces.contains("host")))
        }) {
            let target = project.manifest.host_name().unwrap_or("none");
            let cli = memobits_core::host::cli_module(&reference.path);
            let service = cli
                .map(|(name, _)| name)
                .unwrap_or_else(|| path.split("::").next().unwrap());
            let matches = |provider: &memobits_core::host::Provider| {
                provider.capability == service || provider.cli_module() == service
            };
            let known = PROVIDERS.iter().any(matches);
            let requested = project.manifest.host.as_ref().is_some_and(|h| {
                PROVIDERS
                    .iter()
                    .any(|p| matches(p) && h.requests(p.capability))
            });
            if !known || target != "cli" || !requested {
                if !missing_services.insert(service.to_owned()) {
                    continue;
                }
                let reason = if known && target == "cli" {
                    let service = PROVIDERS
                        .iter()
                        .filter(|p| matches(p))
                        .map(|p| p.capability)
                        .collect::<Vec<_>>()
                        .join(" or ");
                    format!("request {service} in permissions.required or permissions.optional")
                } else {
                    "this target has no provider for the service".into()
                };
                result.diagnostics.push(error(
                    4,
                    format!("host service '{service}' unavailable for target '{target}': {reason}"),
                    reference.span,
                ));
                continue;
            }
        }
        let module = if reference.module_only {
            if is_project_module(index, &reference.path)
                || packages
                    .is_some_and(|packages| packages.package_namespaces.contains(&reference.path))
            {
                Some(reference.path.clone())
            } else {
                None
            }
        } else {
            split(&reference.path, index).map(|(module, _)| module)
        };
        let Some(module) = module else {
            result.diagnostics.push(error(
                2,
                format!("expected a module-qualified definition: {}", reference.path),
                reference.span,
            ));
            continue;
        };
        if reference.module_only {
            if let Some(from) = &reference.from {
                let imports = result.module_imports.entry(from.clone()).or_default();
                if let Some(packages) = packages.filter(|p| p.package_namespaces.contains(&module))
                {
                    let owner = packages.namespace_aliases.get(&module).unwrap_or(&module);
                    imports.extend(
                        packages
                            .namespace_for_module
                            .iter()
                            .filter(|(_, namespace)| *namespace == owner)
                            .map(|(name, _)| name.clone()),
                    );
                } else {
                    imports.insert(module.clone());
                }
            }
        } else {
            references.push(reference);
        }
        if packages.is_some_and(|packages| packages.package_namespaces.contains(&module)) {
            continue;
        }
        if !visited.insert(module.clone()) {
            continue;
        }
        let loaded = match loader.load(&module, cache.as_deref_mut()) {
            Ok(loaded) => loaded,
            Err(diag) => {
                result.diagnostics.push(diag);
                continue;
            }
        };
        let id = loaded.id;
        result.diagnostics.extend(loaded.diagnostics);
        result.warnings.extend(loaded.warnings);
        let mut parsed = memobits_syntax::ParseResult {
            module: loaded.syntax,
            loop_labels: Vec::new(),
            diagnostics: Vec::new(),
            warnings: Vec::new(),
        };
        // Dependency tests belong to the library's own test target.
        // Exclude them before collecting names or following test-only calls.
        if result
            .module_namespaces
            .get(&module)
            .is_some_and(|ns| !ns.is_empty())
        {
            parsed
                .module
                .items
                .retain(|item| !matches!(item.kind, ItemKind::Function { test: true, .. }));
        }
        // Resource paths are rooted at the declaring package manifest.
        if !loaded.path.as_os_str().is_empty() && loaded.text.contains("embed_") {
            let root = match packages {
                Some(packages) => packages.resource_roots.get(&module).map(|p| p.as_path()),
                None => project.manifest_path.parent(),
            };
            if let Some(root) = root {
                let prelude = packages
                    .and_then(|p| p.preludes.get(&module))
                    .unwrap_or(&project.manifest.prelude);
                memobits_project::expand_resources(
                    &mut parsed.module,
                    root,
                    prelude,
                    &mut result.diagnostics,
                );
            }
        }
        defaults.register(&module, &mut parsed.module);
        let mut names = BTreeSet::new();
        for item in &parsed.module.items {
            let name = match &item.kind {
                ItemKind::Function { name, .. }
                | ItemKind::Type { name, .. }
                | ItemKind::Interface { name, .. }
                | ItemKind::Const { name, .. } => Some(name.clone()),
                ItemKind::Extension { .. } | ItemKind::InherentExtension { .. } => None,
                ItemKind::Use { path, alias, .. } => {
                    if packages.is_some_and(|p| unselected_package_path(&module, path, p)) {
                        result.diagnostics.push(error(
                            2,
                            format!(
                                "unresolved name '{}': package import '{}' is not a selected export",
                                path.last().expect("qualified import"), path.join("::")
                            ),
                            Some(item.span),
                        ));
                        continue;
                    }
                    let expanded = packages
                        .map(|packages| expand_package_path(&module, path, packages))
                        .unwrap_or_else(|| path.clone())
                        .join("::");
                    let module_only = expanded == "core::ops"
                        || is_project_module(index, &expanded)
                        || packages.is_some_and(|packages| {
                            packages.package_namespaces.contains(&expanded)
                        });
                    pending.push(Reference {
                        from: Some(module.clone()),
                        path: expanded,
                        span: Some(item.span),
                        public: true,
                        requires_type: false,
                        or_const: false,
                        module_only,
                    });
                    (!module_only)
                        .then(|| alias.clone().or_else(|| path.last().cloned()))
                        .flatten()
                }
            };
            if let Some(name) = name {
                if !names.insert(name.clone()) {
                    result.diagnostics.push(error(
                        5,
                        format!("duplicate module binding '{name}'"),
                        Some(item.span),
                    ));
                }
            }
        }
        let mut module_prelude = if library::lookup(&module).is_some() {
            BTreeMap::new()
        } else {
            packages
                .and_then(|packages| packages.preludes.get(&module))
                .unwrap_or(&project.manifest.prelude)
                .clone()
        };
        // Offer Core names to the checker without loading any library. Project
        // bindings, imports and manifest aliases always take precedence.
        let checker_prelude = scoped_prelude(&fallback, &names, &module_prelude);
        for (alias, path) in &module_prelude {
            if !names.insert(alias.clone()) {
                result.diagnostics.push(error(
                    5,
                    format!("prelude name '{alias}' conflicts with a module binding"),
                    None,
                ));
            }
            pending.push(Reference {
                from: Some(module.clone()),
                path: path.clone(),
                span: None,
                public: true,
                requires_type: false,
                or_const: false,
                module_only: false,
            });
        }
        // Public APIs cannot expose module-private local types. Imported type
        // visibility is validated through their references separately.
        let private_types: BTreeSet<&str> = parsed
            .module
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Type {
                    public: false,
                    name,
                    ..
                } => Some(name.as_str()),
                _ => None,
            })
            .collect();
        let mut type_imports = checker_prelude.clone();
        for item in &parsed.module.items {
            if let ItemKind::Use { path, alias, .. } = &item.kind {
                let expanded = packages
                    .map(|packages| expand_package_path(&module, path, packages))
                    .unwrap_or_else(|| path.clone())
                    .join("::");
                if is_project_module(index, &expanded)
                    || packages
                        .is_some_and(|packages| packages.package_namespaces.contains(&expanded))
                {
                    continue;
                }
                if let Some(name) = alias.as_ref().or(path.last()) {
                    Rc::make_mut(&mut type_imports).insert(name.clone(), expanded);
                }
            }
        }
        for item in &parsed.module.items {
            let mut exposed = Vec::new();
            let mut exposed_generics = HashSet::new();
            match &item.kind {
                ItemKind::Const {
                    public: true,
                    ty,
                    name,
                    ..
                } => {
                    exposed.push(ty);
                    if let Some((owner, _)) = name.split_once("::") {
                        if private_types.contains(owner) {
                            result.diagnostics.push(error(
                                10,
                                format!("public constant exposes private type '{owner}'"),
                                Some(item.span),
                            ));
                        }
                    }
                }
                ItemKind::Function {
                    public: true,
                    parameters,
                    result,
                    ..
                } => {
                    exposed.extend(parameters.iter().map(|p| &p.ty));
                    exposed.extend(result.iter());
                }
                ItemKind::Type {
                    public: true,
                    definition,
                    base,
                    ..
                } => {
                    exposed.extend(base.iter());
                    match definition {
                        memobits_syntax::TypeDefinition::Alias(ty) => exposed.push(ty),
                        memobits_syntax::TypeDefinition::Bodyless => {}
                        memobits_syntax::TypeDefinition::Struct(fields) => {
                            exposed.extend(fields.iter().filter(|f| f.public).map(|f| &f.ty))
                        }
                        memobits_syntax::TypeDefinition::Enum(variants) => {
                            exposed.extend(variants.iter().flat_map(|v| &v.payload))
                        }
                    }
                }
                ItemKind::Interface {
                    public: true,
                    methods,
                    generic_parameters,
                    ..
                } => {
                    exposed_generics.extend(generic_parameters.iter().map(|p| p.name.as_str()));
                    for method in methods {
                        exposed.extend(method.parameters.iter().map(|parameter| &parameter.ty));
                        exposed.extend(method.result.iter());
                    }
                }
                ItemKind::Extension {
                    public: true,
                    target,
                    interface,
                    associated_types: _,
                    methods,
                } => {
                    exposed.push(target);
                    exposed.push(interface);
                    for method in methods {
                        exposed.extend(method.parameters.iter().map(|parameter| &parameter.ty));
                        exposed.extend(method.result.iter());
                    }
                }
                ItemKind::InherentExtension {
                    public: true,
                    target,
                    generic_parameters,
                    methods,
                } => {
                    exposed_generics.extend(
                        generic_parameters
                            .iter()
                            .filter(|&parameter| {
                                matches!(
                                    parameter.kind,
                                    memobits_syntax::GenericParameterKind::Type
                                )
                            })
                            .map(|parameter| parameter.name.as_str()),
                    );
                    exposed.push(target);
                    for method in methods {
                        exposed.extend(method.parameters.iter().map(|parameter| &parameter.ty));
                        exposed.extend(method.result.iter());
                    }
                }
                _ => {}
            }
            while let Some(ty) = exposed.pop() {
                if ty.path.len() == 1 && exposed_generics.contains(ty.path[0].as_str()) {
                    continue;
                }
                exposed.extend(ty.arguments.iter().filter_map(|argument| match argument {
                    TypeArgument::Type(ty) | TypeArgument::Reference { referent: ty, .. } => {
                        Some(ty)
                    }
                    TypeArgument::TupleField { ty, .. } => Some(ty),
                    TypeArgument::Integer(_) => None,
                    TypeArgument::Const(_) => None,
                }));
                let qualified = if ty.path.len() == 1 {
                    type_imports
                        .get(&ty.path[0])
                        .cloned()
                        .unwrap_or_else(|| ty.path[0].clone())
                } else {
                    ty.path.join("::")
                };
                let local_name = if !qualified.contains("::") {
                    Some(qualified.as_str())
                } else {
                    let normalized = qualified.strip_prefix("self::").unwrap_or(&qualified);
                    normalized
                        .strip_prefix(&format!("{module}::"))
                        .filter(|name| !name.contains("::"))
                };
                if local_name.is_some_and(|name| private_types.contains(name)) {
                    result.diagnostics.push(error(
                        10,
                        format!("public signature exposes private type '{}'", qualified),
                        Some(ty.span),
                    ));
                }
            }
        }
        if let Some(packages) = packages {
            for item in &mut parsed.module.items {
                if let ItemKind::Use { path, alias, .. } = &mut item.kind {
                    let expanded = expand_package_path(&module, path, packages);
                    if alias.is_none() && expanded.last() != path.last() {
                        *alias = path.last().cloned();
                    }
                    *path = expanded;
                }
            }
        }
        let mut direct_uses = Vec::new();
        let mut unresolved = Vec::new();
        let (diagnostics, mut qualified) = names::check(
            &parsed.module,
            checker_prelude,
            packages.map(|p| &p.package_namespaces),
            is_core_module(&module),
            project.manifest.alloc(),
            &mut direct_uses,
            &mut unresolved,
        );
        if !unresolved.is_empty() {
            unresolved_by_module.push((module.clone(), unresolved));
        }
        let expand = |path: String| {
            if let Some(packages) = packages {
                expand_package_path(
                    &module,
                    &path.split("::").map(str::to_owned).collect::<Vec<_>>(),
                    packages,
                )
                .join("::")
            } else {
                path
            }
        };
        // A package namespace import does not load its export modules.
        // Keep only actual package paths on the normal visibility-checking
        // path. Other deferred names contribute symbol uses without loading
        // unknown modules or changing type-analysis diagnostics.
        qualified.retain_mut(|(path, site, _)| {
            if !site.deferred {
                return true;
            }
            if site.shadowed {
                return false;
            }
            if let (false, Some(p), Some((alias, _))) =
                (site.expanded, packages, path.split_once("::"))
            {
                if p.package_namespaces
                    .contains(&package_namespace(&module, alias, p))
                {
                    return true;
                }
            }
            direct_uses.push((*site, std::mem::take(path)));
            false
        });
        for (site, name) in direct_uses {
            // An associated function is a local symbol named Type::name.
            let target = if let Some(path) = type_imports.get(&name) {
                split(path, index)
            } else if name.contains("::") && !names.contains(&name) {
                split(&expand(name), index)
            } else {
                Some((module.clone(), name))
            };
            if let Some(target) = target {
                symbol_uses.push((site, target));
            }
        }
        result.diagnostics.extend(diagnostics);
        // A type parameter masks a fallback. A qualified path may instead
        // name an existing project module or a source package export.
        let mut qualified_overrides = BTreeMap::new();
        qualified.retain_mut(|(path, site, _)| {
            let Some((library, item)) = library::split(path) else {
                return true;
            };
            if site.shadowed {
                return false;
            }
            let name = if let Some((head, _)) = item.split_once("::") {
                let original = expand(item.to_owned());
                if split(&original, index)
                    .is_some_and(|(owner, _)| is_project_module(index, &owner))
                    || packages.is_some_and(|p| {
                        unselected_package_path(
                            &module,
                            &item.split("::").map(str::to_owned).collect::<Vec<_>>(),
                            p,
                        )
                    })
                {
                    qualified_overrides.insert(item.to_owned(), original);
                    *path = item.to_owned();
                    site.expanded = false;
                    return true;
                }
                head
            } else {
                item
            };
            if library.names.contains(&name)
                && !names.contains(name)
                && !module_prelude.contains_key(name)
            {
                module_prelude.insert(name.to_owned(), format!("{}::{name}", library.path));
            }
            true
        });
        result
            .module_preludes
            .insert(module.clone(), module_prelude.clone());
        for (path, site, requires) in qualified {
            let span = site.span;
            if !site.expanded
                && packages.is_some_and(|p| {
                    unselected_package_path(
                        &module,
                        &path.split("::").map(str::to_owned).collect::<Vec<_>>(),
                        p,
                    )
                })
            {
                result.diagnostics.push(error(
                    2,
                    format!("package path '{path}' is not a selected export"),
                    Some(span),
                ));
                continue;
            }
            let path = if site.expanded {
                path
            } else {
                let target = expand(path.clone());
                // The type checker still sees the original qualified expression.
                if !site.shadowed && target != path {
                    qualified_overrides.insert(path, target.clone());
                }
                target
            };
            if !site.shadowed {
                if let Some(target) = split(&path, index) {
                    symbol_uses.push((site, target));
                }
            }
            pending.push(Reference {
                from: Some(module.clone()),
                path,
                span: Some(span),
                public: true,
                requires_type: requires != names::Requires::Any,
                or_const: requires == names::Requires::TypeOrConst,
                module_only: false,
            });
        }
        imports.insert(module.clone(), type_imports);
        result.modules.insert(
            module,
            SourceModule {
                qualified_overrides,
                id,
                path: loaded.path,
                text: loaded.text,
                syntax: parsed.module,
            },
        );
    }
    // Imported variants are candidates, never global bindings. The
    // expected type selects the nominal identity during type checking.
    for (module, unresolved) in unresolved_by_module {
        let mut candidates = BTreeSet::new();
        for path in imports[&module].values() {
            let Some((owner, ty)) = split(path, index) else {
                continue;
            };
            if let Ok(Some(TypeDefinition::Enum(variants))) =
                variant_definition(owner, ty, index, &result.modules, &imports)
            {
                candidates.extend(
                    variants
                        .iter()
                        .map(|v| (v.name.clone(), !v.payload.is_empty())),
                );
            }
        }
        for (name, diagnostic) in unresolved {
            if !candidates.contains(&name) {
                result.diagnostics.push(diagnostic);
            }
        }
    }
    for reference in references {
        let (module, name) = split(&reference.path, index).unwrap();
        let Some(source) = result.modules.get(&module) else {
            continue;
        };
        let name = expand_member(
            &name,
            &module,
            reference
                .from
                .as_ref()
                .and_then(|from| imports.get(from))
                .map(Rc::as_ref),
        );
        // `Type::name` may name an associated function, which the module
        // declares as a function called `Type::name`.
        let associated = name.contains("::") && source.syntax.items.iter().any(
                |item| matches!(&item.kind, ItemKind::Function { name: n, test: false, .. } | ItemKind::Const { name:n,.. } if *n == name),
            );
        let (definition_name, variant) = if associated {
            (name.as_str(), None)
        } else {
            name.split_once("::")
                .map_or((name.as_str(), None), |(n, v)| (n, Some(v)))
        };
        let (resolved_module, resolved_def_name, declaration) = if let Some(decl) =
            find_declaration(&source.syntax, definition_name)
        {
            (module.clone(), definition_name.to_owned(), Some(decl))
        } else if let Some((target_module, target_name)) =
            resolve_reexport_in(&result.modules, &module, definition_name)
        {
            let decl = result
                .modules
                .get(&target_module)
                .and_then(|target_source| find_declaration(&target_source.syntax, &target_name));
            (target_module, target_name, decl)
        } else {
            (module.clone(), definition_name.to_owned(), None)
        };
        match declaration {
            None => {
                let mut diagnostic = error(
                    6,
                    format!("definition '{}::{name}' does not exist", module),
                    reference.span,
                );
                if module == templates::ALLOC_MODULE {
                    diagnostic.help = match definition_name {
                        "Queue" => Some("use `Queue<T>` without an `alloc` import".into()),
                        "IntSet" => Some("use `IntSet` without an `alloc` import".into()),
                        "IntMap" => Some("use `IntMap<V>` without an `alloc` import".into()),
                        _ => None,
                    };
                }
                result.diagnostics.push(diagnostic);
            }
            Some((false, ..))
                if reference.public && reference.from.as_deref() != Some(&resolved_module) =>
            {
                result.diagnostics.push(error(
                    7,
                    format!("definition '{}::{name}' is private", module),
                    reference.span,
                ))
            }
            Some((_, is_type, _))
                if variant.is_some_and(|variant| {
                    !is_type
                        || !variant_exists(
                            resolved_module.clone(),
                            resolved_def_name.clone(),
                            variant,
                            index,
                            &result.modules,
                            &imports,
                        )
                }) =>
            {
                let message = if module == templates::ALLOC_MODULE && definition_name == "List" {
                    format!(
                        "definition '{}::{name}' does not exist; `List` has no associated functions — create a List with `[]` or `[...]`",
                        module
                    )
                } else {
                    format!("definition '{}::{name}' does not exist", module)
                };
                result.diagnostics.push(error(6, message, reference.span))
            }
            Some((_, _, true)) if reference.requires_type && reference.or_const => {}
            Some((_, is_type, _)) if reference.requires_type && (!is_type || variant.is_some()) => {
                result.diagnostics.push(error(
                    8,
                    format!("definition '{}::{name}' is not a type", module),
                    reference.span,
                ))
            }
            Some((_, _, true)) if reference.from.is_none() => result.diagnostics.push(error(
                9,
                "a const cannot be an application entry or a library export".into(),
                reference.span,
            )),
            Some((_, is_type, _))
                if reference.from.is_none()
                    && !reference.public
                    && (is_type || variant.is_some()) =>
            {
                result.diagnostics.push(error(
                    9,
                    "application entry must be a function".into(),
                    reference.span,
                ))
            }
            _ => {}
        }
    }
    {
        let prelude: BTreeSet<String> = packages
            .map(|packages| {
                packages
                    .preludes
                    .values()
                    .flat_map(|prelude| prelude.keys().cloned())
                    .collect()
            })
            .unwrap_or_else(|| project.manifest.prelude.keys().cloned().collect());
        let mut modules: Vec<(String, &mut Module)> = result
            .modules
            .iter_mut()
            .map(|(name, source)| (name.clone(), &mut source.syntax))
            .collect();
        let diagnostics = consts::fold(
            &mut modules,
            &|path| split(path, index),
            &prelude,
            &imports,
            packages,
        );
        result.diagnostics.extend(diagnostics);
    }
    result.modules.remove(templates::ALLOC_MODULE);
    let default_owners = calls::desugar_named_and_default_calls(&mut result, &defaults);
    extensions::check_extension_conformance(index, &mut result);
    // Constant signatures participate in conformance, never in receiver dispatch.
    for source in result.modules.values_mut() {
        for item in &mut source.syntax.items {
            if let ItemKind::Extension { methods, .. } | ItemKind::Interface { methods, .. } =
                &mut item.kind
            {
                methods.retain(|m| !m.constant);
            }
        }
    }
    let mut symbols = SymbolTable::from_resolution(&result);
    for (site, (module, name)) in symbol_uses {
        symbols.record_use(&result, site, &module, &name);
    }
    symbols.default_owners = default_owners;
    result.symbols = symbols;
    result
}

fn find_declaration(syntax: &Module, definition_name: &str) -> Option<(bool, bool, bool)> {
    syntax.items.iter().find_map(|item| match &item.kind {
        // A generated initializer cannot be selected as an entry or export.
        ItemKind::Function { name, .. } if name.starts_with(field_defaults::PREFIX) => None,
        // Test functions cannot be named from any source.
        ItemKind::Function { test: true, .. } => None,
        ItemKind::Const {
            public, name: n, ..
        } if n == definition_name => Some((*public, false, true)),
        ItemKind::Function {
            public, name: n, ..
        }
        | ItemKind::Type {
            public, name: n, ..
        }
        | ItemKind::Interface {
            public, name: n, ..
        } if n == definition_name => {
            let is_type = matches!(
                item.kind,
                ItemKind::Type { .. } | ItemKind::Interface { .. }
            );
            Some((*public, is_type, false))
        }
        _ => None,
    })
}

fn resolve_reexport_in(
    modules: &BTreeMap<String, SourceModule>,
    module: &str,
    name: &str,
) -> Option<(String, String)> {
    let mut current_module = module.to_string();
    let mut current_name = name.to_string();
    let mut seen = HashSet::new();
    for depth in 0.. {
        if !seen.insert((current_module.clone(), current_name.clone())) {
            return None;
        }
        let source = modules.get(&current_module)?;
        if depth > 0 && find_declaration(&source.syntax, &current_name).is_some() {
            return Some((current_module, current_name));
        }
        let next = source
            .syntax
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Use {
                    public: true,
                    path,
                    alias,
                    ..
                } if path.len() >= 2 => {
                    let exported = alias
                        .as_deref()
                        .or_else(|| path.last().map(String::as_str))?;
                    if exported == current_name {
                        Some((
                            path[..path.len() - 1].join("::"),
                            path.last().unwrap().clone(),
                        ))
                    } else {
                        None
                    }
                }
                _ => None,
            });
        let (next_module, next_name) = next?;
        current_module = next_module;
        current_name = next_name;
    }
    None
}
