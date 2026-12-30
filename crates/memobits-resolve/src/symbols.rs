use crate::Resolution;
use memobits_diagnostics::Span;
use memobits_syntax::ItemKind;
use std::collections::BTreeMap;

/// Stable per-compilation identifier for a declared top-level symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymbolId(pub u32);

/// Classification of a top-level declaration in a resolved module.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymbolKind {
    Function,
    TestFunction,
    ExternFunction,
    Type,
    Interface,
    Const,
}

/// Canonical metadata for one top-level declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Symbol {
    pub id: SymbolId,
    pub kind: SymbolKind,
    pub package: String,
    pub module: String,
    pub canonical_module: String,
    pub name: String,
    pub span: Span,
    pub public: bool,
}

/// A resolved reference and the declaration containing it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymbolReference {
    pub owner: Span,
    pub span: Span,
    pub target: SymbolId,
}

/// Deterministic index of top-level declarations collected from a `Resolution`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SymbolTable {
    symbols: Vec<Symbol>,
    // Each name lives in its declaration. The index stores only stable IDs.
    by_qualified: BTreeMap<String, Vec<SymbolId>>,
    references: Vec<SymbolReference>,
    pub(crate) default_owners: Vec<Span>,
}

impl SymbolTable {
    pub(crate) fn from_resolution(resolution: &Resolution) -> Self {
        let mut table = Self::default();
        for (module_name, source) in &resolution.modules {
            let package = resolution.package_for_module(module_name).to_string();
            let canonical_module = canonical_module_name(resolution, module_name);
            let mut ids = Vec::new();
            for item in &source.syntax.items {
                let Some((kind, name, public)) = declaration_info(&item.kind) else {
                    continue;
                };
                let id = SymbolId(
                    u32::try_from(table.symbols.len()).expect("symbol count exceeds u32::MAX"),
                );
                ids.push(id);
                table.symbols.push(Symbol {
                    id,
                    kind,
                    package: package.clone(),
                    module: module_name.clone(),
                    canonical_module: canonical_module.clone(),
                    name: name.to_string(),
                    span: item.span,
                    public,
                });
            }
            if !ids.is_empty() {
                // Preserve first declaration wins even on invalid duplicate input.
                ids.sort_unstable_by_key(|id| (&table.symbols[id.0 as usize].name, *id));
                table.by_qualified.insert(module_name.clone(), ids);
            }
        }
        table
    }

    pub fn get(&self, id: SymbolId) -> Option<&Symbol> {
        self.symbols.get(id.0 as usize)
    }

    pub fn lookup(&self, module: &str, name: &str) -> Option<SymbolId> {
        let ids = self.by_qualified.get(module)?;
        let index = ids.partition_point(|id| self.symbols[id.0 as usize].name.as_str() < name);
        let id = *ids.get(index)?;
        (self.symbols[id.0 as usize].name == name).then_some(id)
    }

    /// Resolved uses of top-level declarations. A variant refers to its enum.
    /// Receiver-dependent dispatch is selected later by type checking.
    pub fn references(&self) -> &[SymbolReference] {
        &self.references
    }

    /// Declarations with nonliteral parameter defaults and items into which
    /// such defaults were copied after source reference collection.
    pub fn default_owners(&self) -> &[Span] {
        &self.default_owners
    }

    pub(crate) fn record_use(
        &mut self,
        resolution: &Resolution,
        site: crate::names::UseSite,
        module: &str,
        name: &str,
    ) {
        let target = self.lookup(module, name).or_else(|| {
            let base = name.split_once("::").map_or(name, |(base, _)| base);
            self.lookup(module, base).or_else(|| {
                let (module, name) = resolution.resolve_reexport(module, base)?;
                self.lookup(&module, &name)
            })
        });
        if let Some(id) = target {
            self.references.push(SymbolReference {
                owner: site.owner,
                span: site.span,
                target: id,
            });
        }
    }

    pub fn lookup_symbol(&self, module: &str, name: &str) -> Option<&Symbol> {
        self.lookup(module, name).and_then(|id| self.get(id))
    }

    pub fn symbols(&self) -> &[Symbol] {
        &self.symbols
    }

    pub fn len(&self) -> usize {
        self.symbols.len()
    }

    pub fn is_empty(&self) -> bool {
        self.symbols.is_empty()
    }
}

fn declaration_info(kind: &ItemKind) -> Option<(SymbolKind, &str, bool)> {
    match kind {
        ItemKind::Function { name, .. } if name.starts_with(crate::field_defaults::PREFIX) => None,
        ItemKind::Function {
            public,
            external,
            test,
            name,
            ..
        } => {
            let symbol_kind = if *external {
                SymbolKind::ExternFunction
            } else if *test {
                SymbolKind::TestFunction
            } else {
                SymbolKind::Function
            };
            Some((symbol_kind, name, *public))
        }
        ItemKind::Type { public, name, .. } => Some((SymbolKind::Type, name, *public)),
        ItemKind::Interface { public, name, .. } => Some((SymbolKind::Interface, name, *public)),
        ItemKind::Const { public, name, .. } => Some((SymbolKind::Const, name, *public)),
        ItemKind::Use { .. } | ItemKind::Extension { .. } | ItemKind::InherentExtension { .. } => {
            None
        }
    }
}

fn canonical_module_name(resolution: &Resolution, module: &str) -> String {
    match resolution.module_namespaces.get(module) {
        Some(namespace) => module
            .strip_prefix(namespace)
            .and_then(|rest| rest.strip_prefix("::"))
            .unwrap_or(module)
            .to_string(),
        None => module.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SourceModule;
    use memobits_diagnostics::SourceId;
    use memobits_syntax::parse;
    use std::path::PathBuf;

    #[test]
    fn collects_deterministic_package_aware_symbols() {
        let main_src = "\
pub type Point { x: i32 }
pub interface Show { fn show(borrow self) -> i32; }
pub const LIMIT: i32 = 8;
extern fn host_tick() -> i32;
pub fn helper() -> i32 { 1 }
test fn check_helper() {}
";
        let dep_src = "pub fn helper() -> i32 { 2 }\n";

        let main_parsed = parse(SourceId(0), main_src);
        let dep_parsed = parse(SourceId(1), dep_src);
        assert!(main_parsed.diagnostics.is_empty());
        assert!(dep_parsed.diagnostics.is_empty());

        let mut modules = BTreeMap::new();
        modules.insert(
            "dep::util".to_string(),
            SourceModule {
                qualified_overrides: BTreeMap::new(),
                id: SourceId(1),
                path: PathBuf::from("dep/src/util.mb"),
                text: dep_src.to_string(),
                syntax: dep_parsed.module,
            },
        );
        modules.insert(
            "main".to_string(),
            SourceModule {
                qualified_overrides: BTreeMap::new(),
                id: SourceId(0),
                path: PathBuf::from("src/main.mb"),
                text: main_src.to_string(),
                syntax: main_parsed.module,
            },
        );

        let mut module_packages = BTreeMap::new();
        module_packages.insert("dep::util".to_string(), "dep_pkg".to_string());
        module_packages.insert("main".to_string(), "app".to_string());

        let mut module_namespaces = BTreeMap::new();
        module_namespaces.insert("dep::util".to_string(), "dep".to_string());

        let resolution = Resolution {
            package: "app".to_string(),
            module_packages,
            module_namespaces,
            module_preludes: BTreeMap::new(),
            binary_imports: BTreeMap::new(),
            modules,
            diagnostics: Vec::new(),
            warnings: Vec::new(),
            module_imports: BTreeMap::new(),
            symbols: SymbolTable::default(),
        };

        let table = SymbolTable::from_resolution(&resolution);
        assert_eq!(table.len(), 7);
        for symbol in table.symbols() {
            assert_eq!(table.lookup(&symbol.module, &symbol.name), Some(symbol.id));
        }
        for missing in ["", "Limit", "helper2", "zzzzz"] {
            assert_eq!(table.lookup("main", missing), None);
        }
        let mut duplicate = resolution;
        let items = &mut duplicate.modules.get_mut("main").unwrap().syntax.items;
        items.push(items[0].clone());
        let repeated = SymbolTable::from_resolution(&duplicate);
        assert_eq!(
            repeated.lookup("main", "Point"),
            table.lookup("main", "Point")
        );

        let dep_helper = table.lookup_symbol("dep::util", "helper").unwrap();
        let main_helper = table.lookup_symbol("main", "helper").unwrap();
        assert_ne!(dep_helper.id, main_helper.id);
        assert_eq!(dep_helper.package, "dep_pkg");
        assert_eq!(dep_helper.canonical_module, "util");
        assert_eq!(main_helper.package, "app");
        assert_eq!(main_helper.canonical_module, "main");
        assert!(main_helper.public);

        assert_eq!(
            table.lookup_symbol("main", "Point").unwrap().kind,
            SymbolKind::Type
        );
        assert_eq!(
            table.lookup_symbol("main", "Show").unwrap().kind,
            SymbolKind::Interface
        );
        assert_eq!(
            table.lookup_symbol("main", "LIMIT").unwrap().kind,
            SymbolKind::Const
        );
        let ext = table.lookup_symbol("main", "host_tick").unwrap();
        assert_eq!(ext.kind, SymbolKind::ExternFunction);
        assert!(!ext.public);
        assert_eq!(
            table.lookup_symbol("main", "check_helper").unwrap().kind,
            SymbolKind::TestFunction
        );
    }
}
