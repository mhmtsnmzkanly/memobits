use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_syntax::{
    templates, Block, Expr, ExprKind, InterpolationPart, ItemKind, Module, PatternKind,
    StatementKind, TupleBinding, Type, TypeArgument, TypeDefinition,
};
use std::collections::{BTreeMap, BTreeSet};

/// What kind of definition a qualified reference must name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Requires {
    Any,
    Type,
    /// A single-name type argument: a type, or a `const` used as a length.
    TypeOrConst,
}

/// The containing declaration is explicit because generated syntax (for
/// example a trailing extension target) can reuse another item's span.
#[derive(Clone, Copy, Debug)]
pub(crate) struct UseSite {
    pub owner: Span,
    pub span: Span,
    /// Still check the imported definition, but the bound type parameter
    /// supplies this use in type analysis.
    pub shadowed: bool,
    /// The import or prelude has already been qualified in its package.
    pub expanded: bool,
    /// A cast or tuple defers ordinary name errors to type analysis.
    pub deferred: bool,
}

type Qualified = (String, UseSite, Requires);

/// Check unqualified expression names. Qualified paths are returned to the
/// module loader for visibility checking and dependency discovery.
pub(crate) fn check(
    module: &Module,
    prelude: impl Iterator<Item = (String, String)>,
    package_namespaces: Option<&BTreeSet<String>>,
    allow_self_type: bool,
    alloc_enabled: bool,
    references: &mut Vec<(UseSite, String)>,
    unresolved: &mut Vec<((String, bool), Diagnostic)>,
) -> (Vec<Diagnostic>, Vec<Qualified>) {
    // Namespace rewriting may give a simple package import a parent prefix.
    // It still imports a namespace, not a member. Leave export selection and
    // alias expansion to the module loader.
    let namespace_import = |path: &[String]| {
        path.len() == 1 || package_namespaces.is_some_and(|names| names.contains(&path.join("::")))
    };
    let prelude: BTreeMap<String, String> = prelude.collect();
    let mut imports = prelude.clone();
    let mut globals: BTreeSet<String> = prelude.keys().cloned().collect();
    let mut test_names = BTreeSet::new();
    let mut declared_types = BTreeSet::new();
    for item in &module.items {
        match &item.kind {
            // Test functions are never callable, so they bind no global name.
            ItemKind::Function {
                name, test: true, ..
            } => {
                test_names.insert(name.clone());
            }
            ItemKind::Type { name, .. } | ItemKind::Interface { name, .. } => {
                declared_types.insert(name.clone());
                globals.insert(name.clone());
            }
            ItemKind::Function { name, .. } | ItemKind::Const { name, .. } => {
                globals.insert(name.clone());
            }
            ItemKind::Use { path, alias, .. } => {
                if namespace_import(path) {
                    continue;
                }
                if let Some(name) = alias.as_ref().or(path.last()) {
                    globals.insert(name.clone());
                    imports.insert(name.clone(), path.join("::"));
                }
            }
            ItemKind::Extension { .. } | ItemKind::InherentExtension { .. } => {}
        }
    }
    let mut types: BTreeSet<String> = [
        "i8",
        "i16",
        "i32",
        "i64",
        "u8",
        "u16",
        "u32",
        "u64",
        "f32",
        "f64",
        "bool",
        "String",
        "string",
        "char",
        "EmbeddedBytes",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect();
    if allow_self_type {
        types.insert("Self".to_owned());
    }
    types.extend(prelude.keys().cloned());
    let mut variants = BTreeMap::new();
    let mut aliases = BTreeMap::new();
    for item in &module.items {
        match &item.kind {
            ItemKind::Type {
                name, definition, ..
            } => {
                types.insert(name.clone());
                if let TypeDefinition::Alias(target) = definition {
                    aliases.insert(name.clone(), target);
                    collect_anonymous_enum_variants(target, &mut variants);
                }
                if let TypeDefinition::Enum(v) = definition {
                    variants.insert(
                        name.clone(),
                        v.iter().map(|v| v.name.clone()).collect::<BTreeSet<_>>(),
                    );
                }
            }
            ItemKind::Interface { name, .. } => {
                types.insert(name.clone());
            }
            // Imported annotation targets are verified after graph loading.
            ItemKind::Use { path, alias, .. } => {
                if namespace_import(path) {
                    continue;
                }
                if let Some(n) = alias.as_ref().or(path.last()) {
                    types.insert(n.clone());
                }
            }
            _ => {}
        }
    }
    for item in &module.items {
        if let ItemKind::Type { definition, .. } = &item.kind {
            match definition {
                TypeDefinition::Struct(fields) => {
                    for field in fields {
                        collect_anonymous_enum_variants(&field.ty, &mut variants);
                    }
                }
                TypeDefinition::Enum(enum_variants) => {
                    for variant in enum_variants {
                        for payload in &variant.payload {
                            collect_anonymous_enum_variants(payload, &mut variants);
                        }
                    }
                }
                TypeDefinition::Alias(_) | TypeDefinition::Bodyless => {}
            }
        }
    }
    let alloc_module_imported = module.items.iter().any(|item| {
        matches!(&item.kind, ItemKind::Use { path, .. } if path.as_slice() == [templates::ALLOC_MODULE])
    });
    let Some(first) = module.items.first() else {
        return (Vec::new(), Vec::new());
    };
    let mut checker = Checker {
        owner: first.span,
        references,
        unresolved,
        alloc_enabled,
        alloc_module_imported,
        types,
        declared_types,
        imports,
        local_globals: globals.clone(),
        variants,
        aliases,
        generic_types: Vec::new(),
        const_parameters: Vec::new(),
        scopes: vec![globals],
        variant_scopes: Vec::new(),
        diagnostics: vec![],
        qualified: vec![],
        local_consts: module
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Const { name, .. } => Some(name.clone()),
                _ => None,
            })
            .collect(),
        test_names,
        associated: module
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                ItemKind::Function { name, .. } | ItemKind::Const { name, .. }
                    if name.contains("::") =>
                {
                    Some(name.clone())
                }
                _ => None,
            })
            .collect(),
    };
    for item in &module.items {
        checker.owner = item.span;
        // A const initializer is checked for unknown and qualified names here;
        // its evaluation happens in the const pass after module loading.
        if let ItemKind::Const { value, .. } = &item.kind {
            checker.variant_scopes.push(BTreeSet::new());
            checker.expr(value);
            checker.variant_scopes.pop();
        }
        if let ItemKind::Function {
            generic_parameters,
            bounds,
            parameters,
            body,
            default_result,
            result,
            ..
        } = &item.kind
        {
            checker.variant_scopes.push(BTreeSet::new());
            checker.generic_types.push(
                generic_parameters
                    .iter()
                    .filter(|parameter| {
                        matches!(parameter.kind, memobits_syntax::GenericParameterKind::Type)
                    })
                    .map(|parameter| parameter.name.clone())
                    .collect(),
            );
            checker
                .const_parameters
                .push(const_names(generic_parameters));
            for bound in bounds {
                checker.ty(&bound.interface);
            }
            if let Some(ty) = result {
                checker.ty(ty);
            }
            checker.scopes.push(BTreeSet::new());
            for parameter in parameters {
                checker.ty(&parameter.ty);
                if let Some(default) = &parameter.default {
                    checker.expr(default);
                }
                if !checker
                    .scopes
                    .last_mut()
                    .unwrap()
                    .insert(parameter.name.clone())
                {
                    checker.error(
                        2,
                        parameter.span,
                        format!("duplicate parameter '{}'", parameter.name),
                    );
                }
            }
            if let Some(default) = default_result {
                checker.expr(default);
            }
            checker.block(body);
            checker.scopes.pop();
            checker.variant_scopes.pop();
            checker.generic_types.pop();
            checker.const_parameters.pop();
        }
    }
    for item in &module.items {
        checker.owner = item.span;
        if let ItemKind::Type {
            definition,
            base,
            generic_parameters,
            bounds,
            ..
        } = &item.kind
        {
            checker.generic_types.push(
                generic_parameters
                    .iter()
                    .filter(|parameter| {
                        matches!(parameter.kind, memobits_syntax::GenericParameterKind::Type)
                    })
                    .map(|parameter| parameter.name.clone())
                    .collect(),
            );
            checker
                .const_parameters
                .push(const_names(generic_parameters));
            for bound in bounds {
                checker.ty(&bound.interface);
            }
            if let Some(base) = base {
                checker.ty(base);
            }
            match definition {
                TypeDefinition::Alias(ty) => checker.ty(ty),
                TypeDefinition::Bodyless => {}
                TypeDefinition::Struct(fields) => {
                    let mut names = BTreeSet::new();
                    for field in fields {
                        if !names.insert(&field.name) {
                            checker.error(
                                5,
                                field.span,
                                format!("duplicate field '{}'", field.name),
                            );
                        }
                        checker.ty(&field.ty);
                    }
                }
                TypeDefinition::Enum(variants) => {
                    let mut names = BTreeSet::new();
                    for variant in variants {
                        if !names.insert(&variant.name) {
                            checker.error(
                                6,
                                variant.span,
                                format!("duplicate variant '{}'", variant.name),
                            );
                        }
                        for ty in &variant.payload {
                            checker.ty(ty);
                        }
                    }
                }
            }
            checker.generic_types.pop();
            checker.const_parameters.pop();
        }
    }
    for item in &module.items {
        checker.owner = item.span;
        let method_owner = match &item.kind {
            ItemKind::Interface { .. } => "interface",
            ItemKind::Extension { .. } | ItemKind::InherentExtension { .. } => "extension",
            _ => continue,
        };
        if let ItemKind::Interface {
            associated_types,
            generic_parameters,
            ..
        } = &item.kind
        {
            checker.generic_types.push(
                associated_types
                    .iter()
                    .cloned()
                    .chain(generic_parameters.iter().map(|p| p.name.clone()))
                    .collect(),
            );
        }
        if let ItemKind::InherentExtension {
            generic_parameters, ..
        } = &item.kind
        {
            checker.generic_types.push(
                generic_parameters
                    .iter()
                    .filter(|parameter| {
                        matches!(parameter.kind, memobits_syntax::GenericParameterKind::Type)
                    })
                    .map(|parameter| parameter.name.clone())
                    .collect(),
            );
            checker
                .const_parameters
                .push(const_names(generic_parameters));
        }
        let (target, interface, methods) = match &item.kind {
            ItemKind::Interface { methods, .. } => (None, None, methods.as_slice()),
            ItemKind::Extension {
                target,
                interface,
                methods,
                ..
            } => (Some(target), Some(interface), methods.as_slice()),
            ItemKind::InherentExtension {
                target, methods, ..
            } => (Some(target), None, methods.as_slice()),
            _ => continue,
        };
        if let Some(target) = target {
            checker.variant_scopes.push(BTreeSet::new());
            checker.ty(target);
        } else {
            checker.variant_scopes.push(BTreeSet::new());
        }
        if let Some(interface) = interface {
            checker.ty(interface);
        }
        if let ItemKind::Extension {
            associated_types, ..
        } = &item.kind
        {
            for ty in associated_types
                .iter()
                .filter_map(|binding| binding.ty.as_ref())
            {
                checker.binding_references(ty);
            }
        }
        let mut names = BTreeSet::new();
        for method in methods {
            if target.is_some() {
                checker.owner = method.span;
            }
            if !names.insert(&method.name) {
                checker.error(
                    5,
                    method.span,
                    format!("duplicate {method_owner} method '{}'", method.name),
                );
            }
            checker.variant_scopes.push(BTreeSet::new());
            // The method's own type and const parameters.
            checker.generic_types.push(
                method
                    .generic_parameters
                    .iter()
                    .filter(|parameter| {
                        matches!(parameter.kind, memobits_syntax::GenericParameterKind::Type)
                    })
                    .map(|parameter| parameter.name.clone())
                    .collect(),
            );
            checker
                .const_parameters
                .push(const_names(&method.generic_parameters));
            for bound in &method.bounds {
                checker.ty(&bound.interface);
            }
            checker.scopes.push(BTreeSet::from(["self".to_owned()]));
            for parameter in &method.parameters {
                checker.ty(&parameter.ty);
                if !checker
                    .scopes
                    .last_mut()
                    .unwrap()
                    .insert(parameter.name.clone())
                {
                    checker.error(
                        2,
                        parameter.span,
                        format!("duplicate parameter '{}'", parameter.name),
                    );
                }
            }
            if let Some(result) = &method.result {
                if !method.constant || result.path != ["Self"] {
                    checker.ty(result);
                }
            }
            if let Some(default) = &method.default_result {
                checker.expr(default);
            }
            if let Some(body) = &method.body {
                checker.block(body);
            }
            checker.scopes.pop();
            checker.generic_types.pop();
            checker.const_parameters.pop();
            checker.variant_scopes.pop();
        }
        checker.variant_scopes.pop();
        if matches!(&item.kind, ItemKind::Interface { .. }) {
            checker.generic_types.pop();
        }
        if matches!(&item.kind, ItemKind::InherentExtension { .. }) {
            checker.generic_types.pop();
            checker.const_parameters.pop();
        }
    }
    (checker.diagnostics, checker.qualified)
}

fn collect_anonymous_enum_variants(ty: &Type, variants: &mut BTreeMap<String, BTreeSet<String>>) {
    if ty.path.first().is_some_and(|head| head == "\0enum") {
        let key = format!("\0anonymous-enum:{}:{}", ty.span.source.0, ty.span.start);
        variants.insert(key, ty.path.iter().skip(1).cloned().collect());
    }
    for argument in &ty.arguments {
        match argument {
            TypeArgument::Type(ty) | TypeArgument::Reference { referent: ty, .. } => {
                collect_anonymous_enum_variants(ty, variants);
            }
            TypeArgument::TupleField { ty, .. } => {
                collect_anonymous_enum_variants(ty, variants);
            }
            TypeArgument::Integer(_) | TypeArgument::Const(_) => {}
        }
    }
}

struct Checker<'a> {
    owner: Span,
    /// Uses that do not need a separate module visibility check.
    references: &'a mut Vec<(UseSite, String)>,
    unresolved: &'a mut Vec<((String, bool), Diagnostic)>,
    /// Whether `host allocator` enables compiler-known Box types.
    alloc_enabled: bool,
    /// The module contains `use alloc;`, which permits `alloc::Box<T>`.
    alloc_module_imported: bool,
    types: BTreeSet<String>,
    declared_types: BTreeSet<String>,
    imports: BTreeMap<String, String>,
    local_globals: BTreeSet<String>,
    variants: BTreeMap<String, BTreeSet<String>>,
    /// Local `type Name = path;` aliases, followed when a variant path starts
    /// with an alias name.
    aliases: BTreeMap<String, &'a Type>,
    generic_types: Vec<BTreeSet<String>>,
    /// Const generic parameters in scope; they may appear as nominal type
    /// arguments (`Tag<N>`) and resolve to values during specialization.
    const_parameters: Vec<BTreeSet<String>>,
    scopes: Vec<BTreeSet<String>>,
    variant_scopes: Vec<BTreeSet<String>>,
    diagnostics: Vec<Diagnostic>,
    qualified: Vec<Qualified>,
    /// Names of the module's own `const` items.
    local_consts: BTreeSet<String>,
    /// Names of the module's `test fn` items, for a better unknown-name hint.
    test_names: BTreeSet<String>,
    /// `Type::name` of the module's associated functions.
    associated: BTreeSet<String>,
}
fn const_names(parameters: &[memobits_syntax::GenericParameter]) -> BTreeSet<String> {
    parameters
        .iter()
        .filter(|parameter| {
            matches!(
                parameter.kind,
                memobits_syntax::GenericParameterKind::Const(_)
            )
        })
        .map(|parameter| parameter.name.clone())
        .collect()
}
impl Checker<'_> {
    fn site(&self, span: Span) -> UseSite {
        UseSite {
            owner: self.owner,
            span,
            shadowed: false,
            expanded: false,
            deferred: false,
        }
    }

    fn imported_type_site(&self, ty: &Type) -> UseSite {
        UseSite {
            expanded: true,
            shadowed: self.type_parameter(&ty.path[0]),
            ..self.site(ty.span)
        }
    }

    fn type_parameter(&self, name: &str) -> bool {
        self.generic_types.iter().any(|scope| scope.contains(name))
    }

    /// Associated type bindings are checked by analysis. Record their names
    /// without extra diagnostics. Implicit Core types still need their source.
    fn binding_references(&mut self, ty: &Type) {
        if let [name] = ty.path.as_slice() {
            if let Some(path) = self
                .imports
                .get(name)
                .filter(|path| memobits_core::library::split(path).is_some())
            {
                self.qualified
                    .push((path.clone(), self.imported_type_site(ty), Requires::Type));
            } else if self.declared_types.contains(name) || self.imports.contains_key(name) {
                self.references.push((self.site(ty.span), name.clone()));
            }
        } else if ty.path.len() > 1 {
            self.references
                .push((self.site(ty.span), ty.path.join("::")));
        }
        for arg in &ty.arguments {
            match arg {
                TypeArgument::Type(inner)
                | TypeArgument::Reference {
                    referent: inner, ..
                } => self.binding_references(inner),
                TypeArgument::TupleField { ty, .. } => self.binding_references(ty),
                TypeArgument::Integer(_) | TypeArgument::Const(_) => {}
            }
        }
    }

    fn is_const_parameter(&self, ty: &Type) -> bool {
        ty.path.len() == 1
            && ty.arguments.is_empty()
            && self
                .const_parameters
                .iter()
                .any(|names| names.contains(&ty.path[0]))
    }
    /// A lone name used as a type argument may be a module `const` (an array
    /// length or const argument): a local one needs no further check here;
    /// an imported one is verified by the loader as a type or a const, and
    /// the const pass substitutes it.
    fn const_argument(&mut self, ty: &Type) -> bool {
        if ty.path.len() != 1 || !ty.arguments.is_empty() {
            return false;
        }
        let name = &ty.path[0];
        if self.local_consts.contains(name) {
            return true;
        }
        if let Some(path) = self.imports.get(name).cloned() {
            self.qualified
                .push((path, self.imported_type_site(ty), Requires::TypeOrConst));
            return true;
        }
        false
    }
    fn ty(&mut self, ty: &Type) {
        for argument in &ty.arguments {
            match argument {
                TypeArgument::Type(ty) if self.is_const_parameter(ty) => {}
                TypeArgument::Type(ty) if self.const_argument(ty) => {}
                TypeArgument::Type(ty) | TypeArgument::Reference { referent: ty, .. } => {
                    self.ty(ty)
                }
                TypeArgument::TupleField { ty, .. } => self.ty(ty),
                TypeArgument::Integer(_) => {}
                TypeArgument::Const(_) => {}
            }
        }
        if ty.path.is_empty() {
            self.error(3, ty.span, "type path cannot be empty".into());
            return;
        }
        if ty.path.first().is_some_and(|part| part == "\0enum") {
            if let Some(scope) = self.variant_scopes.last_mut() {
                scope.extend(ty.path.iter().skip(1).cloned());
            }
            return;
        }
        if let Some(help) = alloc_integer_collection_help(ty) {
            let mut diagnostic = Diagnostic::new(
                DiagnosticCode::new(Category::Module, 6).unwrap(),
                Severity::Error,
                format!("definition '{}' does not exist", ty.path.join("::")),
            );
            diagnostic.span = Some(ty.span);
            diagnostic.help = Some(help.to_owned());
            self.diagnostics.push(diagnostic);
            return;
        }
        if matches!(ty.path.as_slice(), [kind] if matches!(kind.as_str(), "Range" | "RangeInclusive") && !self.types.contains(kind))
        {
            return;
        }
        // Bare `Box<T>` is a Core type unless a local or imported nominal Box
        // shadows it. The qualified `alloc::Box<T>` spelling remains a legacy
        // import path below.
        if ty.path.as_slice() == ["Box"] && !ty.arguments.is_empty() && !self.types.contains("Box")
        {
            return;
        }
        if ty.path.as_slice() == ["\0tuple"]
            || ty.path.as_slice() == ["\0record"]
            || ty.path.first().is_some_and(|part| part == "\0fn")
            || ty.path.as_slice() == ["\0unit"]
        {
            return;
        }
        if let Some(template) = templates::lookup_type(ty) {
            let alloc_type = match template.id {
                templates::TemplateId::Box => Some("Box"),
                _ => None,
            };
            if let Some(type_name) =
                alloc_type.filter(|name| !self.alloc_type_is_imported(ty, name))
            {
                let note = format!("add `use alloc::{type_name};` to use {type_name}");
                let mut d = Diagnostic::new(
                    DiagnosticCode::new(Category::Name, 3).unwrap(),
                    Severity::Error,
                    format!("unknown type '{type_name}'"),
                );
                d.span = Some(ty.span);
                self.diagnostics.push(d.with_label(ty.span, note));
            }
            return;
        }
        if ty.path.len() == 1
            && !self.type_parameter(&ty.path[0])
            && self.declared_types.contains(&ty.path[0])
        {
            self.references
                .push((self.site(ty.span), ty.path[0].clone()));
        }
        if ty.path.len() > 1 {
            if self.type_parameter(&ty.path[0]) {
                // Projection validity is resolved by type analysis against the
                // selected generic evidence. Deeper paths continue as explicit
                // `Interface::Name` pairs after the first projection.
                if ty.path.len() > 3 && (ty.path.len() < 5 || ty.path.len().is_multiple_of(2)) {
                    self.error(
                        8,
                        ty.span,
                        format!("nested associated type projection '{}' must continue with explicit `Interface::Name` pairs", ty.path.join("::")),
                    );
                }
                return;
            }
            self.qualified
                .push((ty.path.join("::"), self.site(ty.span), Requires::Type));
        } else if let Some(path) = self.imports.get(&ty.path[0]) {
            self.qualified
                .push((path.clone(), self.imported_type_site(ty), Requires::Type));
        } else if !self.types.contains(&ty.path[0])
            // A misplaced `Self` is already reported as SE002 at this span.
            && ty.path[0] != "Self"
            && !templates::is_removed_spelling(&ty.path[0])
            && !self.type_parameter(&ty.path[0])
        {
            let box_note = ty.path[0] == "Box" && !ty.arguments.is_empty();
            self.error(3, ty.span, format!("unknown type '{}'", ty.path[0]));
            if box_note {
                let note = if self.alloc_enabled {
                    "declare a nominal `Box` type or use the Core `Box<T>` spelling with a matching built-in constructor".to_owned()
                } else {
                    "declare a nominal `Box` type or use the Core `Box<T>` spelling; heap exhaustion is possible in fixed memory".to_owned()
                };
                if let Some(last) = self.diagnostics.pop() {
                    self.diagnostics.push(last.with_label(ty.span, note));
                }
            }
        }
    }
    /// A path of two or more segments: a local enum variant (possibly through
    /// local aliases) is checked here, anything else goes to the module loader.
    fn qualified_path(&mut self, path: &[String], span: Span) {
        if crate::consts::is_numeric_constant(path) {
            return;
        }
        if self.aliases.contains_key(&path[0]) || self.variants.contains_key(&path[0]) {
            self.references.push((self.site(span), path[0].clone()));
        }
        let mut head = vec![path[0].clone()];
        let mut seen = BTreeSet::new();
        while head.len() == 1 && seen.insert(head[0].clone()) {
            match self.aliases.get(&head[0]) {
                Some(target) => {
                    if templates::lookup_type(target)
                        .is_some_and(|template| template.id == templates::TemplateId::List)
                    {
                        self.error(4, span, format!("unknown variant '{}'", path.join("::")));
                        return;
                    }
                    if target.path.first().is_some_and(|part| part == "\0enum") {
                        let valid = path.len() == 2
                            && target
                                .path
                                .iter()
                                .skip(1)
                                .any(|variant| variant == &path[1]);
                        if !valid {
                            self.error(4, span, format!("unknown variant '{}'", path.join("::")));
                        }
                        return;
                    }
                    head = target.path.clone();
                }
                None => break,
            }
        }
        let mut full = head;
        full.extend(path[1..].iter().cloned());
        if full.len() >= 3 && self.type_parameter(&full[0]) {
            return;
        }
        if full.len() >= 2 {
            let name = super::expand_member(&full.join("::"), "", Some(&self.imports));
            if self.associated.contains(&name) {
                self.references.push((self.site(span), name));
                return;
            }
        }
        if templates::is_list_with_capacity_path(&full)
            && !self.variants.contains_key(&full[0])
            && !self.aliases.contains_key(&full[0])
            && (!self.local_globals.contains(&full[0])
                || self
                    .imports
                    .get(&full[0])
                    .is_some_and(|path| path == "alloc::List"))
        {
            return;
        }
        if full.len() == 2
            && !self.imports.contains_key(&full[0])
            && memobits_syntax::BUILTIN_ASSOCIATED_FUNCTIONS
                .iter()
                .any(|(ty, name)| *ty == full[0] && *name == full[1])
        {
            return;
        }
        if let [head, _] = full.as_slice() {
            if !self.imports.contains_key(head)
                && templates::lookup(std::slice::from_ref(head))
                    .is_some_and(|template| !template.variants.is_empty())
            {
                // Local aliases expanded to a built-in template have no module to load.
                return;
            }
        }
        if full.len() == 2 && self.variants.contains_key(&full[0]) {
            if !self.variants[&full[0]].contains(&full[1]) {
                self.error(4, span, format!("unknown variant '{}'", path.join("::")));
            }
        } else {
            let mut site = self.site(span);
            let expanded = if let Some(import) = self.imports.get(&full[0]) {
                site.expanded = true;
                format!("{}::{}", import, full[1..].join("::"))
            } else {
                full.join("::")
            };
            self.qualified.push((expanded, site, Requires::Any));
        }
    }
    /// `Box<T>` is Core; the legacy `alloc::Box<T>` path remains supported.
    fn alloc_type_is_imported(&self, ty: &Type, type_name: &str) -> bool {
        match ty.path.as_slice() {
            [name] => self
                .imports
                .get(name)
                .is_some_and(|path| path == &format!("alloc::{type_name}")),
            // `Box<T>` is spelled `alloc::Box<T>` after its import was seen.
            _ => {
                self.alloc_module_imported
                    || (type_name == "Box"
                        && self
                            .imports
                            .get("Box")
                            .is_some_and(|path| path == "alloc::Box"))
            }
        }
    }
    fn error(&mut self, number: u16, span: Span, message: String) {
        self.diagnostics
            .push(Self::name_error(number, span, message));
    }
    fn name_error(number: u16, span: Span, message: String) -> Diagnostic {
        let mut d = Diagnostic::new(
            DiagnosticCode::new(Category::Name, number).unwrap(),
            Severity::Error,
            message,
        );
        d.span = Some(span);
        d
    }
    fn block(&mut self, block: &Block) {
        self.scopes.push(BTreeSet::new());
        self.variant_scopes.push(BTreeSet::new());
        for statement in &block.statements {
            match &statement.kind {
                StatementKind::Binding {
                    name,
                    value,
                    annotation,
                    ..
                } => {
                    if let Some(ty) = annotation {
                        self.ty(ty);
                    }
                    self.expr(value);
                    // Shadowing starts after the initializer is evaluated.
                    self.scopes.last_mut().unwrap().insert(name.clone());
                }
                StatementKind::Destructure {
                    path,
                    fields,
                    value,
                    ..
                } => {
                    self.ty(&Type {
                        span: statement.span,
                        path: path.clone(),
                        arguments: Vec::new(),
                    });
                    self.expr(value);
                    for field in fields {
                        self.scopes
                            .last_mut()
                            .unwrap()
                            .insert(field.binding.clone());
                    }
                }
                StatementKind::TupleDestructure {
                    elements, value, ..
                } => {
                    self.expr(value);
                    for element in elements {
                        self.bind_tuple_pattern_name(element);
                    }
                }
                StatementKind::Assign { target, value, .. } => {
                    self.expr(target);
                    self.expr(value);
                }
                StatementKind::Expression(e) => self.expr(e),
                StatementKind::Return(Some(e)) => self.expr(e),
                StatementKind::MultipleAssign(b) | StatementKind::Loop(b) => self.block(b),
                StatementKind::LoopIf { condition, body } => {
                    self.expr(condition);
                    self.block(body);
                }
                StatementKind::ForEach {
                    binding,
                    index,
                    items,
                    step,
                    body,
                    ..
                } => {
                    self.expr(items);
                    if let Some(step) = step {
                        self.expr(step);
                    }
                    self.scopes.push(BTreeSet::from([binding.clone()]));
                    if let Some((name, _)) = index {
                        self.scopes.last_mut().unwrap().insert(name.clone());
                    }
                    self.block(body);
                    self.scopes.pop();
                }
                StatementKind::RangeLoop {
                    binding,
                    start,
                    end,
                    step,
                    body,
                    ..
                } => {
                    self.expr(start);
                    self.expr(end);
                    if let Some(step) = step {
                        self.expr(step);
                    }
                    self.scopes.push(BTreeSet::from([binding.clone()]));
                    self.block(body);
                    self.scopes.pop();
                }
                StatementKind::Return(None)
                | StatementKind::Break(_)
                | StatementKind::Continue(_) => {}
            }
        }
        if let Some(tail) = &block.tail {
            self.expr(tail);
        }
        self.scopes.pop();
        self.variant_scopes.pop();
    }
    fn bind_tuple_pattern_name(&mut self, element: &TupleBinding) {
        if let Some(nested) = &element.nested {
            for element in nested {
                self.bind_tuple_pattern_name(element);
            }
        } else if element.binding != "_" {
            self.scopes
                .last_mut()
                .unwrap()
                .insert(element.binding.clone());
        }
    }
    /// Names every binding of a match pattern in the current arm scope and
    /// checks qualified variant paths at any depth.
    fn pattern(&mut self, pattern: &memobits_syntax::Pattern) {
        match &pattern.kind {
            PatternKind::Wildcard => {}
            PatternKind::Binding(name) => {
                self.scopes.last_mut().unwrap().insert(name.clone());
            }
            PatternKind::At { binding, pattern } => {
                self.scopes.last_mut().unwrap().insert(binding.clone());
                self.pattern(pattern);
            }
            PatternKind::Range { start, end, .. } => {
                self.expr(start);
                self.expr(end);
            }
            PatternKind::Variant { path, slots } => {
                if path.len() > 1 {
                    self.qualified_path(path, pattern.span);
                }
                for slot in slots {
                    self.pattern(slot);
                }
            }
            PatternKind::Struct { ty, fields, .. } => {
                self.ty(ty);
                for field in fields {
                    self.pattern(&field.pattern);
                }
            }
            PatternKind::Tuple(elements) | PatternKind::Or(elements) => {
                for element in elements {
                    self.pattern(element);
                }
            }
            PatternKind::Literal(_) | PatternKind::Constant { .. } => {}
        }
    }
    fn expr(&mut self, expr: &Expr) {
        self.expr_in_context(expr, false);
    }

    /// Type analysis owns diagnostics for cast operands and tuple elements.
    /// Keep qualified requests until the loader distinguishes package
    /// exports from ordinary dependency references, even in unreachable code.
    fn expression_references(&mut self, visit: impl FnOnce(&mut Self)) {
        let diagnostics = self.diagnostics.len();
        let unresolved = self.unresolved.len();
        let qualified = self.qualified.len();
        self.variant_scopes.push(BTreeSet::new());
        visit(self);
        self.variant_scopes.pop();
        self.diagnostics.truncate(diagnostics);
        self.unresolved.truncate(unresolved);
        for (_, site, _) in &mut self.qualified[qualified..] {
            site.deferred = true;
        }
    }

    fn expr_in_context(&mut self, expr: &Expr, callee_position: bool) {
        match &expr.kind {
            // The enclosing extension already resolves the target type.
            ExprKind::Path(path)
                if path
                    .first()
                    .is_some_and(|part| part == memobits_syntax::SELF_CONSTRUCTOR) => {}
            ExprKind::Path(path) if path.len() == 1 => {
                if self.local_globals.contains(&path[0])
                    && !self.declared_types.contains(&path[0])
                    && !self.scopes[1..]
                        .iter()
                        .any(|scope| scope.contains(&path[0]))
                    && !self
                        .const_parameters
                        .iter()
                        .any(|scope| scope.contains(&path[0]))
                {
                    self.references
                        .push((self.site(expr.span), path[0].clone()));
                }
                if !self.scopes.iter().rev().any(|s| s.contains(&path[0]))
                    && !self
                        .const_parameters
                        .iter()
                        .any(|names| names.contains(&path[0]))
                    && templates::variant(&path[0]).is_none()
                    && !self
                        .variants
                        .values()
                        .any(|variants| variants.contains(&path[0]))
                    && !self
                        .variant_scopes
                        .iter()
                        .rev()
                        .any(|variants| variants.contains(&path[0]))
                    && !(callee_position
                        && self
                            .generic_types
                            .iter()
                            .any(|scope| scope.contains(&path[0])))
                    && !(path[0] == "Box" && !self.types.contains("Box"))
                {
                    let hint = if self.test_names.contains(&path[0]) {
                        " (test functions cannot be called or used as values)"
                    } else if path[0] == "Box" {
                        " (construct a heap box with `Box(value)`)"
                    } else {
                        ""
                    };
                    let message = format!("unknown name '{}'{hint}", path[0]);
                    if !self.imports.is_empty() {
                        // Other modules may still be pending. Defer only
                        // unknown bare names until their enums are available.
                        self.unresolved.push((
                            (path[0].clone(), callee_position),
                            Self::name_error(1, expr.span, message),
                        ));
                    } else {
                        self.error(1, expr.span, message);
                    }
                }
            }
            ExprKind::Path(path) => self.qualified_path(path, expr.span),
            ExprKind::Interpolation(parts) => {
                for part in parts {
                    if let InterpolationPart::Value(value)
                    | InterpolationPart::FormattedValue(value, _) = part
                    {
                        self.expr(value);
                    }
                }
            }
            ExprKind::Array(elements) => {
                for element in elements {
                    self.expr(element);
                }
            }
            ExprKind::Tuple(elements) => self.expression_references(|checker| {
                for element in elements {
                    checker.expr(&element.value);
                }
            }),
            ExprKind::Cast { value, target } => self.expression_references(|checker| {
                checker.expr(value);
                checker.ty(target);
            }),
            ExprKind::RepeatArray { value, .. } | ExprKind::ConstArray(value) => self.expr(value),
            ExprKind::Index { base, index } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::Unary { operand, .. } | ExprKind::Propagate(operand) => self.expr(operand),
            ExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Call {
                callee,
                type_arguments,
                arguments,
                interface,
                ..
            } => {
                // An unbound `drop` or `assert` is a built-in only in call position.
                if !matches!(&callee.kind, ExprKind::Path(path)
                    if (path.as_slice() == ["drop"]
                        || path.as_slice() == ["assert"]
                        || path.as_slice() == ["replace"]
                        || path.as_slice() == [memobits_syntax::TASK_REPLACE]
                        || path.as_slice() == ["swap"]
                        || path.as_slice() == ["unbox"])
                    && !self.scopes.iter().rev().any(|scope| scope.contains(&path[0])))
                {
                    self.expr_in_context(callee, true);
                }
                for arg in arguments {
                    self.expr(arg);
                }
                for argument in type_arguments {
                    match argument {
                        TypeArgument::Type(ty) => self.ty(ty),
                        TypeArgument::TupleField { ty, .. } => self.ty(ty),
                        TypeArgument::Reference { referent, .. } => self.ty(referent),
                        TypeArgument::Const(_) | TypeArgument::Integer(_) => {}
                    }
                }
                if let Some(interface) = interface {
                    self.ty(interface);
                }
            }
            ExprKind::Field { base, .. } | ExprKind::OptionalField { base, .. } => self.expr(base),
            ExprKind::Struct {
                path,
                type_arguments,
                fields,
            } => {
                // The literal names a type: resolve it like a type annotation.
                if !path.is_empty() {
                    self.ty(&Type {
                        span: expr.span,
                        path: path.clone(),
                        arguments: type_arguments.clone(),
                    });
                }
                for field in fields {
                    self.expr(&field.value);
                }
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::Function(function) => {
                for parameter in &function.parameters {
                    if let Some(ty) = &parameter.ty {
                        self.ty(ty);
                    }
                }
                if let Some(result) = &function.result {
                    self.ty(result);
                }
                self.scopes.push(
                    function
                        .parameters
                        .iter()
                        .map(|parameter| parameter.name.clone())
                        .collect(),
                );
                if let Some(default) = &function.default_result {
                    self.expr(default);
                }
                self.block(&function.body);
                self.scopes.pop();
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.expr(condition);
                self.block(then_branch);
                if let Some(e) = else_branch {
                    self.expr(e);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    self.scopes.push(BTreeSet::new());
                    self.pattern(&arm.pattern);
                    if let Some(guard) = &arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&arm.body);
                    self.scopes.pop();
                }
            }
            ExprKind::Number(_)
            | ExprKind::TypedNumber { .. }
            | ExprKind::StringLiteral(_)
            | ExprKind::EmbeddedBytes(_)
            | ExprKind::CharLiteral(_)
            | ExprKind::Bool(_) => {}
        }
    }
}

fn alloc_integer_collection_help(ty: &Type) -> Option<&'static str> {
    let is_u32 = |argument: &TypeArgument| matches!(argument, TypeArgument::Type(key) if key.path.as_slice() == ["u32"] && key.arguments.is_empty());
    match ty.path.as_slice() {
        [module, name] if module == "alloc" && name == "Set" => (ty.arguments.len() == 1
            && is_u32(&ty.arguments[0]))
        .then_some("use `IntSet` for `u32` keys; no import is needed"),
        [module, name] if module == "alloc" && name == "Map" => (ty.arguments.len() == 2
            && is_u32(&ty.arguments[0]))
        .then_some("use `IntMap<V>` for `u32` keys; no import is needed"),
        _ => None,
    }
}

#[cfg(test)]
fn check_module(module: &Module) -> (Vec<Diagnostic>, Vec<Qualified>) {
    let mut unresolved = Vec::new();
    let (mut diagnostics, paths) = check(
        module,
        std::iter::empty(),
        None,
        false,
        true,
        &mut Vec::new(),
        &mut unresolved,
    );
    diagnostics.extend(unresolved.into_iter().map(|(_, diagnostic)| diagnostic));
    (diagnostics, paths)
}

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_diagnostics::SourceId;

    #[test]
    fn duplicate_members_report_the_second_member() {
        for (source, code, member) in [
            ("type Point { x: i32, x: i32 }", "NE005", "x: i32"),
            ("type State [ Idle, Idle ]", "NE006", "Idle"),
        ] {
            let parsed = memobits_syntax::parse(SourceId(0), source);
            assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
            let (errors, _) = check_module(&parsed.module);
            assert_eq!(errors.len(), 1);
            assert_eq!(errors[0].code.to_string(), code);
            assert_eq!(errors[0].span.unwrap().start, source.rfind(member).unwrap());
        }
    }

    #[test]
    fn local_inline_enum_annotation_registers_variants_for_its_initializer() {
        let source = "fn main() { let phase: enum [Ready, Waiting] = Ready; }";
        let parsed = memobits_syntax::parse(SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);

        let (errors, qualified) = check_module(&parsed.module);
        assert!(errors.is_empty(), "{errors:?}");
        assert!(qualified.is_empty(), "{qualified:?}");
    }

    #[test]
    fn local_inline_enum_variant_names_do_not_escape_their_block() {
        let source =
            "fn main() { { let phase: enum [Ready, Waiting] = Ready; } let other := Ready; }";
        let parsed = memobits_syntax::parse(SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);

        let (errors, _) = check_module(&parsed.module);
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0].code.to_string(), "NE001");
        assert!(errors[0].message.contains("unknown name 'Ready'"));
        assert_eq!(
            errors[0].span.unwrap().start,
            source.rfind("Ready").unwrap()
        );
    }
}

#[cfg(test)]
mod alias_variant_tests {
    use super::*;
    use memobits_diagnostics::SourceId;

    fn run(source: &str) -> (Vec<Diagnostic>, Vec<Qualified>) {
        let parsed = memobits_syntax::parse(SourceId(0), source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        check_module(&parsed.module)
    }

    #[test]
    fn aliases_of_local_enums_resolve_variant_paths_in_expressions_and_patterns() {
        let (diagnostics, qualified) = run(
            "type Shape [ Empty, Circle(f64) ] type S = Shape; type T = S; \
             fn f(s: S) -> f64 { let a := T::Circle(1.0); let b := S::Empty; \
             match s { S::Empty => 0.0, T::Circle(r) => r } }",
        );
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(qualified.is_empty(), "{qualified:?}");

        let (diagnostics, _) =
            run("fn f() -> i32 { let pair := (1, 2); let (_, value) := pair; _ }");
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code.to_string(), "NE001");
        assert!(diagnostics[0].message.contains("unknown name '_'"));
    }

    #[test]
    fn alias_of_inline_payload_enum_resolves_qualified_constructors_and_patterns() {
        let (diagnostics, qualified) = run("type Choice = enum [Number(i32), Empty]; \
             fn make() -> Choice { Choice::Number(42) } \
             fn read(value: Choice) -> i32 { match value { \
                 Choice::Number(number) => number, Choice::Empty => 0 } }");
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(qualified.is_empty(), "{qualified:?}");
    }

    #[test]
    fn an_unknown_variant_through_an_inline_enum_alias_is_ne004() {
        let (diagnostics, qualified) = run("type Choice = enum [Number(i32), Empty]; \
             fn make() -> Choice { Choice::Missing(42) }");
        assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
        assert_eq!(diagnostics[0].code.to_string(), "NE004");
        assert!(diagnostics[0].message.contains("Choice::Missing"));
        assert!(qualified.is_empty(), "{qualified:?}");
    }

    #[test]
    fn an_unknown_variant_through_an_alias_is_ne004() {
        let (diagnostics, _) = run("type Shape [ Empty ] type S = Shape; \
             fn f(s: S) -> i32 { let a := S::Missing; match s { S::Gone => 0, _ => 1 } }");
        let codes: Vec<String> = diagnostics.iter().map(|d| d.code.to_string()).collect();
        assert_eq!(codes, ["NE004", "NE004"], "{diagnostics:?}");
    }

    #[test]
    fn an_alias_of_an_imported_enum_is_checked_by_the_module_loader() {
        let (diagnostics, qualified) =
            run("type S = shapes::Shape; fn f() { let a := S::Circle(1.0); }");
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(
            qualified
                .iter()
                .any(|(path, _, _)| path == "shapes::Shape::Circle"),
            "{qualified:?}"
        );
    }

    #[test]
    fn pattern_bindings_are_scoped_to_their_arm() {
        let (diagnostics, _) =
            run("type E [ A(i32), B ] fn f(e: E) -> i32 { match e { E::A(n) => n, E::B => n } }");
        let codes: Vec<String> = diagnostics.iter().map(|d| d.code.to_string()).collect();
        assert_eq!(codes, ["NE001"], "{diagnostics:?}");
    }

    #[test]
    fn nested_tuple_pattern_names_are_bound_and_wildcards_are_not_names() {
        let (diagnostics, qualified) = run("fn f() -> i32 { let pair := ((40, true), 2); \
             let ((number, enabled), _) := pair; if enabled { number } else { 0 } }");
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
        assert!(qualified.is_empty(), "{qualified:?}");
    }
}

#[cfg(test)]
mod array_tests {
    use super::*;
    use memobits_diagnostics::SourceId;

    #[test]
    fn array_element_types_and_expression_children_are_resolved() {
        let parsed = memobits_syntax::parse(
            SourceId(0),
            "fn f(a: array<array<Missing, 2>, 3>) { [unknown]; [other; 2]; a[index]; }",
        );
        assert!(parsed.diagnostics.is_empty());
        let (diagnostics, _) = check_module(&parsed.module);
        for name in ["Missing", "unknown", "other", "index"] {
            assert!(
                diagnostics.iter().any(|d| d.message.contains(name)),
                "{name}: {diagnostics:?}"
            );
        }
        assert_eq!(diagnostics.len(), 4);
    }

    #[test]
    fn nested_array_elements_discover_qualified_type_dependencies() {
        let parsed = memobits_syntax::parse(
            SourceId(0),
            "fn f(a: array<array<self::model::Value, 2>, 3>) {}",
        );
        let (diagnostics, qualified) = check_module(&parsed.module);
        assert!(diagnostics.is_empty());
        assert_eq!(qualified.len(), 1);
        assert_eq!(qualified[0].0, "self::model::Value");
        assert_eq!(qualified[0].2, Requires::Type);
    }
}
