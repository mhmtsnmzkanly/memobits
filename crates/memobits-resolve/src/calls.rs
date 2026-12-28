use std::collections::{BTreeMap, BTreeSet};

use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};
use memobits_syntax::{
    Block, Expr, ExprKind, ItemKind, Parameter, Pattern, PatternKind, StatementKind,
};

use crate::{field_defaults::Defaults, Resolution};

pub(crate) fn desugar_named_and_default_calls(
    resolution: &mut Resolution,
    defaults: &Defaults,
) -> Vec<Span> {
    let mut owners = Vec::new();
    let mut public_constructors = BTreeSet::new();
    let mut signatures: BTreeMap<(String, String), Vec<Parameter>> = BTreeMap::new();
    let mut module_imports: BTreeMap<String, BTreeMap<String, (String, String)>> = BTreeMap::new();

    for (module_name, source) in &resolution.modules {
        let mut imports = BTreeMap::new();
        if let Some(prelude) = resolution.module_preludes.get(module_name) {
            for (alias, path) in prelude {
                if let Some((module, name)) = path.rsplit_once("::") {
                    imports.insert(alias.clone(), (module.to_owned(), name.to_owned()));
                }
            }
        }
        for item in &source.syntax.items {
            match &item.kind {
                ItemKind::Function {
                    name,
                    parameters,
                    public,
                    ..
                } => {
                    if *public && name.ends_with("::construct") {
                        public_constructors.insert((module_name.clone(), name.clone()));
                    }
                    signatures.insert(
                        (module_name.clone(), name.clone()),
                        crate::field_defaults::call_parameters(module_name, parameters),
                    );
                }
                ItemKind::Use { path, alias, .. } if path.len() >= 2 => {
                    let target_module = path[..path.len() - 1].join("::");
                    let target_name = path.last().unwrap().clone();
                    let local_name = alias.clone().unwrap_or_else(|| target_name.clone());
                    let resolved = resolution
                        .resolve_reexport(&target_module, &target_name)
                        .unwrap_or((target_module, target_name));
                    imports.insert(local_name, resolved);
                }
                _ => {}
            }
        }
        module_imports.insert(module_name.clone(), imports);
    }

    let module_names: Vec<String> = resolution.modules.keys().cloned().collect();
    let mut diagnostics = Vec::new();

    let reexports: BTreeMap<(String, String), (String, String)> = {
        let mut map = BTreeMap::new();
        for (mod_name, src) in &resolution.modules {
            for item in &src.syntax.items {
                if let ItemKind::Use {
                    public: true,
                    path,
                    alias,
                    ..
                } = &item.kind
                {
                    if path.len() >= 2 {
                        let export_name = alias
                            .clone()
                            .unwrap_or_else(|| path.last().unwrap().clone());
                        let target_mod = path[..path.len() - 1].join("::");
                        let target_name = path.last().unwrap();
                        let resolved = resolution
                            .resolve_reexport(&target_mod, target_name)
                            .unwrap_or_else(|| (target_mod, target_name.clone()));
                        map.insert((mod_name.clone(), export_name), resolved);
                    }
                }
            }
        }
        map
    };
    for module_name in module_names {
        let imports = &module_imports[&module_name];
        let source = resolution.modules.get_mut(&module_name).unwrap();
        let mut desugarer = CallDesugarer {
            current_module: &module_name,
            imports,
            defaults,
            module_imports: &module_imports,
            public_constructors: &public_constructors,
            signatures: &signatures,
            reexports: &reexports,
            scopes: Vec::new(),
            diagnostics: &mut diagnostics,
            default_owners: &mut owners,
            uses_default: false,
        };
        desugarer.module(&mut source.syntax);
    }

    resolution.diagnostics.extend(diagnostics);
    owners
}

struct CallDesugarer<'a> {
    defaults: &'a Defaults,
    module_imports: &'a BTreeMap<String, BTreeMap<String, (String, String)>>,
    current_module: &'a str,
    imports: &'a BTreeMap<String, (String, String)>,
    public_constructors: &'a BTreeSet<(String, String)>,
    signatures: &'a BTreeMap<(String, String), Vec<Parameter>>,
    reexports: &'a BTreeMap<(String, String), (String, String)>,
    scopes: Vec<BTreeSet<String>>,
    diagnostics: &'a mut Vec<Diagnostic>,
    default_owners: &'a mut Vec<Span>,
    uses_default: bool,
}

/// Prepare a standalone module for type checking and lowering, keeping
/// the original syntax borrowed when no initializer or constructor needs expansion.
pub fn expand_field_defaults(
    module: &memobits_syntax::Module,
) -> Result<std::borrow::Cow<'_, memobits_syntax::Module>, Vec<Diagnostic>> {
    use memobits_syntax::TypeDefinition;
    use std::borrow::Cow;
    if !module.items.iter().any(|item| crate::field_defaults::has_record_defaults(item) || matches!(&item.kind,
        ItemKind::Type { definition: TypeDefinition::Struct(fields), .. } if fields.iter().any(|field| field.default.is_some())
    ) || matches!(&item.kind, ItemKind::Function { name, .. } if name.ends_with("::construct"))) {
        return Ok(Cow::Borrowed(module));
    }
    let mut expanded = module.clone();
    let mut defaults = Defaults::default();
    defaults.register("", &mut expanded);
    let mut diagnostics = Vec::new();
    let signatures = expanded
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Function {
                name, parameters, ..
            } => Some(((String::new(), name.clone()), parameters.clone())),
            _ => None,
        })
        .collect();
    CallDesugarer {
        current_module: "",
        imports: &BTreeMap::new(),
        defaults: &defaults,
        module_imports: &BTreeMap::new(),
        public_constructors: &BTreeSet::new(),
        signatures: &signatures,
        reexports: &BTreeMap::new(),
        scopes: Vec::new(),
        diagnostics: &mut diagnostics,
        default_owners: &mut Vec::new(),
        uses_default: false,
    }
    .module(&mut expanded);
    if diagnostics.is_empty() {
        Ok(Cow::Owned(expanded))
    } else {
        Err(diagnostics)
    }
}

fn nonliteral(value: &Expr) -> bool {
    !matches!(
        value.kind,
        ExprKind::Number(_)
            | ExprKind::TypedNumber { .. }
            | ExprKind::Bool(_)
            | ExprKind::CharLiteral(_)
            | ExprKind::StringLiteral(_)
    )
}

impl CallDesugarer<'_> {
    fn module(&mut self, module: &mut memobits_syntax::Module) {
        for item in &mut module.items {
            self.uses_default = false;
            match &mut item.kind {
                ItemKind::Function {
                    parameters,
                    body,
                    default_result,
                    generic_parameters,
                    ..
                } => {
                    self.uses_default = parameters
                        .iter()
                        .filter_map(|p| p.default.as_ref())
                        .any(nonliteral);
                    self.scopes.push(
                        parameters
                            .iter()
                            .map(|parameter| parameter.name.clone())
                            .chain(generic_parameters.iter().map(|p| p.name.clone()))
                            .collect(),
                    );
                    if let Some(default) = default_result {
                        self.expr(default);
                    }
                    self.block(body);
                    self.scopes.pop();
                }
                ItemKind::Extension { methods, .. }
                | ItemKind::InherentExtension { methods, .. } => {
                    for method in methods {
                        if let Some(body) = &mut method.body {
                            let mut scope: BTreeSet<String> = method
                                .parameters
                                .iter()
                                .map(|parameter| parameter.name.clone())
                                .collect();
                            scope.insert("self".to_owned());
                            self.scopes.push(scope);
                            if let Some(default) = &mut method.default_result {
                                self.expr(default);
                            }
                            self.block(body);
                            self.scopes.pop();
                        }
                    }
                }
                _ => {}
            }
            if self.uses_default {
                self.default_owners.push(item.span);
            }
        }
    }
    fn error(&mut self, number: u16, span: Span, message: impl Into<String>) {
        self.diagnostics.push(Diagnostic {
            code: DiagnosticCode::new(Category::Type, number).expect("valid diagnostic code"),
            severity: Severity::Error,
            message: message.into(),
            span: Some(span),
            labels: Vec::new(),
            help: None,
        });
    }

    fn is_shadowed(&self, name: &str) -> bool {
        self.scopes.iter().rev().any(|scope| scope.contains(name))
    }

    /// Resolve the type in its declaration module. Reuse the ordinary
    /// function path for signature expansion and later specialization.
    fn constructor(&mut self, path: &mut Vec<String>, span: Span) {
        let self_call = path
            .first()
            .is_some_and(|p| p == memobits_syntax::SELF_CONSTRUCTOR);
        let target = if self_call {
            &path[1..]
        } else {
            path.as_slice()
        };
        let target = match target {
            [ty @ .., member] if !ty.is_empty() && member == "construct" => ty,
            path => path,
        };
        let Some((last, prefix)) = target.split_last() else {
            return;
        };
        if !self_call && prefix.is_empty() && self.is_shadowed(last) {
            return;
        }
        let (module, name) = if prefix.is_empty() {
            self.imports
                .get(last)
                .cloned()
                .unwrap_or_else(|| (self.current_module.to_owned(), last.clone()))
        } else {
            (prefix.join("::"), last.clone())
        };
        let key = (module, format!("{name}::construct"));
        if !self.signatures.contains_key(&key) {
            return;
        }
        if key.0 == self.current_module {
            *path = vec![key.1];
        } else if self.public_constructors.contains(&key) {
            *path = vec![key.0, key.1];
        } else {
            self.error(25, span, format!("constructor of '{name}' is private"));
        }
    }

    fn lookup_function<'b>(&self, path: &'b [String]) -> Option<(&'b str, &[Parameter])> {
        if path.len() == 1 {
            let name = &path[0];
            if self.is_shadowed(name) {
                return None;
            }
            if let Some(target) = self.imports.get(name) {
                return self
                    .signatures
                    .get(target)
                    .map(|params| (name.as_str(), params.as_slice()));
            }
            return self
                .signatures
                .get(&(self.current_module.to_owned(), name.clone()))
                .map(|params| (name.as_str(), params.as_slice()));
        }
        if path.len() >= 2 {
            let module_part = path[..path.len() - 1].join("::");
            let fn_name = &path[path.len() - 1];
            let key = self
                .reexports
                .get(&(module_part.clone(), fn_name.clone()))
                .cloned()
                .unwrap_or_else(|| (module_part, fn_name.clone()));
            return self
                .signatures
                .get(&key)
                .map(|params| (fn_name.as_str(), params.as_slice()));
        }
        None
    }

    fn block(&mut self, block: &mut Block) {
        self.scopes.push(BTreeSet::new());
        for statement in &mut block.statements {
            match &mut statement.kind {
                StatementKind::Binding { name, value, .. } => {
                    self.expr(value);
                    self.scopes.last_mut().unwrap().insert(name.clone());
                }
                StatementKind::Destructure { fields, value, .. } => {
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
                        self.scopes
                            .last_mut()
                            .unwrap()
                            .insert(element.binding.clone());
                    }
                }
                StatementKind::Assign { target, value, .. } => {
                    self.expr(target);
                    self.expr(value);
                }
                StatementKind::Expression(expr) => self.expr(expr),
                StatementKind::Return(Some(expr)) => self.expr(expr),
                StatementKind::Return(None)
                | StatementKind::Break(_)
                | StatementKind::Continue(_) => {}
                StatementKind::MultipleAssign(body) | StatementKind::Loop(body) => self.block(body),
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
            }
        }
        if let Some(tail) = &mut block.tail {
            self.expr(tail);
        }
        self.scopes.pop();
    }

    fn pattern_bindings(pattern: &Pattern, out: &mut BTreeSet<String>) {
        match &pattern.kind {
            PatternKind::Wildcard
            | PatternKind::Literal(_)
            | PatternKind::Range { .. }
            | PatternKind::Constant { .. } => {}
            PatternKind::Binding(name) => {
                out.insert(name.clone());
            }
            PatternKind::At { binding, pattern } => {
                out.insert(binding.clone());
                Self::pattern_bindings(pattern, out);
            }
            PatternKind::Tuple(items) => {
                for item in items {
                    Self::pattern_bindings(item, out);
                }
            }
            PatternKind::Variant { slots, .. } => {
                for slot in slots {
                    Self::pattern_bindings(slot, out);
                }
            }
            PatternKind::Struct { fields, .. } => {
                for field in fields {
                    Self::pattern_bindings(&field.pattern, out);
                }
            }
            PatternKind::Or(alts) => {
                for alt in alts {
                    Self::pattern_bindings(alt, out);
                }
            }
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        let span = expr.span;
        match &mut expr.kind {
            ExprKind::Interpolation(parts) => {
                for value in parts.iter_mut().filter_map(|part| part.value_mut()) {
                    self.expr(value);
                }
            }
            ExprKind::Array(items) => {
                for item in items {
                    self.expr(item);
                }
            }
            ExprKind::Tuple(items) => {
                for item in items {
                    self.expr(&mut item.value);
                }
            }
            ExprKind::RepeatArray { value, .. }
            | ExprKind::ConstArray(value)
            | ExprKind::Unary { operand: value, .. }
            | ExprKind::Cast { value, .. }
            | ExprKind::Propagate(value)
            | ExprKind::Field { base: value, .. }
            | ExprKind::OptionalField { base: value, .. } => self.expr(value),
            ExprKind::Index { base, index }
            | ExprKind::Binary {
                left: base,
                right: index,
                ..
            } => {
                self.expr(base);
                self.expr(index);
            }
            ExprKind::Struct { path, fields, .. } => {
                for field in fields.iter_mut() {
                    self.expr(&mut field.value);
                }
                self.defaults.fill(
                    self.current_module,
                    path,
                    fields,
                    span,
                    self.module_imports,
                    self.reexports,
                );
            }
            ExprKind::Block(body) => self.block(body),
            ExprKind::Function(function) => {
                let scope: BTreeSet<String> =
                    function.parameters.iter().map(|p| p.name.clone()).collect();
                self.scopes.push(scope);
                if let Some(default) = &mut function.default_result {
                    self.expr(default);
                }
                self.block(&mut function.body);
                self.scopes.pop();
            }
            ExprKind::If {
                condition,
                then_branch,
                else_branch,
            } => {
                self.expr(condition);
                self.block(then_branch);
                if let Some(else_branch) = else_branch {
                    self.expr(else_branch);
                }
            }
            ExprKind::Match { scrutinee, arms } => {
                self.expr(scrutinee);
                for arm in arms {
                    let mut scope = BTreeSet::new();
                    Self::pattern_bindings(&arm.pattern, &mut scope);
                    self.scopes.push(scope);
                    if let Some(guard) = &mut arm.guard {
                        self.expr(guard);
                    }
                    self.expr(&mut arm.body);
                    self.scopes.pop();
                }
            }
            ExprKind::Call {
                callee,
                arguments,
                argument_names,
                argument_order,
                ..
            } => {
                if let ExprKind::Path(path) = &mut callee.kind {
                    self.constructor(path, callee.span);
                }
                self.expr(callee);
                for arg in arguments.iter_mut() {
                    self.expr(arg);
                }
                let resolved = match &callee.kind {
                    ExprKind::Path(path) => self
                        .lookup_function(path)
                        .map(|(name, params)| (name.to_owned(), params.to_vec())),
                    _ => None,
                };
                if let Some((fn_name, params)) = resolved {
                    let has_defaults = params.iter().any(|p| p.default.is_some());
                    if !argument_names.is_empty() || has_defaults {
                        self.desugar_call(
                            span,
                            &fn_name,
                            &params,
                            arguments,
                            argument_names,
                            argument_order,
                        );
                    }
                } else if !argument_names.is_empty() {
                    self.error(
                        10,
                        span,
                        "named arguments are only supported on direct function calls",
                    );
                }
            }
            ExprKind::Number(_)
            | ExprKind::TypedNumber { .. }
            | ExprKind::EmbeddedBytes(_)
            | ExprKind::StringLiteral(_)
            | ExprKind::CharLiteral(_)
            | ExprKind::Bool(_)
            | ExprKind::Path(_) => {}
        }
    }

    fn desugar_call(
        &mut self,
        span: Span,
        fn_name: &str,
        params: &[Parameter],
        arguments: &mut Vec<Expr>,
        argument_names: &mut Vec<Option<String>>,
        argument_order: &mut Vec<usize>,
    ) {
        let mut slots: Vec<Option<Expr>> = vec![None; params.len()];
        let mut order = Vec::new();
        let mut seen_named = false;
        let mut had_error = false;

        let provided = std::mem::take(arguments);
        let names = std::mem::take(argument_names);

        for (index, arg) in provided.into_iter().enumerate() {
            let opt_name = names.get(index).and_then(|n| n.as_deref());
            match opt_name {
                None => {
                    if seen_named {
                        self.error(
                            10,
                            arg.span,
                            "positional argument cannot follow a named argument",
                        );
                        had_error = true;
                        continue;
                    }
                    if index >= params.len() {
                        self.error(
                            10,
                            arg.span,
                            format!("too many arguments for function '{fn_name}'"),
                        );
                        had_error = true;
                        continue;
                    }
                    slots[index] = Some(arg);
                    order.push(index);
                }
                Some(name) => {
                    seen_named = true;
                    let Some(param_index) = params.iter().position(|p| p.name == name) else {
                        self.error(
                            10,
                            arg.span,
                            format!("function '{fn_name}' has no parameter '{name}'"),
                        );
                        had_error = true;
                        continue;
                    };
                    if slots[param_index].is_some() {
                        self.error(
                            10,
                            arg.span,
                            format!("duplicate argument for parameter '{name}'"),
                        );
                        had_error = true;
                        continue;
                    }
                    slots[param_index] = Some(arg);
                    order.push(param_index);
                }
            }
        }

        let mut reordered = Vec::with_capacity(params.len());
        for (index, slot) in slots.into_iter().enumerate() {
            if let Some(arg) = slot {
                reordered.push(arg);
            } else if let Some(default) = &params[index].default {
                self.uses_default |= nonliteral(default);
                reordered.push(default.clone());
                order.push(index);
            } else {
                self.error(
                    10,
                    span,
                    format!(
                        "missing required argument for parameter '{}'",
                        params[index].name
                    ),
                );
                had_error = true;
            }
        }

        if !had_error {
            *arguments = reordered;
            if !order.iter().copied().eq(0..params.len()) {
                *argument_order = order;
            }
        }
    }
}
