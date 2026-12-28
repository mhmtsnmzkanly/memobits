//! Module-scoped field and owned record argument initializers. A private function gives each default
//! its declaration environment and a fresh result for every construction.
use memobits_diagnostics::Span;
use memobits_syntax::{
    Access, Block, Expr, ExprKind, FieldInit, GenericParameter, Item, ItemKind, Module, Parameter,
    Statement, StatementKind, Type, TypeDefinition, WhereBound,
};
use std::collections::{BTreeMap, BTreeSet};

pub const PREFIX: &str = "$default$";

type Key = (String, String);
type Imports = BTreeMap<String, BTreeMap<String, Key>>;

#[derive(Default)]
pub(super) struct Defaults {
    fields: BTreeMap<Key, Vec<(String, String)>>,
    aliases: BTreeMap<Key, Vec<String>>,
}

fn initializer(
    helper: String,
    ty: &Type,
    value: Expr,
    generic_parameters: &[GenericParameter],
    bounds: &[WhereBound],
) -> Item {
    let span = value.span;
    Item {
        span,
        kind: ItemKind::Function {
            constant: false,
            name: helper,
            public: false,
            test: false,
            external: false,
            generic_parameters: generic_parameters.to_vec(),
            bounds: bounds.to_vec(),
            parameters: Vec::new(),
            result: Some(ty.clone()),
            return_source: None,
            default_result: None,
            body: Block {
                span,
                statements: vec![Statement {
                    span,
                    kind: StatementKind::Binding {
                        mutable: false,
                        name: "$field".into(),
                        annotation: Some(ty.clone()),
                        value,
                    },
                }],
                tail: Some(Box::new(Expr {
                    span,
                    kind: ExprKind::Path(vec!["$field".into()]),
                })),
            },
        },
    }
}

// Only an owned, non-generic direct function parameter gets a fresh
// initializer. Do not convert a borrowed argument into an owned temporary.
fn record_default(parameter: &Parameter) -> bool {
    parameter.access == Access::Owned
        && parameter.ty.arguments.is_empty()
        && matches!(parameter.default.as_ref().map(|e| &e.kind),
            Some(ExprKind::Struct { type_arguments, .. }) if type_arguments.is_empty())
}

pub(super) fn has_record_defaults(item: &Item) -> bool {
    matches!(&item.kind, ItemKind::Function {
        parameters, generic_parameters, bounds, external: false, constant: false, ..
    } if generic_parameters.is_empty() && bounds.is_empty() && parameters.iter().any(record_default))
}

impl Defaults {
    pub(super) fn register(&mut self, module: &str, syntax: &mut Module) {
        let mut helpers = Vec::new();
        for (declaration, item) in syntax.items.iter_mut().enumerate() {
            if has_record_defaults(item) {
                let ItemKind::Function { parameters, .. } = &mut item.kind else {
                    unreachable!()
                };
                for (index, parameter) in parameters
                    .iter_mut()
                    .enumerate()
                    .filter(|(_, p)| record_default(p))
                {
                    let value = parameter.default.take().expect("matched record literal");
                    let helper = format!("{PREFIX}argument${declaration}${index}");
                    parameter.default = Some(initializer_call(module, module, &helper, value.span));
                    helpers.push(initializer(helper, &parameter.ty, value, &[], &[]));
                }
                continue;
            }
            let ItemKind::Type {
                name,
                generic_parameters,
                bounds,
                definition,
                ..
            } = &mut item.kind
            else {
                continue;
            };
            let key = (module.to_owned(), name.clone());
            if let TypeDefinition::Alias(target) = definition {
                self.aliases.insert(key, target.path.clone());
                continue;
            }
            let TypeDefinition::Struct(fields) = definition else {
                continue;
            };
            for (index, field) in fields.iter_mut().enumerate() {
                let Some(value) = field.default.take() else {
                    continue;
                };
                let helper = format!("{PREFIX}{declaration}${name}${index}");
                field.default_helper = Some(helper.clone());
                self.fields
                    .entry(key.clone())
                    .or_default()
                    .push((field.name.clone(), helper.clone()));
                helpers.push(initializer(
                    helper,
                    &field.ty,
                    value,
                    generic_parameters,
                    bounds,
                ));
            }
        }
        syntax.items.extend(helpers);
    }

    pub(super) fn fill(
        &self,
        module: &str,
        path: &[String],
        fields: &mut Vec<FieldInit>,
        span: Span,
        imports: &Imports,
        reexports: &BTreeMap<Key, Key>,
    ) {
        if self.fields.is_empty()
            || fields
                .last()
                .is_some_and(|field| field.name == memobits_syntax::RECORD_BASE)
        {
            return;
        }
        let resolve = |module: &str, path: &[String]| {
            let (name, prefix) = path.split_last()?;
            let key = match prefix {
                [] => imports
                    .get(module)
                    .and_then(|map| map.get(name))
                    .cloned()
                    .unwrap_or_else(|| (module.to_owned(), name.clone())),
                [head] if head == "self" => (module.to_owned(), name.clone()),
                _ => (prefix.join("::"), name.clone()),
            };
            Some(reexports.get(&key).cloned().unwrap_or(key))
        };
        let Some(mut key) = resolve(module, path) else {
            return;
        };
        let mut seen = BTreeSet::new();
        while let Some(target) = self.aliases.get(&key) {
            if !seen.insert(key.clone()) {
                return;
            }
            let Some(next) = resolve(&key.0, target) else {
                return;
            };
            key = next;
        }
        let Some(defaults) = self.fields.get(&key) else {
            return;
        };
        for (name, helper) in defaults {
            if fields.iter().any(|field| field.name == *name) {
                continue;
            }
            fields.push(default_initializer(module, &key.0, name, helper, span));
        }
    }
}

/// Call a private initializer in its declaring module, including when the
/// target of a contextual record literal is learned during type checking.
pub fn default_initializer(
    module: &str,
    declaring: &str,
    name: &str,
    helper: &str,
    span: Span,
) -> FieldInit {
    FieldInit {
        span,
        name: name.to_owned(),
        value: initializer_call(module, declaring, helper, span),
    }
}

fn initializer_call(module: &str, declaring: &str, helper: &str, span: Span) -> Expr {
    let mut path = if declaring == module {
        Vec::new()
    } else {
        std::iter::once("self")
            .chain(declaring.split("::"))
            .map(str::to_owned)
            .collect()
    };
    path.push(helper.to_owned());
    let callee = Box::new(Expr {
        span,
        kind: ExprKind::Path(path),
    });
    Expr {
        span,
        kind: ExprKind::Call {
            callee,
            type_arguments: Vec::new(),
            arguments: Vec::new(),
            argument_names: Vec::new(),
            argument_order: Vec::new(),
            interface: None,
        },
    }
}

// The declaration uses a local private call. Only the copy inserted
// into callers needs an absolute path, just like an omitted field.
pub(super) fn call_parameters(module: &str, parameters: &[Parameter]) -> Vec<Parameter> {
    let mut params = parameters.to_vec();
    for p in &mut params {
        let Some(default) = &mut p.default else {
            continue;
        };
        let ExprKind::Call { callee, .. } = &default.kind else {
            continue;
        };
        let ExprKind::Path(path) = &callee.kind else {
            continue;
        };
        if let [name] = path.as_slice() {
            if name.starts_with(PREFIX) {
                *default = initializer_call("", module, name, default.span);
            }
        }
    }
    params
}
