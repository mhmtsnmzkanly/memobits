//! Module-scoped field initializers. A private function gives each default
//! its declaration environment and a fresh result for every construction.
use memobits_diagnostics::Span;
use memobits_syntax::{
    Block, Expr, ExprKind, FieldInit, Item, ItemKind, Module, Statement, StatementKind,
    TypeDefinition,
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

impl Defaults {
    pub(super) fn register(&mut self, module: &str, syntax: &mut Module) {
        let mut helpers = Vec::new();
        for (declaration, item) in syntax.items.iter_mut().enumerate() {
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
                let span = value.span;
                let helper = format!("{PREFIX}{declaration}${name}${index}");
                field.default_helper = Some(helper.clone());
                self.fields
                    .entry(key.clone())
                    .or_default()
                    .push((field.name.clone(), helper.clone()));
                helpers.push(Item {
                    span,
                    kind: ItemKind::Function {
                        constant: false,
                        name: helper,
                        public: false,
                        test: false,
                        external: false,
                        generic_parameters: generic_parameters.clone(),
                        bounds: bounds.clone(),
                        parameters: Vec::new(),
                        result: Some(field.ty.clone()),
                        return_source: None,
                        default_result: None,
                        body: Block {
                            span,
                            statements: vec![Statement {
                                span,
                                kind: StatementKind::Binding {
                                    mutable: false,
                                    name: "$field".into(),
                                    annotation: Some(field.ty.clone()),
                                    value,
                                },
                            }],
                            tail: Some(Box::new(Expr {
                                span,
                                kind: ExprKind::Path(vec!["$field".into()]),
                            })),
                        },
                    },
                });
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
    let value = Expr {
        span,
        kind: ExprKind::Call {
            callee,
            type_arguments: Vec::new(),
            arguments: Vec::new(),
            argument_names: Vec::new(),
            argument_order: Vec::new(),
            interface: None,
        },
    };
    FieldInit {
        span,
        name: name.to_owned(),
        value,
    }
}
