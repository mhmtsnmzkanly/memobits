//! Associated functions: methods declared without `self` in an inherent
//! `extend` block, called as `Type::name(...)`.
//!
//! After `Self` is resolved, each such method becomes an ordinary module
//! function named `Type::name`. It keeps the extension's generic parameters
//! (followed by the method's own), the type's `where` bounds, and the method's
//! visibility, so resolution, generics, imports (`module::Type::name`) and
//! lowering reuse the function machinery. The remaining methods stay in the
//! extension.
use crate::{GenericParameter, ItemKind, Module, Node, WhereBound};
use memobits_diagnostics::{Category, Diagnostic, DiagnosticCode, Severity, Span};

fn error(span: Span, message: impl Into<String>) -> Diagnostic {
    let mut d = Diagnostic::new(
        DiagnosticCode::new(Category::Syntax, 2).unwrap(),
        Severity::Error,
        message,
    );
    d.span = Some(span);
    d
}

pub(crate) fn same_type(a: &crate::Type, b: &crate::Type) -> bool {
    use crate::TypeArgument::*;
    a.path == b.path
        && a.arguments.len() == b.arguments.len()
        && a.arguments
            .iter()
            .zip(&b.arguments)
            .all(|(a, b)| match (a, b) {
                (Type(a), Type(b)) => same_type(a, b),
                (TupleField { label: x, ty: a }, TupleField { label: y, ty: b }) => {
                    x == y && same_type(a, b)
                }
                (
                    Reference {
                        access: x,
                        referent: a,
                        ..
                    },
                    Reference {
                        access: y,
                        referent: b,
                        ..
                    },
                ) => x == y && same_type(a, b),
                (Integer(x), Integer(y)) => x.raw == y.raw,
                _ => a == b,
            })
}

// Projection paths carry a compact qualifier so the ordinary associated
// name lookup can distinguish two specializations of the same interface.
pub(crate) fn qualify_projection(name: &mut String, args: &[crate::TypeArgument]) -> bool {
    if args.is_empty() {
        return true;
    }
    let mut names = vec![];
    for arg in args {
        let crate::TypeArgument::Type(ty) = arg else {
            return false;
        };
        if ty.path.len() != 1 || !ty.arguments.is_empty() {
            return false;
        }
        names.push(ty.path[0].as_str());
    }
    name.push_str(&format!("<{}>", names.join(",")));
    true
}

pub(crate) fn resolve(module: &mut Module, diagnostics: &mut Vec<Diagnostic>) {
    if !module.items.iter().any(|item| match &item.kind {
        ItemKind::Extension { .. } => true,
        ItemKind::Interface { methods, .. } | ItemKind::InherentExtension { methods, .. } => {
            methods.iter().any(|method| method.associated)
        }
        _ => false,
    }) {
        return;
    }
    let declared: Vec<(String, Vec<WhereBound>, bool)> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Type {
                name,
                bounds,
                generic_parameters,
                ..
            } => Some((name.clone(), bounds.clone(), !generic_parameters.is_empty())),
            _ => None,
        })
        .collect();
    let variants: std::collections::HashSet<_> = module
        .items
        .iter()
        .flat_map(|item| match &item.kind {
            ItemKind::Type {
                name,
                definition: crate::TypeDefinition::Enum(variants),
                ..
            } => variants
                .iter()
                .map(|v| format!("{name}::{}", v.name))
                .collect(),
            _ => Vec::new(),
        })
        .collect();
    let imports: std::collections::HashMap<_, _> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Use { path, alias, .. } if path.len() > 1 => {
                Some((alias.as_ref().or(path.last())?.clone(), path.clone()))
            }
            _ => None,
        })
        .collect();
    let mut generated = Vec::new();
    let constructors: Vec<_> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Use { path, alias, .. } if path == &["core", "ops", "Construct"] => {
                Some(vec![alias.clone().unwrap_or_else(|| "Construct".into())])
            }
            ItemKind::Use { path, alias, .. } if path == &["core", "ops"] => Some(vec![
                alias.clone().unwrap_or_else(|| "ops".into()),
                "Construct".into(),
            ]),
            _ => None,
        })
        .collect();
    for item in &mut module.items {
        // Keep the interface as evidence and lift the static member through
        // the same path as inherent constructors.
        if let ItemKind::Extension {
            public,
            target,
            interface,
            associated_types,
            methods,
        } = &mut item.kind
        {
            if interface.path == ["core", "ops", "Construct"]
                || constructors.contains(&interface.path)
            {
                if !associated_types.is_empty()
                    || !matches!(methods.as_slice(),[m] if !m.constant && m.associated && m.name=="construct" && m.parameters.is_empty() && m.generic_parameters.is_empty() && m.result.as_ref().is_some_and(|r|same_type(r,target)))
                {
                    diagnostics.push(error(
                        item.span,
                        "Construct requires fn construct() -> Self",
                    ));
                    continue;
                }
                methods[0].public |= *public;
                generated.push(Node {
                    span: methods[0].span,
                    kind: ItemKind::Extension {
                        public: methods[0].public,
                        target: target.clone(),
                        interface: interface.clone(),
                        associated_types: vec![],
                        methods: vec![],
                    },
                });
                item.kind = ItemKind::InherentExtension {
                    public: *public,
                    target: target.clone(),
                    generic_parameters: vec![],
                    methods: std::mem::take(methods),
                };
            }
        }
        match &mut item.kind {
            ItemKind::InherentExtension {
                target,
                generic_parameters,
                methods,
                ..
            } => {
                if !methods.iter().any(|method| method.associated) {
                    continue;
                }
                let Some(name) = declared
                    .iter()
                    .find(|(name, _, _)| target.path.as_slice() == [name.as_str()])
                else {
                    for method in methods.iter().filter(|method| method.associated) {
                        diagnostics.push(error(
                            method.span,
                            "associated functions require the extended type to be declared in this module",
                        ));
                    }
                    methods.retain(|method| !method.associated);
                    continue;
                };
                let (type_name, type_bounds, generic_owner) = name;
                let (associated, kept): (Vec<_>, Vec<_>) = std::mem::take(methods)
                    .into_iter()
                    .partition(|method| method.associated);
                *methods = kept;
                for method in associated {
                    if method.constant {
                        let name = format!("{type_name}::{}", method.name);
                        if variants.contains(&name) {
                            diagnostics.push(error(
                                method.span,
                                format!("constant '{name}' conflicts with an enum variant"),
                            ));
                        }
                        if *generic_owner
                            || !target.arguments.is_empty()
                            || !generic_parameters.is_empty()
                        {
                            diagnostics.push(error(
                                method.span,
                                "associated constants require a non-generic owner",
                            ));
                        }
                        if let Some(value) = method.default_result {
                            generated.push(Node {
                                span: method.span,
                                kind: ItemKind::Const {
                                    public: method.public,
                                    name,
                                    ty: method.result.unwrap_or_else(|| target.clone()),
                                    value,
                                },
                            });
                        }
                        continue;
                    }
                    if method.name == "construct" {
                        let value = method.result.as_ref().and_then(|ty| {
                            if ty.path == ["!"] {
                                match ty.arguments.first()? {
                                    crate::TypeArgument::Type(value) => Some(value),
                                    _ => None,
                                }
                            } else {
                                Some(ty)
                            }
                        });
                        if value.is_none_or(|ty| !same_type(ty, target)) {
                            diagnostics
                                .push(error(method.span, "construct must return Self or Self ! E"));
                        }
                    }
                    let Some(body) = method.body else {
                        continue;
                    };
                    let mut parameters_generic: Vec<GenericParameter> = generic_parameters.clone();
                    parameters_generic.extend(method.generic_parameters);
                    let mut bounds = type_bounds.clone();
                    bounds.extend(method.bounds);
                    generated.push(Node {
                        span: method.span,
                        kind: ItemKind::Function {
                            constant: false,
                            public: method.public,
                            external: false,
                            test: false,
                            name: format!("{type_name}::{}", method.name),
                            generic_parameters: parameters_generic,
                            bounds,
                            parameters: method.parameters,
                            result: method.result,
                            return_source: None,
                            default_result: method.default_result,
                            body,
                        },
                    });
                }
            }
            ItemKind::Extension {
                public,
                target,
                interface,
                methods,
                ..
            } => {
                *public |= methods.iter().any(|m| m.constant && m.public);
                for constant in methods.iter_mut().filter(|method| method.constant) {
                    if !target.arguments.is_empty()
                        || !declared
                            .iter()
                            .any(|(name, _, generic)| !generic && target.path == [name.as_str()])
                    {
                        diagnostics.push(error(
                            constant.span,
                            "interface constants require a local non-generic owner",
                        ));
                        continue;
                    }
                    let Some(value) = constant.default_result.take() else {
                        continue;
                    };
                    let ty = constant
                        .result
                        .get_or_insert_with(|| target.clone())
                        .clone();
                    let mut path = target.path.clone();
                    if let [name] = interface.path.as_slice() {
                        path.extend(imports.get(name).unwrap_or(&interface.path).clone());
                    } else {
                        path.extend(interface.path.clone());
                    }
                    if !qualify_projection(path.last_mut().unwrap(), &interface.arguments) {
                        diagnostics.push(error(
                            constant.span,
                            "interface constant arguments must be simple type names",
                        ));
                        continue;
                    }
                    path.push(constant.name.clone());
                    let span = constant.span;
                    generated.push(Node {
                        span,
                        kind: ItemKind::Const {
                            public: *public || constant.public,
                            name: path.join("::"),
                            ty: ty.clone(),
                            value,
                        },
                    });
                    // Concrete reads inline through the normal constant folder.
                    // Generic reads use a private accessor selected by evidence.
                    generated.push(Node {
                        span,
                        kind: ItemKind::Function {
                            constant: false,
                            public: false,
                            external: false,
                            test: false,
                            name: crate::interface_constant_accessor(
                                item.span.start,
                                &constant.name,
                            ),
                            generic_parameters: vec![],
                            bounds: vec![],
                            parameters: vec![],
                            result: Some(ty),
                            return_source: None,
                            default_result: None,
                            body: crate::Block {
                                span,
                                statements: vec![],
                                tail: Some(Box::new(Node {
                                    span,
                                    kind: crate::ExprKind::Path(path),
                                })),
                            },
                        },
                    });
                }
                for method in methods
                    .iter()
                    .filter(|method| method.associated && !method.constant)
                {
                    diagnostics.push(error(
                        method.span,
                        "interface methods need a receiver: write `self`, `borrow self` or `share self`",
                    ));
                }
                methods.retain(|method| !method.associated || method.constant);
            }
            ItemKind::Interface { methods, .. } => {
                for method in methods
                    .iter()
                    .filter(|method| method.associated && !method.constant)
                {
                    diagnostics.push(error(
                        method.span,
                        "interface methods need a receiver: write `self`, `borrow self` or `share self`",
                    ));
                }
                methods.retain(|method| !method.associated || method.constant);
            }
            _ => {}
        }
    }
    module.items.append(&mut generated);
}
