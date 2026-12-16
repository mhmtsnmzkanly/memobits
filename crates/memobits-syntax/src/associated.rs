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

pub(crate) fn resolve(module: &mut Module, diagnostics: &mut Vec<Diagnostic>) {
    let declared: Vec<(String, Vec<WhereBound>)> = module
        .items
        .iter()
        .filter_map(|item| match &item.kind {
            ItemKind::Type { name, bounds, .. } => Some((name.clone(), bounds.clone())),
            _ => None,
        })
        .collect();
    let mut generated = Vec::new();
    for item in &mut module.items {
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
                    .find(|(name, _)| target.path.as_slice() == [name.clone()])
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
                let (type_name, type_bounds) = name;
                let (associated, kept): (Vec<_>, Vec<_>) = std::mem::take(methods)
                    .into_iter()
                    .partition(|method| method.associated);
                *methods = kept;
                for method in associated {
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
                        if value.is_none_or(|ty| ty.path != target.path) {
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
            ItemKind::Extension { methods, .. } => {
                for method in methods.iter().filter(|method| method.associated) {
                    diagnostics.push(error(
                        method.span,
                        "interface methods need a receiver: write `self`, `borrow self` or `share self`",
                    ));
                }
                methods.retain(|method| !method.associated);
            }
            ItemKind::Interface { methods, .. } => {
                for method in methods.iter().filter(|method| method.associated) {
                    diagnostics.push(error(
                        method.span,
                        "interface methods need a receiver: write `self`, `borrow self` or `share self`",
                    ));
                }
                methods.retain(|method| !method.associated);
            }
            _ => {}
        }
    }
    module.items.append(&mut generated);
}
