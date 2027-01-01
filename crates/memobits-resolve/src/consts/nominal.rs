//! Structural values for associated constants. Only the declared record
//! fields and enum variants can construct a value during constant evaluation.
use super::*;
use memobits_syntax::FieldInit;

fn nodes(value: &CVal) -> usize {
    1 + match value {
        CVal::Variant(_, args) => args.iter().map(|v| nodes(&v.1)).sum::<usize>(),
        CVal::Record(fields) => fields.iter().map(|(_, v)| nodes(&v.1)).sum(),
        _ => 0,
    }
}

impl Folder<'_> {
    pub(super) fn member_key(&self, module: &str, path: &[String]) -> Option<Key> {
        let expand = |origin: &str, name: &str| {
            crate::expand_member(
                name,
                origin,
                self.type_imports.get(module).map(std::rc::Rc::as_ref),
            )
        };
        if let [owner, rest @ ..] = path {
            let name = rest.join("::");
            let local = (
                module.to_owned(),
                expand(module, &format!("{owner}::{name}")),
            );
            if self.decls.contains_key(&local) {
                return Some(local);
            }
            let mut current = &(module.to_owned(), owner.clone());
            for _ in 0..MAX_CONST_EXPR_DEPTH {
                let Some(next) = self.imports.get(current) else {
                    break;
                };
                let key = (
                    next.0.clone(),
                    expand(&next.0, &format!("{}::{name}", next.1)),
                );
                if self.decls.contains_key(&key) {
                    return Some(key);
                }
                current = next;
            }
        }
        // A module-qualified constant is relative to the declaring package,
        // just like a qualified call to a constant function.
        let qualified = self.packages.map_or_else(
            || path.join("::"),
            |packages| crate::expand_package_path(module, path, packages).join("::"),
        );
        (self.split)(&qualified).map(|(module, name)| {
            let name = expand(&module, &name);
            (module, name)
        })
    }

    fn component(&mut self, ty: &Type, expr: &Expr, module: &str, depth: usize) -> Option<Const> {
        let expected = self.resolve_const_type(ty, module, 0)?;
        if matches!(expected, CTy::Array(..)) {
            return self.fail(
                Category::Type,
                17,
                expr.span,
                "array fields are not supported in structural constants",
            );
        }
        let value = self.eval(expr, Some(&expected), module, depth)?;
        if value.0 != expected {
            return self.fail(
                Category::Type,
                2,
                expr.span,
                &format!(
                    "expected {}, found {} in constant",
                    expected.name(),
                    value.0.name()
                ),
            );
        }
        Some(value)
    }

    // None leaves references to other constants for ordinary path lookup.
    pub(super) fn aggregate(
        &mut self,
        expr: &Expr,
        key: &Key,
        module: &str,
        depth: usize,
    ) -> Option<Option<Const>> {
        let mut size = 1;
        let value = match (self.shapes.get(key)?, &expr.kind) {
            (TypeDefinition::Enum(variants), kind) => {
                let (path, args) = match kind {
                    ExprKind::Path(path) => (path, &[][..]),
                    ExprKind::Call {
                        callee,
                        arguments,
                        argument_names,
                        type_arguments,
                        interface: None,
                        ..
                    } if type_arguments.is_empty() && argument_names.is_empty() => {
                        let ExprKind::Path(path) = &callee.kind else {
                            return None;
                        };
                        (path, arguments.as_slice())
                    }
                    _ => return None,
                };
                let [owner, name] = path.as_slice() else {
                    return None;
                };
                if owner != &key.1 {
                    return None;
                }
                let payload = variants.iter().find(|v| &v.name == name)?.payload.clone();
                if payload.len() != args.len() {
                    return Some(self.fail(
                        Category::Type,
                        10,
                        expr.span,
                        "incorrect number of variant arguments in constant",
                    ));
                }
                let mut values = Vec::new();
                for (ty, arg) in payload.iter().zip(args) {
                    let Some(value) = self.component(ty, arg, module, depth) else {
                        return Some(None);
                    };
                    size += nodes(&value.1);
                    if size > MAX_CONST_ARRAY_ELEMENTS {
                        return Some(self.fail(
                            Category::StaticOperation,
                            6,
                            expr.span,
                            "structural constant exceeds 4096 nodes",
                        ));
                    }
                    values.push(value);
                }
                CVal::Variant(name.clone(), values)
            }
            (
                TypeDefinition::Struct(declared),
                ExprKind::Struct {
                    path,
                    type_arguments,
                    fields,
                },
            ) if path.as_slice() == [key.1.as_str()] && type_arguments.is_empty() => {
                let declared = declared.clone();
                let mut values = Vec::new();
                for field in &declared {
                    let Some(init) = fields.iter().find(|f| f.name == field.name) else {
                        return Some(self.fail(
                            Category::Type,
                            2,
                            expr.span,
                            &format!("missing field '{}' in constant", field.name),
                        ));
                    };
                    let Some(value) = self.component(&field.ty, &init.value, module, depth) else {
                        return Some(None);
                    };
                    size += nodes(&value.1);
                    if size > MAX_CONST_ARRAY_ELEMENTS {
                        return Some(self.fail(
                            Category::StaticOperation,
                            6,
                            expr.span,
                            "structural constant exceeds 4096 nodes",
                        ));
                    }
                    values.push((field.name.clone(), value));
                }
                if declared.len() != fields.len() {
                    return Some(self.fail(
                        Category::Type,
                        2,
                        expr.span,
                        "extra field in constant",
                    ));
                }
                CVal::Record(values)
            }
            _ => return None,
        };
        Some(Some((CTy::Nominal(key.clone()), value)))
    }
}

impl Rewriter<'_, '_> {
    pub(super) fn aggregate_expr(&self, span: Span, key: &Key, value: &CVal) -> ExprKind {
        let mut path = if key.0 == self.module {
            vec![]
        } else {
            key.0.split("::").map(str::to_owned).collect()
        };
        path.push(key.1.clone());
        match value {
            CVal::Variant(name, args) => {
                path.push(name.clone());
                let kind = ExprKind::Path(path);
                if args.is_empty() {
                    return kind;
                }
                ExprKind::Call {
                    callee: Box::new(Expr { span, kind }),
                    arguments: args
                        .iter()
                        .map(|(ty, value)| self.inline_value(span, ty, value))
                        .collect(),
                    type_arguments: vec![],
                    argument_names: vec![],
                    argument_order: vec![],
                    interface: None,
                }
            }
            CVal::Record(values) => ExprKind::Struct {
                path: std::iter::once(memobits_syntax::CONST_RECORD.to_owned())
                    .chain(path)
                    .collect(),
                type_arguments: vec![],
                fields: values
                    .iter()
                    .map(|(name, (ty, value))| FieldInit {
                        span,
                        name: name.clone(),
                        value: self.inline_value(span, ty, value),
                    })
                    .collect(),
            },
            _ => unreachable!("nominal constant shape"),
        }
    }
}
