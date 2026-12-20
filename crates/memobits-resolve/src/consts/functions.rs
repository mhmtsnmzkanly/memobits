//! Restricted calls during constant folding. The same syntax is retained for
//! ordinary type checking and runtime calls. Never execute guest code here.
use super::*;
use std::rc::Rc;

const ROOT_STEPS: usize = 4096;
const TOTAL_STEPS: usize = 1_048_576;

struct Function {
    params: Vec<(String, CTy)>,
    result: CTy,
    body: Expr,
}

#[derive(Default)]
pub(super) struct Calls {
    functions: BTreeMap<Key, Rc<Function>>,
    frame: HashMap<String, Const>,
    active: Vec<Key>,
    pub(super) steps: usize,
    pub(super) reexports: HashMap<Key, Key>,
    total: usize,
}

fn scalar(ty: &Type) -> Option<CTy> {
    let [name] = ty.path.as_slice() else {
        return None;
    };
    CTy::from_name(name).filter(|t| ty.arguments.is_empty() && (t.is_int() || *t == CTy::Bool))
}

impl Calls {
    pub(super) fn register(
        &mut self,
        module: &str,
        item: &memobits_syntax::Item,
    ) -> Result<(), Diagnostic> {
        let ItemKind::Function {
            constant: true,
            name,
            parameters,
            result,
            generic_parameters,
            bounds,
            return_source,
            default_result,
            body,
            ..
        } = &item.kind
        else {
            return Ok(());
        };
        let invalid = || {
            error(
                Category::StaticOperation,
                5,
                item.span,
                "const fn requires immutable integer or bool parameters, an explicit scalar result and one expression without defaults or generics",
            )
        };
        if !generic_parameters.is_empty()
            || !bounds.is_empty()
            || return_source.is_some()
            || default_result.is_some()
            || !body.statements.is_empty()
        {
            return Err(invalid());
        }
        let mut params = Vec::new();
        for param in parameters {
            if param.mutable
                || param.access != memobits_syntax::Access::Owned
                || param.default.is_some()
            {
                return Err(invalid());
            }
            params.push((param.name.clone(), scalar(&param.ty).ok_or_else(invalid)?));
        }
        let result = result.as_ref().and_then(scalar).ok_or_else(invalid)?;
        let body = body.tail.as_deref().ok_or_else(invalid)?.clone();
        self.functions.insert(
            (module.into(), name.clone()),
            Rc::new(Function {
                params,
                result,
                body,
            }),
        );
        Ok(())
    }

    pub(super) fn running(&self) -> bool {
        !self.active.is_empty()
    }
    pub(super) fn charge(&mut self) -> bool {
        if !self.running() {
            return true;
        }
        self.steps += 1;
        self.total += 1;
        self.steps <= ROOT_STEPS && self.total <= TOTAL_STEPS
    }
    pub(super) fn parameter(&self, name: &str) -> Option<Const> {
        self.frame.get(name).cloned()
    }
    pub(super) fn trace(&self) -> String {
        self.active
            .iter()
            .map(|(module, name)| format!("{module}::{name}"))
            .collect::<Vec<_>>()
            .join(" -> ")
    }
}

impl Folder<'_> {
    fn function_key(&self, module: &str, expr: &Expr) -> Option<Key> {
        let ExprKind::Call {
            callee,
            type_arguments,
            argument_names,
            interface,
            ..
        } = &expr.kind
        else {
            return None;
        };
        if !type_arguments.is_empty() || !argument_names.is_empty() || interface.is_some() {
            return None;
        }
        let ExprKind::Path(path) = &callee.kind else {
            return None;
        };
        let mut key = if let [name] = path.as_slice() {
            let local = (module.to_owned(), name.clone());
            self.imports.get(&local).cloned().unwrap_or(local)
        } else {
            let qualified = self.packages.map_or_else(
                || path.join("::"),
                |packages| crate::expand_package_path(module, path, packages).join("::"),
            );
            (self.split)(&qualified)?
        };
        for _ in 0..MAX_CONST_EXPR_DEPTH {
            if self.calls.functions.contains_key(&key) {
                return Some(key);
            }
            key = self.calls.reexports.get(&key)?.clone();
        }
        None
    }

    // Walk every marked body, including unreachable functions and skipped
    // boolean operands. Check the call graph without expanding call trees.
    pub(super) fn check_functions(&self) -> Result<(), Diagnostic> {
        let mut done = HashMap::new();
        for key in self.calls.functions.keys() {
            self.check_function(key, &mut Vec::new(), &mut done)?;
        }
        Ok(())
    }

    fn check_function(
        &self,
        key: &Key,
        stack: &mut Vec<Key>,
        done: &mut HashMap<Key, usize>,
    ) -> Result<usize, Diagnostic> {
        if let Some(depth) = done.get(key) {
            return Ok(*depth);
        }
        let function = &self.calls.functions[key];
        if stack.contains(key) {
            let chain = stack
                .iter()
                .chain([key])
                .map(|(m, n)| format!("{m}::{n}"))
                .collect::<Vec<_>>()
                .join(" -> ");
            return Err(error(
                Category::StaticOperation,
                4,
                function.body.span,
                format!("const fn cycle: {chain}"),
            ));
        }
        if stack.len() >= MAX_CONST_EXPR_DEPTH {
            return Err(error(
                Category::StaticOperation,
                6,
                function.body.span,
                "const fn dependency depth exceeds 64",
            ));
        }
        stack.push(key.clone());
        let mut depth = 1;
        let mut pending = vec![&function.body];
        while let Some(expr) = pending.pop() {
            match &expr.kind {
                ExprKind::Bool(_) => {}
                ExprKind::Number(n) if !n.is_float() => {}
                ExprKind::Path(path) => {
                    let param = matches!(path.as_slice(), [name] if function.params.iter().any(|(p,_)| p == name));
                    if !param && !numeric_constant(path).is_some_and(|(ty, _)| ty.is_int()) {
                        return Err(error(
                            Category::StaticOperation,
                            5,
                            expr.span,
                            "const fn can read only parameters and integer type constants",
                        ));
                    }
                }
                ExprKind::Unary { operand, .. } => pending.push(operand),
                ExprKind::Binary {
                    left,
                    right,
                    operator,
                } if !matches!(operator.as_str(), ".." | "..=" | "in") => {
                    pending.push(right);
                    pending.push(left);
                }
                ExprKind::Cast { value, target } if scalar(target).is_some_and(|t| t.is_int()) => {
                    pending.push(value)
                }
                ExprKind::Call { arguments, .. } => {
                    let callee = self.function_key(&key.0, expr).ok_or_else(|| {
                        error(
                            Category::StaticOperation,
                            5,
                            expr.span,
                            "const fn can only call another const fn with positional arguments",
                        )
                    })?;
                    depth = depth.max(1 + self.check_function(&callee, stack, done)?);
                    if depth > MAX_CONST_EXPR_DEPTH {
                        return Err(error(
                            Category::StaticOperation,
                            6,
                            expr.span,
                            "const fn dependency depth exceeds 64",
                        ));
                    }
                    pending.extend(arguments.iter().rev());
                }
                _ => {
                    return Err(error(
                        Category::StaticOperation,
                        5,
                        expr.span,
                        "const fn requires a scalar expression using integer or bool operations",
                    ))
                }
            }
        }
        stack.pop();
        done.insert(key.clone(), depth);
        Ok(depth)
    }

    pub(super) fn evaluate_call(
        &mut self,
        expr: &Expr,
        module: &str,
        depth: usize,
    ) -> Option<Const> {
        let Some(key) = self.function_key(module, expr) else {
            return self.not_constant(expr.span, "a call");
        };
        let function = Rc::clone(&self.calls.functions[&key]);
        let ExprKind::Call { arguments, .. } = &expr.kind else {
            unreachable!()
        };
        if arguments.len() != function.params.len() {
            return self.fail(
                Category::Type,
                10,
                expr.span,
                &format!(
                    "const fn '{}' expects {} arguments",
                    key.1,
                    function.params.len()
                ),
            );
        }
        let mut frame = HashMap::new();
        for (arg, (name, ty)) in arguments.iter().zip(&function.params) {
            let value = self.eval(arg, Some(ty), module, depth)?;
            if &value.0 != ty {
                return self.mismatch(arg.span, ty, &value.0);
            }
            frame.insert(name.clone(), value);
        }
        let outer = std::mem::replace(&mut self.calls.frame, frame);
        self.calls.active.push(key.clone());
        let value = self.eval(&function.body, Some(&function.result), &key.0, depth);
        self.calls.active.pop();
        self.calls.frame = outer;
        let value = value?;
        if value.0 != function.result {
            return self.mismatch(function.body.span, &function.result, &value.0);
        }
        Some(value)
    }
}
