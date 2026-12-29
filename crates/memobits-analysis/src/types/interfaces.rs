//! Interface-selected receiver calls: qualified interface identity and applicable
//! extension candidate selection.
use super::*;

// Use semantic IDs for nominal and tuple types. Display names alone can
// collide across modules, while tuple labels are scoped aliases.
fn argument_key(ty: &Ty) -> String {
    match ty {
        Ty::Struct(id, n) | Ty::Enum(id, n) => format!("{n}#{id}"),
        Ty::Tuple(id, ..) => format!("tuple#{id}"),
        Ty::List(t) => format!("List<{}>", argument_key(t)),
        Ty::Box(t) => format!("Box<{}>", argument_key(t)),
        Ty::Array(t, n) => format!("array<{},{n}>", argument_key(t)),
        Ty::Function(params, result, mutable, source) => {
            let args = params
                .iter()
                .map(|p| format!("{:?} {}", p.access, argument_key(&p.ty)))
                .collect::<Vec<_>>()
                .join(",");
            format!("fn({args})->{}:{mutable}:{source:?}", argument_key(result))
        }
        Ty::Reference { inner, access, .. } => format!("{access:?} {}", argument_key(inner)),
        _ => name(ty),
    }
}

pub(super) fn applied_interface(base: &str, arguments: impl IntoIterator<Item = Ty>) -> String {
    let args = arguments
        .into_iter()
        .map(|ty| argument_key(&ty))
        .collect::<Vec<_>>();
    if args.is_empty() {
        base.to_owned()
    } else {
        format!("{base}<{}>", args.join(","))
    }
}

impl Checker {
    pub(super) fn projection_key(&mut self, path: &[String], span: Span) -> String {
        let mut path = path.to_vec();
        let mut arguments = vec![];
        if let Some(last) = path.last_mut() {
            if let Some((name, args)) = last.strip_suffix('>').and_then(|s| s.split_once('<')) {
                arguments = args
                    .split(',')
                    .map(|name| {
                        memobits_syntax::TypeArgument::Type(Type {
                            span,
                            path: vec![name.to_owned()],
                            arguments: vec![],
                        })
                    })
                    .collect();
                *last = name.to_owned();
            }
        }
        self.selected_interface_key(&Type {
            span,
            path,
            arguments,
        })
    }
    pub(super) fn selected_interface_key(&mut self, interface: &Type) -> String {
        // A projection can appear in a generic signature written in a
        // different module from the current call.
        let imports = self
            .table
            .module_imports(&self.module)
            .unwrap_or(&self.imports);
        let base = qualified_interface(&self.module, imports, interface);
        applied_interface(
            &base,
            interface.arguments.iter().map(|arg| match arg {
                memobits_syntax::TypeArgument::Type(ty) => self.type_path(ty),
                _ => {
                    self.error(7, interface.span, "an interface requires type arguments");
                    Ty::Error
                }
            }),
        )
    }

    pub(super) fn interface_selected_call(
        &mut self,
        expr: &Expr,
        id: Option<ExprId>,
        callee: &Expr,
        type_arguments: &[memobits_syntax::TypeArgument],
        arguments: &[Expr],
        interface: &Type,
        expected: Option<&Ty>,
    ) -> Ty {
        let interface_key = self.selected_interface_key(interface);
        let ExprKind::Field {
            base,
            name: method_name,
        } = &callee.kind
        else {
            self.error(
                7,
                expr.span,
                "interface selection requires a receiver method call",
            );
            return Ty::Error;
        };
        self.allow_array_value(base);
        let receiver = self.expr(base, None);
        let borrowed = matches!(
            receiver,
            Ty::Reference {
                access: IrAccess::Borrow,
                ..
            }
        );
        let receiver = read_type(receiver);
        let mut matching = self
            .extension_candidates
            .iter()
            .filter(|candidate| {
                candidate.target == receiver
                    && candidate.interface.as_deref() == Some(interface_key.as_str())
                    && candidate.methods.contains_key(method_name)
            })
            .cloned()
            .collect::<Vec<_>>();
        if let Some(evidence) = self.generic_evidence.iter().find(|evidence| {
            evidence.interface == interface_key && evidence.candidate.target == receiver
        }) {
            if evidence.candidate.methods.contains_key(method_name) {
                matching = vec![evidence.candidate.clone()];
            }
        }
        let applicable = matching
            .iter()
            .filter(|candidate| candidate.visible)
            .cloned()
            .collect::<Vec<_>>();
        if applicable.is_empty() && !matching.is_empty() {
            let locations = matching
                .iter()
                .map(|candidate| {
                    format!(
                        "{}:{}..{}",
                        candidate.module, candidate.span.start, candidate.span.end
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            self.error(
                7,
                expr.span,
                format!("matching extension is private or inactive: {locations}"),
            );
            return Ty::Error;
        }
        if applicable.is_empty() {
            self.error(
                7,
                expr.span,
                format!(
                    "no visible extension implements '{}::{}' for {}",
                    interface_key,
                    method_name,
                    name(&receiver)
                ),
            );
            return Ty::Error;
        }
        if applicable.len() > 1 {
            let locations = applicable
                .iter()
                .map(|candidate| {
                    format!(
                        "{}:{}..{}",
                        candidate.module, candidate.span.start, candidate.span.end
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            self.error(
                7,
                expr.span,
                format!("ambiguous extension selection; candidates: {locations}"),
            );
            return Ty::Error;
        }
        let candidate = &applicable[0];
        let (receiver_access, mut parameters, mut result, _method_span, mut function) =
            candidate.methods.get(method_name).cloned().unwrap();
        self.ensure(&receiver, &candidate.target, base.span);
        if receiver_access == Access::Share && !self.check_share_receiver(base, borrowed) {
            return Ty::Error;
        }
        if receiver_access == Access::Owned {
            self.reject_extraction(base, &receiver);
        }
        let generic_method = candidate
            .generic_methods
            .iter()
            .find(|method| method.name == *method_name && !method.generic_parameters.is_empty())
            .cloned();
        if let Some(method) = &generic_method {
            let candidate = candidate.clone();
            let Some((inferred, inferred_result, inferred_function)) = self.generic_method_call(
                expr,
                &candidate,
                method,
                type_arguments,
                arguments,
                expected,
            ) else {
                return Ty::Error;
            };
            parameters = inferred;
            result = inferred_result;
            function = inferred_function;
        } else {
            // Generic inference already checks each argument. Checking a
            // callback twice registers two function IDs for one syntax node,
            // leaving the second without a body during lowering.
            if !type_arguments.is_empty() {
                self.error(
                    7,
                    expr.span,
                    "explicit generic arguments require a generic interface method",
                );
                return Ty::Error;
            }
            if parameters.len() != arguments.len() {
                self.error(
                    10,
                    expr.span,
                    format!(
                        "expected {} method arguments, found {}",
                        parameters.len(),
                        arguments.len()
                    ),
                );
            }
            for (argument, parameter) in arguments.iter().zip(&parameters) {
                self.check_call_argument(argument, Some(parameter), true);
            }
        }
        if let (Some(facts), Some(expression)) = (self.facts.as_mut(), id) {
            let mut function_parameters = vec![FunctionParameter {
                access: ir_access(receiver_access),
                reassignable: false,
                ty: candidate.target.clone(),
            }];
            function_parameters.extend(parameters.clone());
            let signature = match ir_scalar_function(&Ty::Function(
                function_parameters,
                Box::new(result.clone()),
                false,
                None,
            )) {
                Some(IrType::Function(signature)) => signature,
                _ => {
                    self.error(
                        7,
                        expr.span,
                        "selected extension signature is outside the executable type subset",
                    );
                    return Ty::Error;
                }
            };
            facts.selected_calls.push(SelectedCall {
                expression,
                function,
                receiver_access,
                signature,
            });
        }
        result
    }
}

pub(super) fn qualified_interface(
    module: &str,
    imports: &HashMap<String, String>,
    ty: &Type,
) -> String {
    let path = if ty.path.len() == 1 {
        imports
            .get(&ty.path[0])
            .cloned()
            .unwrap_or_else(|| format!("{module}::{}", ty.path[0]))
    } else if let Some(import) = imports.get(&ty.path[0]) {
        format!("{import}::{}", ty.path[1..].join("::"))
    } else {
        ty.path.join("::")
    };
    path.strip_prefix("self::").unwrap_or(&path).to_owned()
}
