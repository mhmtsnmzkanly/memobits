//! Generic functions: inference of type and const arguments from call
//! arguments (or an expected function type), per-bound evidence selection and
//! the specialization request shared by calls and function values.
use super::*;
use memobits_syntax::templates::TemplateId;
use memobits_syntax::TypeArgument;

/// The declared type and const parameter names of a generic function.
pub(super) struct ParameterSet {
    types: HashSet<String>,
    consts: HashSet<String>,
}

/// The outcome of inferring one call of a generic function or method.
pub(super) struct InferredCall {
    pub(super) bindings: Bindings,
    pub(super) parameter_types: Vec<FunctionParameter>,
    pub(super) result: Ty,
    pub(super) evidence: Vec<GenericEvidence>,
    pub(super) diverges: bool,
}

/// The type and const arguments known so far.
#[derive(Clone, Default)]
pub(super) struct Bindings {
    types: HashMap<String, Ty>,
    consts: HashMap<String, u32>,
}

pub(super) fn parameter_set(template: &GenericFunctionTemplate) -> ParameterSet {
    let mut set = ParameterSet {
        types: HashSet::new(),
        consts: HashSet::new(),
    };
    for parameter in &template.generic_parameters {
        match parameter.kind {
            GenericParameterKind::Type => set.types.insert(parameter.name.clone()),
            GenericParameterKind::Const(_) => set.consts.insert(parameter.name.clone()),
        };
    }
    set
}

/// Structural validity of a generic function declaration: the only checks that
/// do not depend on a concrete specialization.
pub(super) fn validate_template(template: &GenericFunctionTemplate) -> Result<(), String> {
    let set = parameter_set(template);
    let mut seen = HashSet::new();
    for parameter in &template.generic_parameters {
        if !seen.insert(parameter.name.as_str()) {
            return Err(format!(
                "generic parameter '{}' is declared more than once",
                parameter.name
            ));
        }
        if let GenericParameterKind::Const(ty) = &parameter.kind {
            if ty.path != ["u32"] || !ty.arguments.is_empty() {
                return Err(format!(
                    "const parameter '{}' must have type u32",
                    parameter.name
                ));
            }
        }
    }
    for bound in &template.bounds {
        let root = bound.parameter.split("::").next().unwrap_or("");
        let projection_parts = bound.parameter.split("::").count();
        if !set.types.contains(root) {
            return Err(format!(
                "bound '{}: ...' names '{}', which is not a type parameter of '{}'",
                bound.parameter, root, template.name
            ));
        }
        if projection_parts > 1 && (projection_parts < 3 || projection_parts % 2 == 0) {
            return Err(format!(
                "bound '{}' must name an associated type projection with explicit `Interface::Name` pairs",
                bound.parameter
            ));
        }
    }
    for bound in &template.bounds {
        let parts: Vec<_> = bound.parameter.split("::").collect();
        let mut cursor = 1;
        while cursor + 1 < parts.len() {
            let prefix = parts[..cursor].join("::");
            let interface = parts[cursor];
            let has_prefix_bound = template.bounds.iter().any(|candidate| {
                candidate.parameter == prefix
                    && candidate
                        .interface
                        .path
                        .last()
                        .is_some_and(|name| name == interface)
            });
            if !has_prefix_bound {
                return Err(format!(
                    "bound '{}: ...' requires the preceding bound '{}: {}'",
                    bound.parameter, prefix, interface
                ));
            }
            cursor += 2;
        }
    }
    Ok(())
}

fn names_in(ty: &Type, out: &mut Vec<String>) {
    if let Some(first) = ty.path.first() {
        if !first.starts_with('\0') {
            out.push(first.clone());
        }
    }
    for argument in &ty.arguments {
        match argument {
            TypeArgument::Type(ty) => names_in(ty, out),
            TypeArgument::TupleField { ty, .. } => names_in(ty, out),
            TypeArgument::Reference { referent, .. } => names_in(referent, out),
            TypeArgument::Const(name) => out.push(name.clone()),
            TypeArgument::Integer(_) => {}
        }
    }
}

fn mentions_parameters(ty: &Type, set: &ParameterSet) -> bool {
    let mut names = Vec::new();
    names_in(ty, &mut names);
    names
        .iter()
        .any(|name| set.types.contains(name) || set.consts.contains(name))
}

fn has_unbound(ty: &Type, set: &ParameterSet, bindings: &Bindings) -> bool {
    let mut names = Vec::new();
    names_in(ty, &mut names);
    names.iter().any(|name| {
        (set.types.contains(name) && !bindings.types.contains_key(name))
            || (set.consts.contains(name) && !bindings.consts.contains_key(name))
    })
}

fn has_projection(ty: &Type, set: &ParameterSet) -> bool {
    (ty.path.len() >= 2 && set.types.contains(&ty.path[0]))
        || ty.arguments.iter().any(|argument| match argument {
            TypeArgument::Type(ty) => has_projection(ty, set),
            TypeArgument::TupleField { ty, .. } => has_projection(ty, set),
            TypeArgument::Reference { referent, .. } => has_projection(referent, set),
            _ => false,
        })
}

fn strip_reference(ty: &Ty) -> &Ty {
    match ty {
        Ty::Reference { inner, .. } => inner,
        other => other,
    }
}

fn is_function_literal(expr: &Expr) -> bool {
    matches!(expr.kind, ExprKind::Function(_))
}

impl Checker {
    fn bind_const(
        &self,
        name: &str,
        value: u32,
        set: &ParameterSet,
        bindings: &mut Bindings,
    ) -> bool {
        if !set.consts.contains(name) {
            return true;
        }
        match bindings.consts.get(name) {
            Some(previous) => *previous == value,
            None => {
                bindings.consts.insert(name.to_owned(), value);
                true
            }
        }
    }

    fn unify_argument(
        &self,
        module: &str,
        pattern: &TypeArgument,
        actual: &ResolvedArgument,
        set: &ParameterSet,
        bindings: &mut Bindings,
    ) -> bool {
        match (pattern, actual) {
            (TypeArgument::Type(ty), ResolvedArgument::Type(actual)) => {
                self.unify(module, ty, actual, set, bindings)
            }
            (TypeArgument::Type(ty), ResolvedArgument::Integer(value))
                if ty.path.len() == 1 && ty.arguments.is_empty() =>
            {
                self.bind_const(&ty.path[0], *value, set, bindings)
            }
            (TypeArgument::Const(name), ResolvedArgument::Integer(value)) => {
                self.bind_const(name, *value, set, bindings)
            }
            (TypeArgument::Integer(_), ResolvedArgument::Integer(_)) => true,
            _ => false,
        }
    }

    /// Matches a written parameter type against a concrete type, binding the
    /// declared type and const parameters it mentions. A type that mentions
    /// none is checked later against the specialized signature; associated
    /// projections are resolved from evidence and also left to that check.
    pub(super) fn unify(
        &self,
        module: &str,
        pattern: &Type,
        actual: &Ty,
        set: &ParameterSet,
        bindings: &mut Bindings,
    ) -> bool {
        if matches!(actual, Ty::Error | Ty::Never) || !mentions_parameters(pattern, set) {
            return true;
        }
        if pattern.path.len() >= 2 && set.types.contains(&pattern.path[0]) {
            return true;
        }
        if pattern.path.len() == 1 && pattern.arguments.is_empty() {
            if set.types.contains(&pattern.path[0]) {
                return infer_direct_type_parameter(
                    &set.types,
                    pattern,
                    actual,
                    &mut bindings.types,
                )
                .is_ok();
            }
            return true;
        }
        if pattern.path.first().is_some_and(|part| part == "\0fn") {
            let Ty::Function(parameters, result, _, _) = actual else {
                return false;
            };
            let Some((TypeArgument::Type(written_result), written)) =
                pattern.arguments.split_last()
            else {
                return false;
            };
            if written.len() != parameters.len() {
                return false;
            }
            for (written, parameter) in written.iter().zip(parameters) {
                let (access, ty) = match written {
                    TypeArgument::Type(ty) => (IrAccess::Owned, ty),
                    TypeArgument::Reference {
                        access, referent, ..
                    } => (ir_access(*access), referent),
                    _ => return false,
                };
                if access != parameter.access
                    || !self.unify(module, ty, &parameter.ty, set, bindings)
                {
                    return false;
                }
            }
            return self.unify(module, written_result, result, set, bindings);
        }
        if pattern.path.as_slice() == ["\0tuple"] {
            let Ty::Tuple(id, _, _) = actual else {
                return false;
            };
            let info = self.table.info(*id);
            if info.fields.len() != pattern.arguments.len() {
                return false;
            }
            for (written, field) in pattern.arguments.iter().zip(&info.fields) {
                let ty = match written {
                    TypeArgument::Type(ty) => ty,
                    TypeArgument::TupleField { ty, .. } => ty.as_ref(),
                    _ => return false,
                };
                if !self.unify(module, ty, &field.ty, set, bindings) {
                    return false;
                }
            }
            return true;
        }
        if let Some(inclusive) = self.table.builtin_range_kind(module, pattern) {
            let (Ty::Struct(id, _), [argument]) = (actual, pattern.arguments.as_slice()) else {
                return false;
            };
            let Some((element, found)) = self.table.range(*id) else {
                return false;
            };
            return found == inclusive
                && self.unify_argument(
                    module,
                    argument,
                    &ResolvedArgument::Type(element),
                    set,
                    bindings,
                );
        }
        if let Some(template) = registry::lookup_type(pattern) {
            match (template.id, actual) {
                (TemplateId::Array, Ty::Array(element, length)) => {
                    let [first, second] = pattern.arguments.as_slice() else {
                        return false;
                    };
                    return self.unify_argument(
                        module,
                        first,
                        &ResolvedArgument::Type(element.as_ref().clone()),
                        set,
                        bindings,
                    ) && self.unify_argument(
                        module,
                        second,
                        &ResolvedArgument::Integer(*length),
                        set,
                        bindings,
                    );
                }
                (TemplateId::List, Ty::List(element)) => {
                    let [first] = pattern.arguments.as_slice() else {
                        return false;
                    };
                    return self.unify_argument(
                        module,
                        first,
                        &ResolvedArgument::Type(element.as_ref().clone()),
                        set,
                        bindings,
                    );
                }
                (TemplateId::Option | TemplateId::Result, Ty::Enum(id, _)) => {
                    let Some((found, arguments)) = self.table.template_arguments(*id) else {
                        return false;
                    };
                    if found != template.id || arguments.len() != pattern.arguments.len() {
                        return false;
                    }
                    return pattern
                        .arguments
                        .iter()
                        .zip(&arguments)
                        .all(|(written, actual)| {
                            self.unify_argument(module, written, actual, set, bindings)
                        });
                }
                _ => return false,
            }
        }
        // A generic nominal type, `Wrap<T, N>`.
        let (Ty::Struct(id, _) | Ty::Enum(id, _)) = actual else {
            return false;
        };
        let (Some(key), Some(origin), Some(arguments)) = (
            self.table.generic_definition_key(module, pattern),
            self.table.generic_origin(*id),
            self.table.generic_arguments(*id),
        ) else {
            return false;
        };
        if key != origin || arguments.len() != pattern.arguments.len() {
            return false;
        }
        pattern
            .arguments
            .iter()
            .zip(&arguments)
            .all(|(written, actual)| self.unify_argument(module, written, actual, set, bindings))
    }

    /// Resolves a type written in the template's module under the given
    /// arguments and evidence.
    fn resolve_declared(
        &mut self,
        template: &GenericFunctionTemplate,
        ty: &Type,
        bindings: &Bindings,
        evidence: &[GenericEvidence],
    ) -> Ty {
        let types = std::mem::replace(&mut self.generic_types, bindings.types.clone());
        let consts = std::mem::replace(&mut self.generic_consts, bindings.consts.clone());
        let held = std::mem::replace(&mut self.generic_evidence, evidence.to_vec());
        let module = std::mem::replace(&mut self.module, template.module.clone());
        let resolved = self.type_path(ty);
        self.module = module;
        self.generic_evidence = held;
        self.generic_consts = consts;
        self.generic_types = types;
        resolved
    }

    /// Resolves a parameter type that may still mention unbound parameters: a
    /// function type keeps `Ty::Error` for an unbound result (the closure's own
    /// result then decides it).
    fn resolve_partial(
        &mut self,
        template: &GenericFunctionTemplate,
        ty: &Type,
        set: &ParameterSet,
        bindings: &Bindings,
        evidence: &[GenericEvidence],
    ) -> Option<Ty> {
        if !has_unbound(ty, set, bindings) {
            return Some(self.resolve_declared(template, ty, bindings, evidence));
        }
        if ty.path.first().is_none_or(|part| part != "\0fn") {
            return None;
        }
        let (TypeArgument::Type(result), written) = ty.arguments.split_last()? else {
            return None;
        };
        let mut parameters = Vec::new();
        for parameter in written {
            let (access, ty) = match parameter {
                TypeArgument::Type(ty) => (IrAccess::Owned, ty),
                TypeArgument::Reference {
                    access, referent, ..
                } => (ir_access(*access), referent),
                _ => return None,
            };
            let resolved = self
                .resolve_partial(template, ty, set, bindings, evidence)
                .unwrap_or(Ty::Error);
            parameters.push(FunctionParameter {
                access,
                reassignable: false,
                ty: resolved,
            });
        }
        let result = self
            .resolve_partial(template, result, set, bindings, evidence)
            .unwrap_or(Ty::Error);
        Some(Ty::Function(
            parameters,
            Box::new(result),
            ty.path.len() > 1,
            None,
        ))
    }

    /// Selects the evidence of every bound whose parameter is bound and not yet
    /// selected: the evidence forwarded by the enclosing generic function, else
    /// the one visible implementation. Returns false after reporting an error.
    fn bound_key(
        &mut self,
        template: &GenericFunctionTemplate,
        index: usize,
        bindings: &Bindings,
        selected: &[GenericEvidence],
    ) -> String {
        let base = &template.bound_interfaces[index];
        let args = &template.bounds[index].interface.arguments;
        interfaces::applied_interface(
            base,
            args.iter().map(|arg| match arg {
                TypeArgument::Type(ty)
                    if ty.path.len() == 1
                        && ty.arguments.is_empty()
                        && bindings.types.contains_key(&ty.path[0]) =>
                {
                    bindings.types[&ty.path[0]].clone()
                }
                TypeArgument::Type(ty) => self.resolve_declared(template, ty, bindings, selected),
                _ => Ty::Error,
            }),
        )
    }

    fn select_evidence(
        &mut self,
        template: &GenericFunctionTemplate,
        bindings: &Bindings,
        selected: &mut Vec<GenericEvidence>,
        span: Span,
    ) -> bool {
        let mut order: Vec<_> = (0..template.bounds.len()).collect();
        // Resolve base-parameter evidence before bounds on its associated
        // types, independent of the order written in the where clause.
        let set = parameter_set(template);
        order.sort_by_key(|index| {
            let bound = &template.bounds[*index];
            (
                has_projection(&bound.interface, &set),
                bound.parameter.matches("::").count(),
            )
        });
        for index in order {
            let bound = &template.bounds[index];
            if !bound.interface.arguments.is_empty()
                && has_unbound(&bound.interface, &set, bindings)
            {
                continue;
            }
            let interface = &self.bound_key(template, index, bindings, selected);
            if selected
                .iter()
                .any(|found| found.parameter == bound.parameter && found.interface == *interface)
            {
                continue;
            }
            let parts: Vec<_> = bound.parameter.split("::").map(str::to_owned).collect();
            let Some(root) = parts.first() else {
                continue;
            };
            let Some(target) = (if parts.len() == 1 {
                bindings.types.get(root).cloned()
            } else {
                let mut evidence = self.generic_evidence.clone();
                for candidate in selected.iter() {
                    if !evidence.iter().any(|existing| {
                        existing.interface == candidate.interface
                            && existing.candidate.target == candidate.candidate.target
                    }) {
                        evidence.push(candidate.clone());
                    }
                }
                let held = std::mem::replace(&mut self.generic_evidence, evidence);
                let target = self.associated_projection(&Type {
                    span: bound.span,
                    path: parts,
                    arguments: Vec::new(),
                });
                self.generic_evidence = held;
                (target != Ty::Error).then_some(target)
            }) else {
                continue;
            };
            let forwarded = self
                .generic_evidence
                .iter()
                .find(|evidence| {
                    evidence.interface == *interface && evidence.candidate.target == target
                })
                .map(|evidence| evidence.candidate.clone());
            let candidate = if let Some(candidate) = forwarded {
                candidate
            } else {
                let matching = self
                    .extension_candidates
                    .iter()
                    .filter(|candidate| {
                        candidate.visible
                            && candidate.target == target
                            && candidate.interface.as_deref() == Some(interface.as_str())
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                if matching.is_empty() {
                    self.error(
                        7,
                        span,
                        format!(
                            "no visible implementation of '{interface}' for {} satisfies generic bound '{}: {interface}' of '{}'",
                            name(&target),
                            bound.parameter,
                            template.name
                        ),
                    );
                    return false;
                }
                if matching.len() > 1 {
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
                        span,
                        format!(
                            "ambiguous generic evidence for bound '{}: {interface}'; candidates: {locations}",
                            bound.parameter
                        ),
                    );
                    return false;
                }
                matching[0].clone()
            };
            selected.push(GenericEvidence {
                parameter: bound.parameter.clone(),
                interface: interface.clone(),
                candidate,
            });
        }
        true
    }

    /// Builds the specialization for fully known arguments and registers it
    /// (or finds the existing one with the same key).
    #[allow(clippy::too_many_arguments)]
    fn register_specialization(
        &mut self,
        template: &GenericFunctionTemplate,
        bindings: &Bindings,
        evidence: Vec<GenericEvidence>,
        parameter_types: Vec<FunctionParameter>,
        result: Ty,
        span: Span,
    ) -> Option<(FunctionId, Ty)> {
        let function_ty = Ty::Function(parameter_types, Box::new(result), false, None);
        let Some(IrType::Function(signature)) = super::ir_scalar_function(&function_ty) else {
            self.error(
                7,
                span,
                "generic specialization has a type outside the executable function subset",
            );
            return None;
        };
        let evidence_key = evidence
            .iter()
            .map(|evidence| format!("{}:{:?}", evidence.parameter, evidence.candidate.identity))
            .collect::<Vec<_>>()
            .join(",");
        let mut types = bindings
            .types
            .iter()
            .map(|(name, ty)| format!("{name}={ty:?}"))
            .collect::<Vec<_>>();
        types.sort();
        let mut consts = bindings
            .consts
            .iter()
            .map(|(name, value)| format!("{name}={value}"))
            .collect::<Vec<_>>();
        consts.sort();
        let key = format!(
            "{}::{}@{}..{}<{function_ty:?}>[{evidence_key}]{{{}|{}}}",
            template.module,
            template.name,
            template.span.start,
            template.span.end,
            types.join(","),
            consts.join(",")
        );
        let registry = self
            .specialization_registry
            .as_ref()
            .expect("generic specialization registry is present")
            .clone();
        let mut registry = registry.borrow_mut();
        let id = if let Some(id) = registry.by_key.get(&key).copied() {
            id
        } else {
            let id = FunctionId(registry.next_id);
            registry.next_id += 1;
            registry.by_key.insert(key.clone(), id);
            registry.requests.push(GenericSpecialization {
                template: template.clone(),
                substitution: bindings.types.clone(),
                const_substitution: bindings.consts.clone(),
                evidence,
                signature,
                id,
                key,
            });
            id
        };
        Some((id, function_ty))
    }

    /// Reports the parameters no argument fixed.
    fn report_uninferred(
        &mut self,
        template: &GenericFunctionTemplate,
        bindings: &Bindings,
        span: Span,
        how: &str,
    ) -> bool {
        for parameter in &template.generic_parameters {
            let known = match parameter.kind {
                GenericParameterKind::Type => bindings.types.contains_key(&parameter.name),
                GenericParameterKind::Const(_) => bindings.consts.contains_key(&parameter.name),
            };
            if !known && how == "from a diverging argument" {
                self.error(
                    2,
                    span,
                    format!(
                        "cannot infer the generic function type from a diverging argument without an expected result type (type argument '{}' of '{}')",
                        parameter.name, template.name
                    ),
                );
                return false;
            }
            if !known {
                self.error(
                    2,
                    span,
                    format!(
                        "cannot infer {} argument '{}' of generic function '{}' {how}",
                        match parameter.kind {
                            GenericParameterKind::Type => "the type",
                            GenericParameterKind::Const(_) => "the const",
                        },
                        parameter.name,
                        template.name
                    ),
                );
                return false;
            }
        }
        true
    }

    fn finish_specialization(
        &mut self,
        template: &GenericFunctionTemplate,
        set: &ParameterSet,
        bindings: &Bindings,
        mut selected: Vec<GenericEvidence>,
        span: Span,
    ) -> Option<(Vec<FunctionParameter>, Ty, Vec<GenericEvidence>)> {
        let _ = set;
        if !self.select_evidence(template, bindings, &mut selected, span) {
            return None;
        }
        // Evidence in bound order, so the key does not depend on discovery
        // order. Evidence the receiver type of a method brought comes first.
        let keys: Vec<_> = (0..template.bounds.len())
            .map(|index| self.bound_key(template, index, bindings, &selected))
            .collect();
        let own = |found: &GenericEvidence| {
            template.bounds.iter().enumerate().any(|(index, bound)| {
                found.parameter == bound.parameter && found.interface == keys[index]
            })
        };
        let mut ordered = selected
            .iter()
            .filter(|found| !own(found))
            .cloned()
            .collect::<Vec<_>>();
        ordered.extend(
            template
                .bounds
                .iter()
                .enumerate()
                .filter_map(|(index, bound)| {
                    selected
                        .iter()
                        .find(|found| {
                            found.parameter == bound.parameter && found.interface == keys[index]
                        })
                        .cloned()
                }),
        );
        let mut parameter_types = Vec::new();
        for parameter in &template.parameters {
            let ty = self.resolve_declared(template, &parameter.ty, bindings, &ordered);
            parameter_types.push(FunctionParameter {
                access: ir_access(parameter.access),
                reassignable: false,
                ty,
            });
        }
        let result = template
            .result
            .as_ref()
            .map(|result| self.resolve_declared(template, result, bindings, &ordered))
            .unwrap_or(UNIT);
        if result == Ty::Error || parameter_types.iter().any(|p| p.ty == Ty::Error) {
            return None;
        }
        Some((parameter_types, result, ordered))
    }

    /// A bare path naming a generic function (not shadowed by a local).
    fn is_generic_function_value(&self, expr: &Expr) -> bool {
        match &expr.kind {
            ExprKind::Path(path) => {
                (path.len() > 1
                    || (self.lookup(&path[0]).is_none() && !self.functions.contains_key(&path[0])))
                    && self.generic_template_for(path).is_some()
            }
            _ => false,
        }
    }

    pub(super) fn generic_template_for(&self, path: &[String]) -> Option<GenericFunctionTemplate> {
        if path.len() == 1 {
            self.generic_functions.get(&path[0]).cloned()
        } else {
            let expanded = self.qualified_function_path(path);
            self.generic_functions
                .get(expanded.strip_prefix("self::").unwrap_or(&expanded))
                .cloned()
        }
    }

    /// A call of a generic function: every type and const argument is inferred
    /// from the arguments (in written order, function literals last) and from
    /// the expected result, the evidence of each bound is selected, and the
    /// specialization for the arguments and evidence is requested.
    pub(super) fn generic_identity_call(
        &mut self,
        expr: &Expr,
        callee: &Expr,
        type_arguments: &[TypeArgument],
        arguments: &[Expr],
        expected: Option<&Ty>,
        owner: Option<u32>,
    ) -> Ty {
        let ExprKind::Path(path) = &callee.kind else {
            unreachable!("guarded generic function path")
        };
        let Some(template) = self.generic_template_for(path) else {
            return Ty::Error;
        };
        // Defaults on an alias use the already resolved arguments of its
        // nominal target. Re-resolving written arguments here would use
        // the construction site instead of the alias declaration scope.
        let mut bindings = Bindings::default();
        if template
            .name
            .starts_with(memobits_resolve::FIELD_DEFAULT_PREFIX)
        {
            if let Some(args) = owner.and_then(|id| self.table.generic_arguments(id)) {
                for (param, arg) in template.generic_parameters.iter().zip(args) {
                    match arg {
                        ResolvedArgument::Type(ty) => {
                            bindings.types.insert(param.name.clone(), ty);
                        }
                        ResolvedArgument::Integer(n) => {
                            bindings.consts.insert(param.name.clone(), n);
                        }
                    }
                }
            }
        }
        let Some(base) =
            self.explicit_call_bindings(&template, bindings, type_arguments, expr.span)
        else {
            for argument in arguments {
                self.expr(argument, None);
            }
            return Ty::Error;
        };
        let Some(call) = self.infer_call(expr, &template, base, Vec::new(), arguments, expected)
        else {
            return Ty::Error;
        };
        let InferredCall {
            bindings,
            parameter_types,
            result,
            evidence,
            diverges,
        } = call;
        let Some((specialization_id, function_ty)) = self.register_specialization(
            &template,
            &bindings,
            evidence,
            parameter_types,
            result.clone(),
            expr.span,
        ) else {
            return Ty::Error;
        };
        self.generic_path_targets.insert(
            callee as *const Expr as usize,
            (specialization_id, function_ty),
        );
        self.expr(callee, None);
        if diverges {
            Ty::Never
        } else {
            result
        }
    }

    /// Resolve explicit generic arguments in the caller's type/const scope.
    /// Inferred calls pass an empty slice and start with the supplied base.
    fn explicit_call_bindings(
        &mut self,
        template: &GenericFunctionTemplate,
        mut bindings: Bindings,
        arguments: &[TypeArgument],
        span: Span,
    ) -> Option<Bindings> {
        if arguments.is_empty() {
            return Some(bindings);
        }
        if arguments.len() != template.generic_parameters.len() {
            self.error(
                7,
                span,
                format!(
                    "generic function '{}' expects {} explicit generic arguments, found {}",
                    template.name,
                    template.generic_parameters.len(),
                    arguments.len()
                ),
            );
            return None;
        }
        for (parameter, argument) in template.generic_parameters.iter().zip(arguments) {
            match (&parameter.kind, argument) {
                (GenericParameterKind::Type, TypeArgument::Type(ty)) => {
                    bindings
                        .types
                        .insert(parameter.name.clone(), self.type_path(ty));
                }
                (GenericParameterKind::Type, _) => {
                    self.error(
                        7,
                        span,
                        format!(
                            "explicit argument for type parameter '{}' must be a type",
                            parameter.name
                        ),
                    );
                    return None;
                }
                (GenericParameterKind::Const(_), TypeArgument::Integer(value)) => {
                    let Some(value) = value.raw.parse::<u32>().ok() else {
                        self.error(
                            7,
                            value.span,
                            format!(
                                "explicit const argument for '{}' must fit in u32",
                                parameter.name
                            ),
                        );
                        return None;
                    };
                    bindings.consts.insert(parameter.name.clone(), value);
                }
                (GenericParameterKind::Const(_), TypeArgument::Const(name)) => {
                    let Some(value) = self.generic_consts.get(name).copied() else {
                        self.error(7, span, format!("unknown const generic argument '{name}'"));
                        return None;
                    };
                    bindings.consts.insert(parameter.name.clone(), value);
                }
                (GenericParameterKind::Const(_), TypeArgument::Type(ty))
                    if ty.path.len() == 1 && ty.arguments.is_empty() =>
                {
                    let Some(value) = self.generic_consts.get(&ty.path[0]).copied() else {
                        self.error(
                            7,
                            ty.span,
                            format!("unknown const generic argument '{}'", ty.path[0]),
                        );
                        return None;
                    };
                    bindings.consts.insert(parameter.name.clone(), value);
                }
                (GenericParameterKind::Const(_), _) => {
                    self.error(
                        7,
                        span,
                        format!("explicit argument for const parameter '{}' must be an integer or const parameter", parameter.name),
                    );
                    return None;
                }
            }
        }
        Some(bindings)
    }

    /// Infers every type and const argument of a call of `template` from its
    /// arguments and the expected result, starting from the arguments already
    /// known in `base` (the receiver type's own, for a method), and selects the
    /// evidence of every bound. Arguments are checked here.
    pub(super) fn infer_call(
        &mut self,
        expr: &Expr,
        template: &GenericFunctionTemplate,
        base: Bindings,
        base_evidence: Vec<GenericEvidence>,
        arguments: &[Expr],
        expected: Option<&Ty>,
    ) -> Option<InferredCall> {
        let template = template.clone();
        let fail = |this: &mut Self, arguments: &[Expr]| {
            for argument in arguments {
                this.expr(argument, None);
            }
            None
        };
        if let Err(message) = validate_template(&template) {
            self.error(
                7,
                template.span,
                format!(
                    "generic function '{}::{}' is invalid: {message}",
                    template.module, template.name
                ),
            );
            return fail(self, arguments);
        }
        if arguments.len() != template.parameters.len() {
            self.error(
                10,
                expr.span,
                format!(
                    "expected {} arguments, found {}",
                    template.parameters.len(),
                    arguments.len()
                ),
            );
            return fail(self, arguments);
        }
        let set = parameter_set(&template);
        let mut bindings = base;
        let mut selected: Vec<GenericEvidence> = base_evidence;
        let mut actuals: Vec<Option<(Ty, bool)>> = vec![None; arguments.len()];
        let mut diverges = false;
        let mut failed = false;
        // What the expected result suggests for parameters the arguments may
        // leave to a literal (`let x: u32 = fold(xs, 0, ...)`).
        let mut hints = Bindings::default();
        if let (Some(result), Some(expected)) = (&template.result, expected) {
            let _ = self.unify(&template.module, result, expected, &set, &mut hints);
        }
        // Pass 1 handles ordinary arguments in written order; pass 2 the ones
        // that wait for earlier arguments (projections, function literals).
        for pass in 0..2 {
            for (index, argument) in arguments.iter().enumerate() {
                if actuals[index].is_some() {
                    continue;
                }
                let parameter = &template.parameters[index];
                let unbound = has_unbound(&parameter.ty, &set, &bindings);
                let generic_value = self.is_generic_function_value(argument);
                let literal = is_function_literal(argument) || generic_value;
                let waits = literal || (unbound && has_projection(&parameter.ty, &set));
                if pass == 0 && waits {
                    continue;
                }
                if pass == 1 && waits && unbound && !literal {
                    // Still unresolved after every plain argument.
                    self.error(
                        2,
                        argument.span,
                        format!(
                            "cannot infer the type of this argument of generic function '{}'; its parameter type depends on an associated type of an unfixed type parameter",
                            template.name
                        ),
                    );
                    failed = true;
                    continue;
                }
                if !self.select_evidence(&template, &bindings, &mut selected, expr.span) {
                    return None;
                }
                let access = ir_access(parameter.access);
                let hint = (parameter.ty.path.len() == 1 && parameter.ty.arguments.is_empty())
                    .then(|| hints.types.get(&parameter.ty.path[0]).cloned())
                    .flatten();
                let mut partial =
                    self.resolve_partial(&template, &parameter.ty, &set, &bindings, &selected);
                // An expected result such as fn(i32) -> i32 can fix the
                // input of a callback declared fn(T) -> T. Only retry when
                // inference would otherwise reject the missing input. Keep
                // evidence-dependent projections on the ordinary path.
                if literal
                    && unbound
                    && matches!(&partial, Some(Ty::Function(params, ..))
                        if params.iter().any(|p| p.ty == Ty::Error))
                    && !has_projection(&parameter.ty, &set)
                {
                    if let (Some(result), Some(expected)) = (&template.result, expected) {
                        // Unify in isolation. A conflicting or partially
                        // matched result must not commit new bindings.
                        let mut contextual = bindings.clone();
                        if self.unify(&template.module, result, expected, &set, &mut contextual) {
                            partial = self.resolve_partial(
                                &template,
                                &parameter.ty,
                                &set,
                                &contextual,
                                &selected,
                            );
                        }
                    }
                }
                let (actual, unknown) = match partial {
                    Some(ty) if !unbound || literal => {
                        if literal {
                            if let Ty::Function(params, _, _, _) = &ty {
                                let describe = if generic_value {
                                    "generic function value"
                                } else {
                                    "function literal"
                                };
                                if params.iter().any(|p| p.ty == Ty::Error) {
                                    self.error(
                                        2,
                                        argument.span,
                                        format!("cannot infer the parameter types of this {describe}: the generic parameters of its function type are not fixed by the other arguments"),
                                    );
                                    failed = true;
                                    actuals[index] = Some((Ty::Error, true));
                                    continue;
                                }
                            }
                        }
                        let param = FunctionParameter {
                            access,
                            ty,
                            reassignable: false,
                        };
                        let value_hint = if generic_value {
                            Some(param.ty.clone())
                        } else {
                            hint.clone()
                        };
                        let actual = self.check_call_argument_mode(
                            argument,
                            Some(&param),
                            true,
                            unbound,
                            value_hint.as_ref(),
                        );
                        (actual, unbound)
                    }
                    other => {
                        let ty = other.unwrap_or(Ty::Error);
                        let param = FunctionParameter {
                            access,
                            ty,
                            reassignable: false,
                        };
                        let value_hint = if generic_value {
                            Some(param.ty.clone())
                        } else {
                            hint.clone()
                        };
                        let actual = self.check_call_argument_mode(
                            argument,
                            Some(&param),
                            true,
                            true,
                            value_hint.as_ref(),
                        );
                        (actual, true)
                    }
                };
                diverges |= actual == Ty::Never;
                if actual == Ty::Error {
                    failed = true;
                }
                if unknown
                    && !self.unify(
                        &template.module,
                        &parameter.ty,
                        strip_reference(&actual),
                        &set,
                        &mut bindings,
                    )
                {
                    self.error(
                        2,
                        argument.span,
                        format!(
                            "cannot infer a consistent type for the generic parameter of '{}': found {}",
                            template.name,
                            name(&actual)
                        ),
                    );
                    failed = true;
                }
                actuals[index] = Some((actual, unknown));
            }
        }
        if failed {
            return None;
        }
        if let (Some(result), Some(expected)) = (&template.result, expected) {
            if !matches!(expected, Ty::Error | Ty::Never)
                && !self.unify(&template.module, result, expected, &set, &mut bindings)
            {
                // The result check below reports the mismatch.
            }
        }
        let how = if diverges {
            "from a diverging argument"
        } else {
            "from its arguments"
        };
        if !self.report_uninferred(&template, &bindings, expr.span, how) {
            return None;
        }
        let (parameter_types, result, evidence) =
            self.finish_specialization(&template, &set, &bindings, selected, expr.span)?;
        for (index, argument) in arguments.iter().enumerate() {
            let Some((actual, true)) = &actuals[index] else {
                continue;
            };
            let parameter = &parameter_types[index];
            if *actual == Ty::Error {
                continue;
            }
            if parameter.access == IrAccess::Owned || matches!(actual, Ty::Function(..)) {
                self.ensure(actual, &parameter.ty, argument.span);
            } else if let Ty::Reference { inner, .. } = actual {
                if !compatible(inner, &parameter.ty) {
                    self.error(
                        2,
                        argument.span,
                        format!(
                            "expected {} {}, found {}",
                            access_name(parameter.access),
                            name(&parameter.ty),
                            name(actual)
                        ),
                    );
                }
            }
        }
        if let Some(expected) = expected {
            self.ensure(&result, expected, expr.span);
        }
        Some(InferredCall {
            bindings,
            parameter_types,
            result,
            evidence,
            diverges,
        })
    }

    /// The evidence for the `where` bounds of the generic nominal type `ty`
    /// (empty when it has none): the evidence the enclosing specialization
    /// forwards, else the one visible implementation. A missing or ambiguous
    /// implementation is reported (when `report`) naming the bound.
    pub(super) fn type_bound_evidence(
        &mut self,
        ty: &Ty,
        span: Span,
        report: bool,
    ) -> Option<Vec<GenericEvidence>> {
        let (Ty::Struct(id, _) | Ty::Enum(id, _)) = ty else {
            return Some(Vec::new());
        };
        let Some(origin) = self.table.generic_origin(*id) else {
            return Some(Vec::new());
        };
        let Some((module, type_name, parameters, bounds)) = self.table.generic_bounds(&origin)
        else {
            return Some(Vec::new());
        };
        let arguments = self.table.generic_arguments(*id)?;
        let mut selected: Vec<GenericEvidence> = Vec::new();
        let mut types = HashMap::new();
        let mut constants = HashMap::new();
        for (parameter, arg) in parameters.iter().zip(&arguments) {
            match arg {
                ResolvedArgument::Type(ty) => {
                    types.insert(parameter.name.clone(), ty.clone());
                }
                ResolvedArgument::Integer(n) => {
                    constants.insert(parameter.name.clone(), *n);
                }
            }
        }
        let mut order: Vec<_> = (0..bounds.len()).collect();
        order.sort_by_key(|index| bounds[*index].0.matches("::").count());
        for index in order {
            let (parameter, base, written) = &bounds[index];
            let interface = &interfaces::applied_interface(
                base,
                written.arguments.iter().map(|arg| match arg {
                    TypeArgument::Type(ty) => {
                        let concrete = self
                            .table
                            .substitute_generic_arguments(ty, &types, &constants);
                        self.table
                            .resolve_local(&module, &concrete)
                            .unwrap_or(Ty::Error)
                    }
                    _ => Ty::Error,
                }),
            );
            let parts: Vec<_> = parameter.split("::").map(str::to_owned).collect();
            let target = if parts.len() == 1 {
                parameters
                    .iter()
                    .zip(&arguments)
                    .find_map(|(declared, argument)| match argument {
                        ResolvedArgument::Type(ty) if declared.name == *parameter => {
                            Some(ty.clone())
                        }
                        _ => None,
                    })
            } else {
                let mut evidence = self.generic_evidence.clone();
                for candidate in &selected {
                    if !evidence.iter().any(|existing| {
                        existing.interface == candidate.interface
                            && existing.candidate.target == candidate.candidate.target
                    }) {
                        evidence.push(candidate.clone());
                    }
                }
                let held = std::mem::replace(&mut self.generic_evidence, evidence);
                let projected = self.associated_projection(&Type {
                    span,
                    path: parts,
                    arguments: Vec::new(),
                });
                self.generic_evidence = held;
                (projected != Ty::Error).then_some(projected)
            };
            let Some(target) = target else {
                continue;
            };
            let forwarded = self
                .generic_evidence
                .iter()
                .find(|evidence| {
                    evidence.interface == *interface && evidence.candidate.target == target
                })
                .map(|evidence| evidence.candidate.clone());
            let candidate = if let Some(candidate) = forwarded {
                candidate
            } else {
                let matching = self
                    .extension_candidates
                    .iter()
                    .filter(|candidate| {
                        candidate.visible
                            && candidate.target == target
                            && candidate.interface.as_deref() == Some(interface.as_str())
                    })
                    .cloned()
                    .collect::<Vec<_>>();
                if matching.len() != 1 {
                    if report {
                        let found = if matching.is_empty() {
                            format!(
                                "no visible implementation of '{interface}' for {} satisfies bound '{parameter}: {interface}' of type '{type_name}'",
                                name(&target)
                            )
                        } else {
                            format!(
                                "ambiguous evidence for bound '{parameter}: {interface}' of type '{type_name}' with {}",
                                name(&target)
                            )
                        };
                        self.error(7, span, found);
                    }
                    return None;
                }
                matching[0].clone()
            };
            selected.push(GenericEvidence {
                parameter: parameter.clone(),
                interface: interface.clone(),
                candidate,
            });
        }
        Some(selected)
    }

    /// Checks the bounds of every generic nominal type `ty` mentions: its own
    /// and those of its arguments and fields.
    pub(super) fn check_type_bounds(&mut self, ty: &Ty, span: Span) {
        let mut seen = HashSet::new();
        self.check_type_bounds_walk(ty, span, &mut seen);
    }

    fn check_type_bounds_walk(&mut self, ty: &Ty, span: Span, seen: &mut HashSet<u32>) {
        match ty {
            Ty::Array(element, _) | Ty::List(element) | Ty::Box(element) => {
                self.check_type_bounds_walk(element, span, seen)
            }
            Ty::Reference { inner, .. } => self.check_type_bounds_walk(inner, span, seen),
            Ty::Function(parameters, result, _, _) => {
                for parameter in parameters {
                    self.check_type_bounds_walk(&parameter.ty, span, seen);
                }
                self.check_type_bounds_walk(result, span, seen);
            }
            Ty::Struct(id, _) | Ty::Enum(id, _) | Ty::Tuple(id, _, _) => {
                if !seen.insert(*id) {
                    return;
                }
                if matches!(ty, Ty::Struct(..) | Ty::Enum(..)) {
                    let _ = self.type_bound_evidence(ty, span, true);
                    if let Some(arguments) = self.table.generic_arguments(*id) {
                        for argument in &arguments {
                            if let ResolvedArgument::Type(arg) = argument {
                                self.check_type_bounds_walk(arg, span, seen);
                            }
                        }
                    }
                }
                let info = self.table.info(*id);
                for field in &info.fields {
                    self.check_type_bounds_walk(&field.ty, span, seen);
                }
                for variant in &info.variants {
                    for payload in &variant.payload {
                        self.check_type_bounds_walk(payload, span, seen);
                    }
                }
            }
            _ => {}
        }
    }

    /// A call of an inherent or interface method with its own type or const
    /// parameters. They are inferred like a function's (the receiver type's
    /// arguments are already fixed), and the method is specialized on both.
    pub(super) fn generic_method_call(
        &mut self,
        expr: &Expr,
        candidate: &ExtensionCandidate,
        method: &memobits_syntax::InterfaceMethod,
        type_arguments: &[TypeArgument],
        arguments: &[Expr],
        expected: Option<&Ty>,
    ) -> Option<(Vec<FunctionParameter>, Ty, FunctionId)> {
        let template = GenericFunctionTemplate {
            module: candidate.module.clone(),
            name: method.name.clone(),
            span: method.span,
            generic_parameters: method.generic_parameters.clone(),
            bounds: method.bounds.clone(),
            bound_interfaces: method
                .bounds
                .iter()
                .map(|bound| {
                    qualified_interface(
                        &candidate.module,
                        &candidate.declaration_imports,
                        &bound.interface,
                    )
                })
                .collect(),
            parameters: method.parameters.clone(),
            result: method.result.clone(),
        };
        let fail = |this: &mut Self, message: String| {
            this.error(7, method.span, message);
            for argument in arguments {
                this.expr(argument, None);
            }
            None
        };
        if let Err(message) = validate_template(&template) {
            return fail(
                self,
                format!("generic method '{}' is invalid: {message}", method.name),
            );
        }
        for parameter in &method.generic_parameters {
            if candidate.substitution.contains_key(&parameter.name)
                || candidate.const_substitution.contains_key(&parameter.name)
            {
                return fail(
                    self,
                    format!(
                        "generic parameter '{}' of method '{}' repeats a parameter of its type",
                        parameter.name, method.name
                    ),
                );
            }
        }
        let base = Bindings {
            types: candidate.substitution.clone(),
            consts: candidate.const_substitution.clone(),
        };
        let Some(base) = self.explicit_call_bindings(&template, base, type_arguments, expr.span)
        else {
            for argument in arguments {
                self.expr(argument, None);
            }
            return None;
        };
        let call = self.infer_call(
            expr,
            &template,
            base,
            candidate.evidence.clone(),
            arguments,
            expected,
        )?;
        let InferredCall {
            bindings,
            parameter_types,
            result,
            evidence,
            ..
        } = call;
        let function_ty = Ty::Function(
            parameter_types.clone(),
            Box::new(result.clone()),
            false,
            None,
        );
        let mut types = bindings
            .types
            .iter()
            .map(|(name, ty)| format!("{name}={ty:?}"))
            .collect::<Vec<_>>();
        types.sort();
        let mut consts = bindings
            .consts
            .iter()
            .map(|(name, value)| format!("{name}={value}"))
            .collect::<Vec<_>>();
        consts.sort();
        let evidence_key = evidence
            .iter()
            .map(|found| format!("{}:{:?}", found.parameter, found.candidate.identity))
            .collect::<Vec<_>>()
            .join(",");
        let key = format!(
            "{:?}:{}:{:?}<{function_ty:?}>[{evidence_key}]{{{}|{}}}",
            candidate.identity,
            method.name,
            candidate.target,
            types.join(","),
            consts.join(",")
        );
        let registry = self.specialization_registry.as_ref()?.clone();
        let mut registry = registry.borrow_mut();
        let id = if let Some(id) = registry.method_by_key.get(&key).copied() {
            id
        } else {
            let id = FunctionId(registry.next_id);
            registry.next_id += 1;
            registry.method_by_key.insert(key.clone(), id);
            registry.method_requests.push(GenericMethodSpecialization {
                identity: candidate.identity.clone(),
                module: candidate.module.clone(),
                extension_span: candidate.span,
                method: method.clone(),
                target: candidate.target.clone(),
                substitution: bindings.types.clone(),
                const_substitution: bindings.consts.clone(),
                evidence,
                id,
                key,
            });
            id
        };
        Some((parameter_types, result, id))
    }

    /// A generic function named as a value. Only an expected function type
    /// can fix its type arguments, so the specialization is chosen from it.
    pub(super) fn generic_function_value(
        &mut self,
        expr: &Expr,
        id: Option<ExprId>,
        template: GenericFunctionTemplate,
        expected: Option<&Ty>,
    ) -> Ty {
        let display = format!("{}::{}", template.module, template.name);
        let Some(Ty::Function(expected_parameters, expected_result, _, _)) = expected else {
            self.error(
                2,
                expr.span,
                format!(
                    "generic function '{}' cannot be used as a value without an expected function type that fixes its type arguments (for example `let f: fn(i32) -> i32 = {};`)",
                    template.name, template.name
                ),
            );
            return Ty::Error;
        };
        if let Err(message) = validate_template(&template) {
            self.error(
                7,
                template.span,
                format!("generic function '{display}' is invalid: {message}"),
            );
            return Ty::Error;
        }
        if expected_parameters.len() != template.parameters.len() {
            self.error(
                10,
                expr.span,
                format!(
                    "generic function '{}' takes {} arguments, but the expected function type has {}",
                    template.name,
                    template.parameters.len(),
                    expected_parameters.len()
                ),
            );
            return Ty::Error;
        }
        let set = parameter_set(&template);
        let mut bindings = Bindings::default();
        let mut consistent = true;
        for (parameter, wanted) in template.parameters.iter().zip(expected_parameters) {
            consistent &= ir_access(parameter.access) == wanted.access
                && self.unify(
                    &template.module,
                    &parameter.ty,
                    &wanted.ty,
                    &set,
                    &mut bindings,
                );
        }
        if let Some(result) = &template.result {
            // A result that disagrees with the expected one is reported below
            // as a mismatch of the whole function type.
            let _ = self.unify(
                &template.module,
                result,
                expected_result,
                &set,
                &mut bindings,
            );
        }
        if !consistent
            || !self.report_uninferred(
                &template,
                &bindings,
                expr.span,
                "from the expected function type",
            )
        {
            if consistent {
                return Ty::Error;
            }
            self.error(
                2,
                expr.span,
                format!(
                    "the expected function type does not fix the type arguments of generic function '{}'",
                    template.name
                ),
            );
            return Ty::Error;
        }
        let Some((parameter_types, result, evidence)) =
            self.finish_specialization(&template, &set, &bindings, Vec::new(), expr.span)
        else {
            return Ty::Error;
        };
        let function_ty = Ty::Function(
            parameter_types.clone(),
            Box::new(result.clone()),
            false,
            None,
        );
        let expected_ty = Ty::Function(
            expected_parameters.clone(),
            expected_result.clone(),
            false,
            None,
        );
        let open_result = **expected_result == Ty::Error
            && matches!(&function_ty, Ty::Function(found, _, _, _) if found == expected_parameters);
        if function_ty != expected_ty && !open_result {
            self.error(
                2,
                expr.span,
                format!(
                    "expected {}, found {} (generic function '{}')",
                    name(&expected_ty),
                    name(&function_ty),
                    template.name
                ),
            );
            return Ty::Error;
        }
        let Some((specialization_id, function_ty)) = self.register_specialization(
            &template,
            &bindings,
            evidence,
            parameter_types,
            result,
            expr.span,
        ) else {
            return Ty::Error;
        };
        if let (Some(facts), Some(expression)) = (self.facts.as_mut(), id) {
            facts.path_uses.push(PathUse {
                expression,
                target: PathTarget::Function(specialization_id),
                access: None,
            });
        }
        function_ty
    }

    /// Resolve the first associated type through generic evidence, then allow
    /// further explicit `Interface::Name` pairs through the concrete types
    /// selected by those associated types.
    pub(super) fn associated_projection(&mut self, ty: &Type) -> Ty {
        let parameter = &ty.path[0];
        let written = ty.path.join("::");
        let path = ty.path.as_slice();
        let (interface, associated, mut next) = match path {
            [_, associated] => (None, associated.as_str(), 2),
            [_, interface, associated] => (Some(interface.as_str()), associated.as_str(), 3),
            [_, interface, associated, rest @ ..] if rest.len() >= 2 && rest.len() % 2 == 0 => {
                (Some(interface.as_str()), associated.as_str(), 3)
            }
            _ => {
                self.error(
                    8,
                    ty.span,
                    format!("nested associated type projection '{written}' must continue with explicit `Interface::Name` pairs"),
                );
                return Ty::Error;
            }
        };
        let selector = interface.map(|name| self.projection_key(&[name.to_owned()], ty.span));
        let selected = |key: &str| {
            selector.as_ref().is_none_or(|expected| {
                key == expected
                    || (!expected.contains('<') && key.split('<').next() == Some(expected.as_str()))
            })
        };
        let matches = self
            .generic_evidence
            .iter()
            .filter(|evidence| {
                &evidence.parameter == parameter
                    && evidence.candidate.associated_types.contains_key(associated)
                    && selected(&evidence.interface)
            })
            .cloned()
            .collect::<Vec<_>>();
        if let Some(interface) = interface {
            let named = self
                .generic_evidence
                .iter()
                .any(|evidence| &evidence.parameter == parameter && selected(&evidence.interface));
            if !named {
                self.error(
                    8,
                    ty.span,
                    format!("associated type projection '{written}' is invalid: '{interface}' is not an interface bound of '{parameter}'"),
                );
                return Ty::Error;
            }
        }
        let mut resolved = match matches.as_slice() {
            [found] => found.candidate.associated_types[associated].clone(),
            [] => {
                self.error(
                    8,
                    ty.span,
                    format!("associated type projection '{written}' is unresolved in this generic context"),
                );
                Ty::Error
            }
            [first, second, ..] => {
                self.error(
                    8,
                    ty.span,
                    format!(
                        "associated type '{associated}' of '{parameter}' is ambiguous: bounds '{parameter}: {}' and '{parameter}: {}' both define it; qualify it as `{parameter}::Interface::{associated}`",
                        first.interface, second.interface
                    ),
                );
                Ty::Error
            }
        };
        if resolved == Ty::Error {
            return resolved;
        }
        while next < path.len() {
            let interface_name = &path[next];
            let associated_name = &path[next + 1];
            let abstract_parameter = path[..next].join("::");
            let interface_key = self.projection_key(std::slice::from_ref(interface_name), ty.span);
            let abstract_evidence = self
                .generic_evidence
                .iter()
                .filter(|evidence| {
                    evidence.parameter == abstract_parameter
                        && evidence.interface == interface_key
                        && evidence.candidate.target == resolved
                        && evidence
                            .candidate
                            .associated_types
                            .contains_key(associated_name.as_str())
                })
                .collect::<Vec<_>>();
            match abstract_evidence.as_slice() {
                [evidence] => {
                    resolved = evidence.candidate.associated_types[associated_name].clone();
                    next += 2;
                    continue;
                }
                [_, _, ..] => {
                    self.error(
                        8,
                        ty.span,
                        format!(
                            "nested associated type projection '{written}' is ambiguous for {}",
                            name(&resolved)
                        ),
                    );
                    return Ty::Error;
                }
                [] => {}
            }
            let matching = self
                .extension_candidates
                .iter()
                .filter(|candidate| {
                    candidate.target == resolved
                        && candidate.interface.as_deref() == Some(interface_key.as_str())
                        && candidate
                            .associated_types
                            .contains_key(associated_name.as_str())
                })
                .cloned()
                .collect::<Vec<_>>();
            let applicable = matching
                .iter()
                .filter(|candidate| candidate.visible)
                .collect::<Vec<_>>();
            resolved = match applicable.as_slice() {
                [candidate] => candidate.associated_types[associated_name].clone(),
                [] if matching.is_empty() => {
                    self.error(
                        8,
                        ty.span,
                        format!(
                            "nested associated type projection '{written}' cannot resolve '{interface_name}::{associated_name}' for {}",
                            name(&resolved)
                        ),
                    );
                    return Ty::Error;
                }
                [] => {
                    self.error(
                        8,
                        ty.span,
                        format!(
                            "nested associated type projection '{written}' selects a private or inactive '{interface_key}' implementation for {}",
                            name(&resolved)
                        ),
                    );
                    return Ty::Error;
                }
                _ => {
                    self.error(
                        8,
                        ty.span,
                        format!(
                            "nested associated type projection '{written}' is ambiguous for {}",
                            name(&resolved)
                        ),
                    );
                    return Ty::Error;
                }
            };
            next += 2;
        }
        resolved
    }
}

#[cfg(test)]
mod identity_tests {
    use super::*;
    use memobits_diagnostics::SourceId;

    fn candidate(package: &str, span: Span) -> ExtensionCandidate {
        ExtensionCandidate {
            constructor: None,
            identity: ExtensionIdentity {
                package: package.into(),
                module: "same".into(),
                span,
            },
            module: "same".into(),
            span,
            visible: true,
            local: true,
            target: Ty::Primitive("i32"),
            interface: Some("I".into()),
            associated_types: HashMap::new(),
            methods: Default::default(),
            public_methods: HashSet::new(),
            generic_target: None,
            generic_parameters: Vec::new(),
            generic_methods: Default::default(),
            declaration_imports: Default::default(),
            substitution: HashMap::new(),
            const_substitution: HashMap::new(),
            evidence: Vec::new(),
        }
    }

    #[test]
    fn forwarded_evidence_distinguishes_package_and_reuses_registration() {
        let span = Span {
            source: SourceId(0),
            start: 1,
            end: 9,
        };
        let template = GenericFunctionTemplate {
            module: "same".into(),
            name: "f".into(),
            span,
            generic_parameters: Vec::new(),
            bounds: Vec::new(),
            bound_interfaces: Vec::new(),
            parameters: Vec::new(),
            result: None,
        };
        let mut c = checker();
        c.specialization_registry = Some(Rc::new(RefCell::new(SpecializationRegistry::default())));
        let evidence = |package| {
            vec![GenericEvidence {
                parameter: "T".into(),
                interface: "I".into(),
                candidate: candidate(package, span),
            }]
        };
        let register = |c: &mut Checker, package| {
            c.register_specialization(
                &template,
                &Bindings::default(),
                evidence(package),
                Vec::new(),
                UNIT,
                span,
            )
            .unwrap()
            .0
        };
        let first = register(&mut c, "first");
        assert_eq!(first, register(&mut c, "first"));
        assert_ne!(first, register(&mut c, "second"));
        assert_eq!(
            c.specialization_registry.unwrap().borrow().requests.len(),
            2
        );
    }
    #[test]
    fn inherent_method_registry_distinguishes_package() {
        let parsed = memobits_syntax::parse(
            SourceId(0),
            "type A {} extend A { fn foo(borrow self) -> i32 { 1 } } fn f() -> i32 { 0 }",
        );
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let method = parsed
            .module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::InherentExtension { methods, .. } => methods.first(),
                _ => None,
            })
            .unwrap();
        let expr = parsed
            .module
            .items
            .iter()
            .find_map(|item| match &item.kind {
                ItemKind::Function { body, .. } => body.tail.as_deref(),
                _ => None,
            })
            .unwrap();
        let span = Span {
            source: SourceId(0),
            start: 1,
            end: 9,
        };
        let mut c = checker();
        c.specialization_registry = Some(Rc::new(RefCell::new(SpecializationRegistry::default())));
        let first = candidate("first", span);
        let second = candidate("second", span);
        let run = |c: &mut Checker, candidate: &ExtensionCandidate| {
            c.generic_method_call(expr, candidate, method, &[], &[], None)
                .unwrap()
                .2
        };
        let a = run(&mut c, &first);
        assert_eq!(a, run(&mut c, &first));
        assert_ne!(a, run(&mut c, &second));
        assert_eq!(
            c.specialization_registry
                .unwrap()
                .borrow()
                .method_requests
                .len(),
            2
        );
    }
}
