//! A cached body must be independent of the declaration graph. Only local,
//! primitive computations qualify. No expression addresses survive a revision.
use super::*;
use memobits_ir::FunctionId;
use memobits_syntax::Item;

#[derive(Default)]
pub struct BodyCache {
    entries: HashMap<Span, (Item, Function)>,
    hits: usize,
}

impl BodyCache {
    pub fn hits(&self) -> usize {
        self.hits
    }

    /// Recheck declarations on every edit. On an error, repeat the ordinary
    /// recovery path with complete fresh facts for diagnostic attribution.
    pub fn lower(
        &mut self,
        project: &Project,
        resolution: &Resolution,
        analyze: impl FnOnce(&Program) -> Vec<Diagnostic>,
    ) -> Result<Program, Vec<Diagnostic>> {
        let mut reused = HashMap::new();
        self.hits = 0;
        let result = if self.entries.is_empty() {
            lower_resolved_for_check(project, resolution, analyze)
        } else {
            let mut lookup = |item: &Item, id: FunctionId, signature: &memobits_ir::Signature| {
                let Some((old, function)) = self.entries.remove(&item.span) else {
                    return false;
                };
                if &old != item || function.signature != *signature {
                    return false;
                }
                reused.insert(id, function);
                true
            };
            let typed = crate::types::check_reusing(project, resolution, &mut lookup);
            let count = reused.len();
            let attempt = typed.and_then(|typed| {
                lower_checked_project(project, resolution, typed, &Default::default(), reused)
            });
            match attempt {
                Ok(program) => {
                    self.hits = count;
                    Ok(program)
                }
                Err(_) => lower_resolved_for_check(project, resolution, analyze),
            }
        };
        self.entries.clear();
        if let Ok(program) = &result {
            let candidates: HashMap<_, _> = resolution
                .modules
                .values()
                .flat_map(|m| &m.syntax.items)
                .filter(|i| eligible(i))
                .map(|item| (item.span, item))
                .collect();
            for function in &program.functions {
                if let Some(&item) = candidates.get(&function.span) {
                    if matches!(&item.kind,ItemKind::Function{name,..} if name==&function.path.name)
                        && function
                            .locals
                            .iter()
                            .all(|l| matches!(l.ty, Type::Primitive(_)))
                        && function
                            .values
                            .iter()
                            .all(|v| matches!(v, Type::Primitive(_)))
                    {
                        self.entries
                            .insert(item.span, (item.clone(), function.clone()));
                    }
                }
            }
        }
        result
    }
}

fn scalar(ty: &memobits_syntax::Type) -> bool {
    ty.arguments.is_empty()
        && matches!(ty.path.as_slice(),[n] if matches!(n.as_str(),
        "i8"|"i16"|"i32"|"i64"|"u8"|"u16"|"u32"|"u64"|"f32"|"f64"|"bool"|"char"))
}

fn eligible(item: &Item) -> bool {
    let ItemKind::Function {
        parameters,
        generic_parameters,
        bounds,
        result,
        body,
        constant: false,
        external: false,
        default_result: None,
        return_source: None,
        ..
    } = &item.kind
    else {
        return false;
    };
    if !generic_parameters.is_empty()
        || !bounds.is_empty()
        || !result.as_ref().is_none_or(scalar)
        || !parameters.iter().all(|p| {
            p.default.is_none() && p.access == memobits_syntax::Access::Owned && scalar(&p.ty)
        })
    {
        return false;
    }
    let mut names = parameters.iter().map(|p| p.name.as_str()).collect();
    local_block(body, &mut names)
}

fn local_block<'a>(block: &'a Block, names: &mut Vec<&'a str>) -> bool {
    let base = names.len();
    let valid = block.statements.iter().all(|s| match &s.kind {
        StatementKind::Binding {
            name,
            annotation,
            value,
            ..
        } => {
            if !annotation.as_ref().is_none_or(scalar) || !local_expr(value, names) {
                return false;
            }
            names.push(name);
            true
        }
        StatementKind::Assign { target, value, .. } => {
            local_expr(target, names) && local_expr(value, names)
        }
        StatementKind::Expression(e) => local_expr(e, names),
        StatementKind::Return(e) => e.as_ref().is_none_or(|e| local_expr(e, names)),
        StatementKind::Loop(b) => local_block(b, names),
        StatementKind::LoopIf { condition, body } => {
            local_expr(condition, names) && local_block(body, names)
        }
        StatementKind::RangeLoop {
            binding,
            start,
            end,
            step,
            body,
            ..
        } => {
            if !local_expr(start, names)
                || !local_expr(end, names)
                || !step.as_deref().is_none_or(|e| local_expr(e, names))
            {
                return false;
            }
            names.push(binding);
            let valid = local_block(body, names);
            names.pop();
            valid
        }
        StatementKind::Break(_) | StatementKind::Continue(_) => true,
        _ => false,
    }) && block.tail.as_deref().is_none_or(|e| local_expr(e, names));
    names.truncate(base);
    valid
}

fn local_expr<'a>(expr: &'a Expr, names: &mut Vec<&'a str>) -> bool {
    match &expr.kind {
        ExprKind::Number(_) | ExprKind::Bool(_) | ExprKind::CharLiteral(_) => true,
        ExprKind::Path(path) => matches!(path.as_slice(),[name] if names.contains(&name.as_str())),
        ExprKind::Unary { operand, .. } => local_expr(operand, names),
        ExprKind::Cast { value, target } => scalar(target) && local_expr(value, names),
        ExprKind::Binary { left, right, .. } => {
            !expr.kind.is_range() && local_expr(left, names) && local_expr(right, names)
        }
        ExprKind::Block(b) => local_block(b, names),
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } => {
            local_expr(condition, names)
                && local_block(then_branch, names)
                && else_branch.as_deref().is_none_or(|e| local_expr(e, names))
        }
        _ => false,
    }
}

/// Relower a set of local scalar edits against a previously checked program.
/// The caller checks project and target equality. This path preserves every
/// unchanged function, including generated helpers. Decline any change that
/// could alter global registrations, type indices, signatures or locations.
pub fn relower_local_changes(
    previous: &Resolution,
    current: &Resolution,
    program: &Program,
) -> Option<(Program, usize)> {
    let Resolution {
        package,
        module_packages,
        module_namespaces,
        module_preludes,
        binary_imports,
        modules,
        diagnostics,
        warnings,
        module_imports,
        symbols,
    } = previous;
    if package != &current.package
        || module_packages != &current.module_packages
        || module_namespaces != &current.module_namespaces
        || module_preludes != &current.module_preludes
        || binary_imports != &current.binary_imports
        || diagnostics != &current.diagnostics
        || warnings != &current.warnings
        || module_imports != &current.module_imports
        || symbols != &current.symbols
        || modules.len() != current.modules.len()
    {
        return None;
    }
    let mut index_by_span = None;
    let mut changes = Vec::new();
    for (module, old) in modules {
        let new = current.modules.get(module)?;
        if old.id != new.id
            || old.path != new.path
            || old.qualified_overrides != new.qualified_overrides
            || old.syntax.items.len() != new.syntax.items.len()
        {
            return None;
        }
        for (before, after) in old.syntax.items.iter().zip(&new.syntax.items) {
            if before == after {
                continue;
            }
            if !eligible(before) || !eligible(after) {
                return None;
            }
            let mut header = after.clone();
            let ItemKind::Function {
                body: prior, name, ..
            } = &before.kind
            else {
                return None;
            };
            let ItemKind::Function { body, .. } = &mut header.kind else {
                return None;
            };
            body.clone_from(prior);
            if header != *before {
                return None;
            }
            let indices = index_by_span.get_or_insert_with(|| {
                program
                    .functions
                    .iter()
                    .enumerate()
                    .map(|(i, f)| ((f.span, f.path.name.as_str()), i))
                    .collect::<HashMap<_, _>>()
            });
            let index = *indices.get(&(before.span, name.as_str()))?;
            let original = &program.functions[index];
            let mut replacement = lower_module(
                &Module {
                    items: vec![after.clone()],
                },
                &original.path.package,
                &original.path.module,
            )
            .ok()?;
            if replacement.functions.len() != 1 || !replacement.types.is_empty() {
                return None;
            }
            let function = replacement.functions.pop()?;
            if function.path != original.path || function.signature != original.signature {
                return None;
            }
            changes.push((index, function));
        }
    }
    if changes.is_empty() {
        return None;
    }
    let reused = program.functions.len().checked_sub(changes.len())?;
    let mut next = program.clone();
    for (index, function) in changes {
        next.functions[index] = function;
    }
    next.validate().ok()?;
    Some((next, reused))
}

/// A changed ordinary body cannot change another body's meaning when
/// declarations and all resolved name environments remain identical.
/// Rebuild the type table and check IDs after omitting unchanged bodies.
/// Registrations (closures, helpers, specializations) may change ordering,
/// so any discrepancy must retry the regular path with fresh node facts.
pub fn relower_body_edits(
    project: &Project,
    previous: &Resolution,
    current: &Resolution,
    program: &Program,
) -> Option<(Program, usize)> {
    if previous.package != current.package
        || previous.module_packages != current.module_packages
        || previous.module_namespaces != current.module_namespaces
        || previous.module_preludes != current.module_preludes
        || previous.binary_imports != current.binary_imports
        || previous.module_imports != current.module_imports
        || previous.modules.len() != current.modules.len()
        || !current.diagnostics.is_empty()
    {
        return None;
    }
    let mut stable = HashSet::new();
    let mut edited = false;
    for (module, old) in &previous.modules {
        let new = current.modules.get(module)?;
        if old.id != new.id
            || old.path != new.path
            || old.qualified_overrides != new.qualified_overrides
            || old.syntax.items.len() != new.syntax.items.len()
        {
            return None;
        }
        for (a, b) in old.syntax.items.iter().zip(&new.syntax.items) {
            if a == b {
                if matches!(&b.kind,ItemKind::Function{external:false,constant:false,generic_parameters,..} if generic_parameters.is_empty())
                {
                    stable.insert(b.span);
                }
                continue;
            }
            let ItemKind::Function {
                body: before,
                constant: false,
                external: false,
                generic_parameters,
                ..
            } = &a.kind
            else {
                return None;
            };
            if !generic_parameters.is_empty() {
                return None;
            }
            let mut header = b.clone();
            let ItemKind::Function { body, .. } = &mut header.kind else {
                return None;
            };
            body.clone_from(before);
            header.span.end = a.span.end;
            if header != *a {
                return None;
            }
            edited = true;
        }
    }
    if !edited || stable.is_empty() {
        return None;
    }
    // Recheck the producers of generated functions in declaration order.
    // Their ordinary callers need only the unchanged signature. If any
    // registration changes the tables, the final equality gate retries cold.
    let generated = generated_ids(program);
    let (next, count) = relower_trusted_bodies(project, current, |item, id| {
        if !stable.contains(&item.span) {
            return None;
        }
        let old = program.functions.get(id.0 as usize)?;
        (!registers_functions(old, &generated)).then_some(old)
    })?;
    if next.types != program.types
        || next.functions.len() != program.functions.len()
        || !next
            .functions
            .iter()
            .zip(&program.functions)
            .all(|(a, b)| a.signature == b.signature && a.path == b.path)
    {
        return None;
    }
    Some((next, count))
}

/// Reuse only bodies from a trusted matching declaration environment.
/// Callers must compare the rebuilt type and function tables before
/// accepting the result and still run normal validation and ownership.
pub fn relower_trusted_bodies<'a>(
    project: &Project,
    current: &Resolution,
    mut find: impl FnMut(&Item, FunctionId) -> Option<&'a Function>,
) -> Option<(Program, usize)> {
    relower_trusted_owned_bodies(project, current, |item, id| find(item, id).cloned())
}

/// Like [`relower_trusted_bodies`], taking ownership of each matching body
/// so disk cache readers can decode directly into the rebuilt program.
/// The same trust, layout, validation and ownership checks are required.
pub fn relower_trusted_owned_bodies(
    project: &Project,
    current: &Resolution,
    mut find: impl FnMut(&Item, FunctionId) -> Option<Function>,
) -> Option<(Program, usize)> {
    let mut reused = HashMap::new();
    let mut lookup = |item: &Item, id: FunctionId, sig: &memobits_ir::Signature| {
        let Some(old) = find(item, id) else {
            return false;
        };
        if old.span != item.span
            || old.signature != *sig
            || !matches!(&item.kind, ItemKind::Function{name,..} if *name==old.path.name)
        {
            return false;
        }
        reused.insert(id, old);
        true
    };
    let typed = crate::types::check_reusing(project, current, &mut lookup).ok()?;
    if reused.is_empty() {
        return None;
    }
    let count = reused.len();
    let next = lower_checked_project(project, current, typed, &Default::default(), reused).ok()?;
    Some((next, count))
}

/// Generated registrations must run in source order on the next revision.
pub fn independent_registrations(
    program: &Program,
) -> impl Iterator<Item = (FunctionId, &Function)> {
    let generated = generated_ids(program);
    program
        .functions
        .iter()
        .enumerate()
        .filter_map(move |(i, body)| {
            let id = FunctionId(i as u32);
            (!generated.contains(&id) && !registers_functions(body, &generated))
                .then_some((id, body))
        })
}

fn registers_functions(body: &Function, generated: &HashSet<FunctionId>) -> bool {
    if generated.is_empty() {
        return false;
    }
    body.blocks.iter().any(|block| {
        let mut found = false;
        let mut visit = |operand: &Operand| {
            if let Source::Function(id) = operand.source {
                found |= generated.contains(&id);
            }
        };
        for instruction in &block.instructions {
            match &instruction.kind {
                InstructionKind::ClosureNew { .. } | InstructionKind::ClosureOwned { .. } => {
                    return true
                }
                InstructionKind::Constant(Constant::Function(id)) if generated.contains(id) => {
                    return true
                }
                other => other.for_each_operand(&mut visit),
            }
        }
        block.terminator.kind.for_each_operand(visit);
        found
    })
}

fn generated_ids(program: &Program) -> HashSet<FunctionId> {
    program
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| {
            // Interpolation helpers are interned by shape. Different text
            // can occupy the same slot with the same name and signature.
            f.path.name.contains("$specialization$")
                || f.path.name.contains("$anonymous$")
                || f.path.name.starts_with("$interpolate$")
        })
        .map(|(i, _)| FunctionId(i as u32))
        .collect()
}
