//! A standalone cached body must be independent of the declaration graph.
//! Editor sessions can additionally compare two complete resolved revisions.
//! No expression addresses survive a revision.
use super::*;
use memobits_ir::FunctionId;
use memobits_syntax::Item;

mod declarations;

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
                    if scalar_function(item, function) {
                        self.entries
                            .insert(item.span, (item.clone(), function.clone()));
                    }
                }
            }
        }
        result
    }
}

fn scalar_function(item: &Item, function: &Function) -> bool {
    matches!(&item.kind, ItemKind::Function { name, .. } if name == &function.path.name)
        && function
            .locals
            .iter()
            .all(|l| matches!(l.ty, Type::Primitive(_)))
        && function
            .values
            .iter()
            .all(|v| matches!(v, Type::Primitive(_)))
}

// A generated declaration can share its extent with another item. Keep a
// tombstone for every ambiguous span, including a third or later occurrence.
fn unique_spans<T>(entries: impl Iterator<Item = (Span, T)>) -> HashMap<Span, Option<T>> {
    let mut index = HashMap::new();
    for (span, value) in entries {
        index
            .entry(span)
            .and_modify(|slot| *slot = None)
            .or_insert(Some(value));
    }
    index
}

enum ItemIndex<'a> {
    Ordered {
        module: &'a str,
        items: &'a [Item],
        taken: Vec<bool>,
    },
    General(HashMap<Span, Option<(&'a str, &'a Item)>>),
}

impl<'a> ItemIndex<'a> {
    fn new(resolution: &'a Resolution) -> Self {
        // In a single module, strictly increasing starts prove uniqueness
        // across the entire resolution.
        let mut modules = resolution.modules.iter();
        if let (Some((module, source)), None) = (modules.next(), modules.next()) {
            let items = &source.syntax.items;
            if items.windows(2).all(|w| w[0].span.start < w[1].span.start) {
                return Self::Ordered {
                    module,
                    items,
                    taken: vec![false; items.len()],
                };
            }
        }
        Self::General(unique_spans(resolution.modules.iter().flat_map(
            |(name, source)| {
                source
                    .syntax
                    .items
                    .iter()
                    .map(move |item| (item.span, (name.as_str(), item)))
            },
        )))
    }

    fn take(&mut self, span: Span, hint: usize) -> Option<(&'a str, &'a Item)> {
        match self {
            Self::General(index) => index.remove(&span).flatten(),
            Self::Ordered {
                module,
                items,
                taken,
            } => {
                // The function index often survives a signature edit. It is
                // only a hint: inserts and non-function items can displace it.
                let index = if items.get(hint).is_some_and(|item| item.span == span) {
                    hint
                } else {
                    items
                        .binary_search_by_key(&span.start, |item| item.span.start)
                        .ok()?
                };
                let item = &items[index];
                if item.span != span || taken[index] {
                    return None;
                }
                taken[index] = true;
                Some((*module, item))
            }
        }
    }
}

/// Fallback for wider edits. Borrow syntax and IR from one verified revision
/// of this project and target. Only self-contained scalar bodies can survive
/// unrelated declaration changes. The caller still checks ownership.
pub fn relower_independent_bodies(
    project: &Project,
    previous: &Resolution,
    current: &Resolution,
    program: &Program,
) -> Option<(Program, usize)> {
    let (next, count, _) = relower_independent_edits(project, previous, current, program)?;
    next.validate().ok()?;
    Some((next, count))
}

/// Build a candidate and count reused and moved functions. The caller
/// must run structural and ownership checks before accepting the result.
pub fn relower_independent_edits(
    project: &Project,
    previous: &Resolution,
    current: &Resolution,
    program: &Program,
) -> Option<(Program, usize, usize)> {
    if previous.package != current.package
        || !previous.diagnostics.is_empty()
        || !current.diagnostics.is_empty()
    {
        return None;
    }
    let mut before = ItemIndex::new(previous);
    let mut after = ItemIndex::new(current);
    // Compare the two syntax trees in declaration order. Walking the hash
    // table instead scatters the reads across both trees on large edits.
    let ordered = program.functions.windows(2).all(|pair| {
        let (a, b) = (pair[0].span, pair[1].span);
        (a.source.0, a.start) < (b.source.0, b.start)
    });
    let unique = (!ordered).then(|| unique_spans(program.functions.iter().map(|f| (f.span, ()))));
    let mut candidates = HashMap::with_capacity(program.functions.len());
    let mut names = Vec::new();
    for (index, function) in program.functions.iter().enumerate() {
        let span = function.span;
        if unique.as_ref().is_some_and(|index| index[&span].is_none()) {
            continue;
        }
        let Some((module, a)) = before.take(span, index) else {
            continue;
        };
        if !eligible_with_names(a, &mut names) || !scalar_function(a, function) {
            continue;
        }
        let name = &function.path.name;
        let (Some(old_symbol), Some(new_symbol)) = (
            previous.symbols.lookup_symbol(module, name),
            current.symbols.lookup_symbol(module, name),
        ) else {
            continue;
        };
        let Some((new_module, b)) = after.take(new_symbol.span, index) else {
            continue;
        };
        if module != new_module
            || old_symbol.span != span
            || old_symbol.canonical_module != new_symbol.canonical_module
            || !function
                .path
                .module
                .iter()
                .map(String::as_str)
                .eq(old_symbol.canonical_module.split("::"))
        {
            continue;
        }
        let old = &previous.modules[module];
        let new = &current.modules[module];
        if old.id != span.source
            || new.id != old.id
            || old.path != new.path
            || previous.module_namespaces.get(module) != current.module_namespaces.get(module)
            || previous.package_for_module(module) != current.package_for_module(module)
            || function.path.package != current.package_for_module(module)
        {
            continue;
        }
        if a.span == b.span {
            if a != b {
                continue;
            }
        } else if old.text.get(span.start..span.end)? != new.text.get(b.span.start..b.span.end)?
            || !a.matches_shifted(b)
        {
            continue;
        }
        candidates.insert(std::ptr::from_ref(b), function);
    }
    drop(before);
    drop(after);
    if candidates.is_empty() {
        return None;
    }
    let mut moved = 0;
    let mut offered = 0;
    let (next, count) = trusted_body_candidate(project, current, |item, _| {
        let mut function = candidates.remove(&std::ptr::from_ref(item))?.clone();
        if item.span != function.span {
            // Never translate a foreign location using this body's offset.
            function.try_relocate(item.span, |_| None)?;
            moved += 1;
        }
        offered += 1;
        Some(function)
    })?;
    (count == offered).then_some((next, count, moved))
}

fn scalar(ty: &memobits_syntax::Type) -> bool {
    ty.arguments.is_empty()
        && matches!(ty.path.as_slice(),[n] if matches!(n.as_str(),
        "i8"|"i16"|"i32"|"i64"|"u8"|"u16"|"u32"|"u64"|"f32"|"f64"|"bool"|"char"))
}

fn eligible(item: &Item) -> bool {
    eligible_with_names(item, &mut Vec::new())
}

fn eligible_with_names<'a>(item: &'a Item, names: &mut Vec<&'a str>) -> bool {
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
    names.clear();
    names.extend(parameters.iter().map(|p| p.name.as_str()));
    local_block(body, names)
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

/// The result of a checked edit relative to the previous successful revision.
pub enum BodyEdit<T> {
    /// Only source text changed. Every resolved node and span still matches.
    TextOnly,
    Local(T, usize),
    Ordinary(T, usize),
    Declaration(T, usize),
}

/// Rebuild an editor revision after the caller has matched project and target.
/// The verifier must check the assembled program structurally and for ownership.
/// A failed verifier or a changed declaration environment requests a cold retry.
pub fn check_body_edits<T>(
    project: &Project,
    previous: &Resolution,
    current: &Resolution,
    program: &Program,
    verify: impl FnOnce(Program) -> Option<T>,
) -> Option<BodyEdit<T>> {
    if let Some(edits) = in_place_changes(previous, current) {
        if edits.is_empty() {
            return Some(BodyEdit::TextOnly);
        }
        if edits.iter().all(Change::local) {
            let changes = lower_locals(&edits, program, false)?;
            let (next, reused) = replace_functions(program, changes)?;
            return Some(BodyEdit::Local(verify(next)?, reused));
        }
        if let Some(plan) = declarations::Plan::new(current, &edits) {
            let (next, reused) = if plan.isolated {
                plan.replace(&edits, program)?
            } else {
                body_candidate(project, previous, current, program, Some(&plan))?
            };
            return Some(BodyEdit::Declaration(verify(next)?, reused));
        }
    }
    let (next, reused) = body_candidate(project, previous, current, program, None)?;
    Some(BodyEdit::Ordinary(verify(next)?, reused))
}

// Keep this exhaustive so adding a declaration field forces an explicit
// reuse decision. Only the body and the end of the enclosing span may vary.
fn header(item: &Item) -> Option<impl PartialEq + '_> {
    let ItemKind::Function {
        public,
        constant: false,
        external: false,
        test,
        name,
        generic_parameters,
        bounds,
        parameters,
        result,
        return_source,
        default_result,
        body: _,
    } = &item.kind
    else {
        return None;
    };
    generic_parameters.is_empty().then_some((
        item.span.source,
        item.span.start,
        public,
        test,
        name,
        bounds,
        parameters,
        result,
        return_source,
        default_result,
    ))
}

// Keep all header fields and their relative locations, including the
// opening brace. Only the body contents and end offset may differ.
fn shifted_header(item: &Item) -> Option<Item> {
    // Copy only the header. A large edited body is never compared here.
    let ItemKind::Function {
        public,
        constant,
        external,
        test,
        name,
        generic_parameters,
        bounds,
        parameters,
        result,
        return_source,
        default_result,
        body,
    } = &item.kind
    else {
        return None;
    };
    let end = body.span.start;
    Some(Item {
        span: Span { end, ..item.span },
        kind: ItemKind::Function {
            public: *public,
            constant: *constant,
            external: *external,
            test: *test,
            name: name.clone(),
            generic_parameters: generic_parameters.clone(),
            bounds: bounds.clone(),
            parameters: parameters.clone(),
            result: result.clone(),
            return_source: return_source.clone(),
            default_result: default_result.clone(),
            body: memobits_syntax::Block {
                span: Span { end, ..body.span },
                statements: Vec::new(),
                tail: None,
            },
        },
    })
}

/// An edit eligible for isolated lowering. If lowering such a body
/// fails, the editor can go straight to full diagnostic recovery.
pub fn shifted_local_eligible(before: &Item, after: &Item) -> bool {
    eligible(before)
        && eligible(after)
        && shifted_header(before)
            .zip(shifted_header(after))
            .is_some_and(|(a, b)| a.matches_shifted(&b))
}

/// Rebuild one self-contained scalar function when a body edit changed its
/// length. The caller must certify the surrounding declaration environment
/// and relocate all other functions before verifying the complete program.
pub fn relower_shifted_local(before: &Item, after: &Item, old: &Function) -> Option<Function> {
    if old.span != before.span || !shifted_local_eligible(before, after) {
        return None;
    }
    let mut replacement = lower_module(
        &Module {
            items: vec![after.clone()],
        },
        &old.path.package,
        &old.path.module,
    )
    .ok()?;
    if replacement.functions.len() != 1 || !replacement.types.is_empty() {
        return None;
    }
    let function = replacement.functions.pop()?;
    (function.path == old.path
        && function.signature == old.signature
        && function.span == after.span)
        .then_some(function)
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
    let edits = in_place_changes(previous, current)?;
    if !edits.iter().all(Change::local) {
        return None;
    }
    let changes = lower_locals(&edits, program, false)?;
    let (next, reused) = replace_functions(program, changes)?;
    next.validate().ok()?;
    Some((next, reused))
}

#[derive(Clone, Copy)]
struct Change<'a> {
    module: &'a str,
    before: &'a Item,
    after: &'a Item,
}

impl Change<'_> {
    fn local(&self) -> bool {
        eligible(self.before) && eligible(self.after) && header(self.before) == header(self.after)
    }
}

fn in_place_changes<'a>(
    previous: &'a Resolution,
    current: &'a Resolution,
) -> Option<Vec<Change<'a>>> {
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
    let mut edits = Vec::new();
    for (module, old) in modules {
        let memobits_resolve::SourceModule {
            id,
            path,
            qualified_overrides,
            syntax,
            text: _,
        } = old;
        let new = current.modules.get(module)?;
        if *id != new.id
            || *path != new.path
            || *qualified_overrides != new.qualified_overrides
            || syntax.items.len() != new.syntax.items.len()
        {
            return None;
        }
        for (before, after) in syntax.items.iter().zip(&new.syntax.items) {
            if before == after {
                continue;
            }
            if before.span != after.span {
                return None;
            }
            edits.push(Change {
                module,
                before,
                after,
            });
        }
    }
    Some(edits)
}

fn lower_locals(
    changes: &[Change<'_>],
    program: &Program,
    signatures: bool,
) -> Option<Vec<(usize, Function)>> {
    let mut edits = Vec::with_capacity(changes.len());
    for change in changes {
        let ItemKind::Function { name, .. } = &change.after.kind else {
            return None;
        };
        edits.push((change.module, change.after, name.as_str()));
    }
    // A single edit only needs one scan. Build a shared index for a batch,
    // rejecting ambiguous anchors rather than choosing one by hash order.
    let mut indices = HashMap::new();
    if edits.len() > 1 {
        for (i, f) in program.functions.iter().enumerate() {
            indices
                .entry((f.span, f.path.name.as_str()))
                .and_modify(|slot| *slot = None)
                .or_insert(Some(i));
        }
    }
    let mut changes = Vec::with_capacity(edits.len());
    for batch in edits.chunk_by(|a, b| a.0 == b.0) {
        let mut slots = Vec::with_capacity(batch.len());
        for &(_, item, name) in batch {
            let index = if edits.len() == 1 {
                let mut matches = program
                    .functions
                    .iter()
                    .enumerate()
                    .filter(|(_, f)| f.span == item.span && f.path.name == name);
                let (i, _) = matches.next()?;
                if matches.next().is_some() {
                    return None;
                }
                i
            } else {
                indices.remove(&(item.span, name))??
            };
            slots.push(index);
        }
        let path = &program.functions[slots[0]].path;
        let replacement = lower_module(
            &Module {
                items: batch.iter().map(|(_, item, _)| (*item).clone()).collect(),
            },
            &path.package,
            &path.module,
        )
        .ok()?;
        if replacement.functions.len() != slots.len() || !replacement.types.is_empty() {
            return None;
        }
        for (index, function) in slots.into_iter().zip(replacement.functions) {
            let original = &program.functions[index];
            if function.span != original.span
                || function.path != original.path
                || (!signatures && function.signature != original.signature)
            {
                return None;
            }
            changes.push((index, function));
        }
    }
    Some(changes)
}

fn replace_functions(
    program: &Program,
    mut changes: Vec<(usize, Function)>,
) -> Option<(Program, usize)> {
    if changes.is_empty() {
        return None;
    }
    let reused = program.functions.len().checked_sub(changes.len())?;
    changes.sort_unstable_by_key(|&(i, _)| i);
    let mut changes = changes.into_iter().peekable();
    let mut functions = Vec::with_capacity(program.functions.len());
    for (i, function) in program.functions.iter().enumerate() {
        functions.push(if changes.peek().is_some_and(|&(index, _)| index == i) {
            changes.next()?.1
        } else {
            function.clone()
        });
    }
    Some((
        Program {
            functions,
            types: program.types.clone(),
        },
        reused,
    ))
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
    let (next, reused) = body_candidate(project, previous, current, program, None)?;
    next.validate().ok()?;
    Some((next, reused))
}

fn body_candidate(
    project: &Project,
    previous: &Resolution,
    current: &Resolution,
    program: &Program,
    plan: Option<&declarations::Plan>,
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
    let origins = TypeOrigins::new(program);
    // Generated declarations may share a span. Record exact items in this
    // immutable resolution only. No address is dereferenced or retained by
    // another revision, and a different node always misses.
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
                if let ItemKind::Function {
                    body,
                    default_result,
                    ..
                } = &b.kind
                {
                    if header(b).is_some()
                        && !plan.is_some_and(|p| p.dirty.contains(&b.span))
                        && !origins.contains(body.span)
                        && !default_result
                            .as_ref()
                            .is_some_and(|e| origins.contains(e.span))
                    {
                        stable.insert(std::ptr::from_ref(b));
                    }
                }
                continue;
            }
            if !plan.is_some_and(|p| p.dirty.contains(&b.span)) && header(a)? != header(b)? {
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
    let (next, count) = trusted_body_candidate(project, current, |item, id| {
        if !stable.contains(&std::ptr::from_ref(item)) {
            return None;
        }
        let old = program.functions.get(id.0 as usize)?;
        (!registers_functions(old, &generated)).then(|| old.clone())
    })?;
    if next.types.len() != program.types.len()
        || !next.types.iter().zip(&program.types).all(|(a, b)| {
            a == b
                || (a.path == b.path
                    && a.span == b.span
                    && plan.is_some_and(|p| p.records.contains(&a.span)))
        })
        || next.functions.len() != program.functions.len()
        || !next.functions.iter().zip(&program.functions).all(|(a, b)| {
            a.path == b.path
                && (a.signature == b.signature
                    || (a.span == b.span && plan.is_some_and(|p| p.signatures.contains(&a.span))))
        })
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
    find: impl FnMut(&Item, FunctionId) -> Option<Function>,
) -> Option<(Program, usize)> {
    let (next, count) = trusted_body_candidate(project, current, find)?;
    next.validate().ok()?;
    Some((next, count))
}

fn trusted_body_candidate(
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
    let next =
        assemble_checked_project(project, current, typed, &Default::default(), reused).ok()?;
    Some((next, count))
}

/// A type instantiated on first use (for example the option returned by
/// `string.byte_at`) gets its ID and source location during type checking.
/// Recheck the body containing that origin to preserve registration order.
/// This filter complements the final ordered layout and validation checks.
pub struct TypeOrigins(Vec<(u32, usize)>);

impl TypeOrigins {
    pub fn new(program: &Program) -> Self {
        let mut positions: Vec<_> = program
            .types
            .iter()
            .map(|ty| (ty.span.source.0, ty.span.start))
            .collect();
        positions.sort_unstable();
        positions.dedup();
        Self(positions)
    }

    /// Check the syntax block span and any lazy default result expression.
    /// Signature types are registered even when checking the body is skipped.
    pub fn contains(&self, body: Span) -> bool {
        let start = (body.source.0, body.start);
        let i = self.0.partition_point(|&position| position < start);
        self.0
            .get(i)
            .is_some_and(|&(source, offset)| source == body.source.0 && offset < body.end)
    }
}

/// Generated function registrations must run in source order on the next
/// revision. Also filter body spans with [`TypeOrigins`] before storing IR.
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
