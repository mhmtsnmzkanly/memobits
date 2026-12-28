//! Strict same-location declaration edits. A source reference can matter
//! even when the old call was folded away or never reached the IR.
use super::*;
use memobits_resolve::{SymbolId, SymbolKind};
use memobits_syntax::{Access as SyntaxAccess, Field, TypeDefinition};

pub(super) struct Plan {
    pub(super) signatures: HashSet<Span>,
    pub(super) records: HashSet<Span>,
    pub(super) dirty: HashSet<Span>,
    pub(super) isolated: bool,
}

// Type analysis can expand an import which name collection recorded
// literally, or retain a module path which collection expanded as an alias.
// Include intermediate module prefixes even when they have no source file.
// Collect both package-local and fully qualified spellings.
fn module_prefixes(current: &Resolution) -> Option<HashSet<&str>> {
    let mut prefixes = HashSet::new();
    for module in current.modules.keys() {
        let local = current
            .module_namespaces
            .get(module)
            .and_then(|namespace| module.strip_prefix(namespace.as_str()))
            .and_then(|tail| tail.strip_prefix("::"))
            .unwrap_or(module);
        for path in [module.as_str(), local] {
            prefixes.insert(path);
            prefixes.extend(path.match_indices("::").map(|(i, _)| &path[..i]));
        }
        // A built-in constructor in call position can be a user function
        // in value position. Name collection skips these built-in paths.
        if memobits_syntax::templates::lookup_applied(&[local.to_owned()]).is_some()
            || memobits_syntax::BUILTIN_ASSOCIATED_FUNCTIONS
                .iter()
                .any(|(ty, _)| *ty == local)
        {
            return None;
        }
    }
    if current
        .module_preludes
        .values()
        .flatten()
        .any(|(alias, target)| {
            prefixes.contains(alias.as_str())
                || prefixes.contains(target.trim_start_matches("self::"))
        })
    {
        return None;
    }
    Some(prefixes)
}

impl Plan {
    pub(super) fn new(current: &Resolution, edits: &[Change<'_>]) -> Option<Self> {
        let mut plan = Self {
            signatures: HashSet::new(),
            records: HashSet::new(),
            dirty: HashSet::new(),
            isolated: true,
        };
        let mut roots = HashSet::new();
        for edit in edits {
            let (name, kind) = match (&edit.before.kind, &edit.after.kind) {
                (ItemKind::Function { .. }, ItemKind::Function { .. }) => {
                    let name = changed_signature(*edit)?;
                    plan.signatures.insert(edit.after.span);
                    (name, SymbolKind::Function)
                }
                (ItemKind::Type { .. }, ItemKind::Type { .. }) => {
                    let name = changed_record(*edit)?;
                    plan.records.insert(edit.after.span);
                    (name, SymbolKind::Type)
                }
                _ => return None,
            };
            let symbol = current.symbols.lookup_symbol(edit.module, name)?;
            if symbol.kind != kind
                || symbol.span != edit.after.span
                || !plain_name(name)
                || !plan.dirty.insert(symbol.span)
            {
                return None;
            }
            roots.insert(symbol.id);
        }
        // Follow uses at the source level. A named record may reach a
        // caller via an inferred result or an implicitly typed argument.
        // Stop at a closed scalar signature. Methods and generic users
        // can affect dispatch elsewhere: retry normally.
        // Generated items may have identical spans, even under different
        // names. Neither root nor dependent lookups may choose a winner.
        let prefixes = module_prefixes(current)?;
        let mut owners = HashMap::new();
        for (module, source) in &current.modules {
            for item in &source.syntax.items {
                match &item.kind {
                    ItemKind::Type { name, .. } if prefixes.contains(name.as_str()) => return None,
                    ItemKind::Use { path, alias, .. }
                        if path.len() > 1
                            && (prefixes
                                .contains(path.join("::").trim_start_matches("self::"))
                                || prefixes.contains(alias.as_ref().or(path.last())?.as_str())) =>
                    {
                        return None
                    }
                    _ => {}
                }
                owners
                    .entry(item.span)
                    .and_modify(|owner| *owner = None)
                    .or_insert(Some((module, item)));
            }
        }
        for span in &plan.dirty {
            (*owners.get(span)?)?;
        }
        let mut users: HashMap<SymbolId, Vec<Span>> = HashMap::new();
        for reference in current.symbols.references() {
            if plan.dirty.contains(&reference.owner) {
                // A shadowed primitive spelling is not a scalar proof.
                return None;
            }
            users
                .entry(reference.target)
                .or_default()
                .push(reference.owner);
        }
        // Parameter defaults are checked without preceding parameters in
        // scope. Copies inserted at call sites may bind in a different
        // module. Recheck both owners even when a source edge is absent.
        let mut pending: Vec<_> = roots.into_iter().map(Some).collect();
        if !current.symbols.default_owners().is_empty() {
            pending.push(None);
            plan.isolated = false;
        }
        while let Some(edge) = pending.pop() {
            let (changed, dependents) = match edge {
                Some(id) => (
                    Some(current.symbols.get(id)?),
                    users.get(&id).map_or(&[][..], Vec::as_slice),
                ),
                None => (None, current.symbols.default_owners()),
            };
            for &span in dependents {
                if !plan.dirty.insert(span) {
                    continue;
                }
                let (module, item) = (*owners.get(&span)?)?;
                if let ItemKind::Type {
                    name,
                    definition: TypeDefinition::Alias(target),
                    generic_parameters,
                    bounds,
                    base: None,
                    ..
                } = &item.kind
                {
                    let alias = current.symbols.lookup_symbol(module, name)?;
                    if alias.span != span
                        || alias.kind != SymbolKind::Type
                        || !plain_name(name)
                        || !generic_parameters.is_empty()
                        || !bounds.is_empty()
                        || !target.arguments.is_empty()
                    {
                        return None;
                    }
                    plan.isolated = false;
                    pending.push(Some(alias.id));
                    continue;
                }
                let ItemKind::Function {
                    constant: false,
                    external: false,
                    test: false,
                    name,
                    generic_parameters,
                    bounds,
                    parameters,
                    result,
                    return_source: None,
                    default_result: None,
                    body,
                    ..
                } = &item.kind
                else {
                    return None;
                };
                let owner = current.symbols.lookup_symbol(module, name)?;
                if !plain_name(name)
                    || owner.span != span
                    || owner.kind != SymbolKind::Function
                    || !generic_parameters.is_empty()
                    || !bounds.is_empty()
                {
                    return None;
                }
                // Moving a whole record straight from input to output
                // cannot observe any of its members. Its TypeId and the
                // entire typed body stay identical. Still follow its uses.
                plan.isolated &= changed.is_some_and(|changed| changed.kind == SymbolKind::Type
                    && changed.module == *module
                    && matches!(parameters.as_slice(), [p]
                        if p.default.is_none() && p.access == SyntaxAccess::Owned && nominal(&p.ty, &changed.name)
                        && result.as_ref().is_some_and(|r| nominal(r, &changed.name))
                        && body.statements.is_empty()
                        && matches!(body.tail.as_deref().map(|e| &e.kind),
                            Some(ExprKind::Path(path)) if path.as_slice() == [p.name.as_str()])));
                if !parameters.iter().all(|p| scalar(&p.ty)) || !result.as_ref().is_none_or(scalar)
                {
                    pending.push(Some(owner.id));
                }
            }
        }
        Some(plan)
    }

    /// Rebuild only self-contained definitions. No generated helper or
    /// registration can come from a primitive calculation or scalar record.
    pub(super) fn replace(
        &self,
        edits: &[Change<'_>],
        program: &Program,
    ) -> Option<(Program, usize)> {
        let functions: Vec<_> = edits
            .iter()
            .copied()
            .filter(|e| self.signatures.contains(&e.after.span))
            .collect();
        let (mut next, reused) = if functions.is_empty() {
            (program.clone(), program.functions.len())
        } else {
            replace_functions(program, lower_locals(&functions, program, true)?)?
        };
        for edit in edits
            .iter()
            .filter(|e| self.records.contains(&e.after.span))
        {
            let ItemKind::Type { name, .. } = &edit.after.kind else {
                return None;
            };
            let mut slots = next
                .types
                .iter_mut()
                .filter(|t| t.span == edit.after.span && t.path.name == *name);
            let slot = slots.next()?;
            if slots.next().is_some() {
                return None;
            }
            let replacement = lower_module(
                &Module {
                    items: vec![edit.after.clone()],
                },
                &slot.path.package,
                &slot.path.module,
            )
            .ok()?;
            let [record] = replacement.types.as_slice() else {
                return None;
            };
            if !replacement.functions.is_empty()
                || record.path != slot.path
                || record.span != slot.span
                || !matches!(slot.kind, TypeDefKind::Struct { .. })
            {
                return None;
            }
            *slot = record.clone();
        }
        Some((next, reused))
    }
}

fn plain_name(name: &str) -> bool {
    !name.contains([':', '$', '\0'])
}

fn nominal(ty: &memobits_syntax::Type, name: &str) -> bool {
    ty.arguments.is_empty() && ty.path.as_slice() == [name]
}

fn changed_signature<'a>(edit: Change<'a>) -> Option<&'a str> {
    let ItemKind::Function {
        name,
        parameters,
        result,
        ..
    } = &edit.before.kind
    else {
        return None;
    };
    let ItemKind::Function {
        name: new_name,
        parameters: new_params,
        result: new_result,
        ..
    } = &edit.after.kind
    else {
        return None;
    };
    if name != new_name
        || !eligible(edit.before)
        || !eligible(edit.after)
        || parameters.len() != new_params.len()
        || !parameters.iter().zip(new_params).all(|(a, b)| {
            a.span == b.span && a.name == b.name && a.mutable == b.mutable && a.ty.span == b.ty.span
        })
        || result.as_ref().map(|r| r.span) != new_result.as_ref().map(|r| r.span)
        || (parameters == new_params && result == new_result)
    {
        return None;
    }
    Some(name)
}

fn record(item: &Item) -> Option<(&str, &[Field])> {
    let ItemKind::Type {
        public: _,
        name,
        generic_parameters,
        bounds,
        definition: TypeDefinition::Struct(fields),
        base: None,
    } = &item.kind
    else {
        return None;
    };
    (generic_parameters.is_empty()
        && bounds.is_empty()
        && fields
            .iter()
            .all(|f| f.default.is_none() && f.default_helper.is_none() && scalar(&f.ty)))
    .then_some((name, fields))
}

fn changed_record<'a>(edit: Change<'a>) -> Option<&'a str> {
    let (name, fields) = record(edit.before)?;
    let (new_name, new_fields) = record(edit.after)?;
    (name == new_name
        && fields.len() == new_fields.len()
        && fields.iter().zip(new_fields).all(|(a, b)| {
            a.span == b.span && a.name == b.name && a.public == b.public && a.ty.span == b.ty.span
        }))
    .then_some(name)
}
