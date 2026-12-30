//! Trivia between declarations can shift each item by a different amount.
//! Only translate spans contained in a unique, byte-identical resolved item.
use super::*;
use memobits_diagnostics::{SourceId, Span};
use memobits_syntax::ItemKind;
use std::collections::HashMap;

struct Moves {
    ranges: HashMap<SourceId, Vec<(Span, usize)>>,
    replacements: HashMap<Span, memobits_ir::Function>,
}

impl Moves {
    fn between(
        previous: &Resolution,
        current: &Resolution,
        program: &Program,
        failed_local: &mut bool,
    ) -> Option<Self> {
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
            || modules.len() != current.modules.len()
            || !symbols.default_owners().is_empty()
            || !current.symbols.default_owners().is_empty()
            || symbols.len() != current.symbols.len()
            || symbols.references().len() != current.symbols.references().len()
        {
            return None;
        }
        let mut moves = Self {
            ranges: HashMap::new(),
            replacements: HashMap::new(),
        };
        let mut shifted = false;
        let mut functions = None;
        for (name, old) in modules {
            let new = current.modules.get(name)?;
            if old.id != new.id
                || old.path != new.path
                || old.qualified_overrides != new.qualified_overrides
                || old.syntax.items.len() != new.syntax.items.len()
            {
                return None;
            }
            let mut ranges = Vec::with_capacity(old.syntax.items.len());
            let mut ends = (0, 0);
            for (a, b) in old.syntax.items.iter().zip(&new.syntax.items) {
                let (x, y) = (a.span, b.span);
                if x.source != old.id
                    || y.source != new.id
                    || x.start < ends.0
                    || y.start < ends.1
                    || x.start >= x.end
                    || y.start >= y.end
                {
                    return None;
                }
                ends = (x.end, y.end);
                if old.text.get(x.start..x.end)? != new.text.get(y.start..y.end)? {
                    // Exclude the changed item's entire range from translation.
                    // Any foreign span pointing into its old body forces a retry.
                    // Avoid building a full index until a second edit needs it.
                    let function = if moves.replacements.is_empty() {
                        let mut matches = program.functions.iter().filter(|f| f.span == x);
                        let first = matches.next()?;
                        if matches.next().is_some() {
                            return None;
                        }
                        first
                    } else {
                        let index = functions.get_or_insert_with(|| {
                            let mut by_span = HashMap::new();
                            for function in &program.functions {
                                by_span
                                    .entry(function.span)
                                    .and_modify(|slot| *slot = None)
                                    .or_insert(Some(function));
                            }
                            by_span
                        });
                        index.get(&x).copied().flatten()?
                    };
                    let Some(rebuilt) = memobits_analysis::relower_shifted_local(a, b, function)
                    else {
                        // A changed header can still leave independent bodies usable.
                        // An isolated lowering error needs the normal diagnostic path.
                        *failed_local = memobits_analysis::shifted_local_eligible(a, b);
                        return None;
                    };
                    if moves.replacements.insert(x, rebuilt).is_some() {
                        return None;
                    }
                    shifted |= x.start != y.start || x.end != y.end;
                    continue;
                }
                if x.start != y.start {
                    // Both kinds of extension encode their byte offset in method names.
                    if matches!(
                        a.kind,
                        ItemKind::Extension { .. } | ItemKind::InherentExtension { .. }
                    ) || !a.matches_shifted(b)
                    {
                        return None;
                    }
                    shifted = true;
                } else if a != b {
                    return None;
                }
                ranges.push((x, y.start));
            }
            if moves.ranges.insert(old.id, ranges).is_some() {
                return None;
            }
        }
        if !shifted {
            return None;
        }
        for (a, b) in symbols.symbols().iter().zip(current.symbols.symbols()) {
            // Compare all declaration metadata by reference. Destructuring
            // forces new Symbol fields to be accounted for here.
            let memobits_resolve::Symbol {
                id,
                kind,
                package,
                module,
                canonical_module,
                name,
                span,
                public,
            } = a;
            let mut translated = *span;
            if let Some(function) = moves.replacements.get(span) {
                translated = function.span;
            } else {
                moves.apply(&mut translated)?;
            }
            if translated != b.span
                || *id != b.id
                || *kind != b.kind
                || *public != b.public
                || *package != b.package
                || *module != b.module
                || *canonical_module != b.canonical_module
                || *name != b.name
            {
                return None;
            }
        }
        for (a, b) in symbols
            .references()
            .iter()
            .zip(current.symbols.references())
        {
            let mut translated = *a;
            moves.apply(&mut translated.owner)?;
            moves.apply(&mut translated.span)?;
            if &translated != b {
                return None;
            }
        }
        Some(moves)
    }

    fn apply(&self, span: &mut Span) -> Option<()> {
        let ranges = self.ranges.get(&span.source)?;
        let index = ranges.partition_point(|(old, _)| old.start <= span.start);
        let (old, start) = ranges.get(index.checked_sub(1)?)?;
        if span.start >= span.end || span.end > old.end {
            return None;
        }
        span.start = start.checked_add(span.start - old.start)?;
        span.end = start.checked_add(span.end - old.start)?;
        Some(())
    }
}

pub(super) fn program(
    previous: &Resolution,
    current: &Resolution,
    old: &Program,
    failed_local: &mut bool,
) -> Option<(Program, usize, usize)> {
    // Generated helpers can share an origin and depend on registration order.
    if old.functions.iter().any(|f| f.path.name.contains('$')) {
        return None;
    }
    let mut moves = Moves::between(previous, current, old, failed_local)?;
    let mut next = Program {
        types: old.types.clone(),
        functions: Vec::with_capacity(old.functions.len()),
    };
    for ty in &mut next.types {
        moves.apply(&mut ty.span)?;
    }
    let mut count = 0;
    let reused = old.functions.len().checked_sub(moves.replacements.len())?;
    for function in &old.functions {
        if let Some(rebuilt) = moves.replacements.remove(&function.span) {
            next.functions.push(rebuilt);
            continue;
        }
        let original = function.span;
        let mut destination = original;
        moves.apply(&mut destination)?;
        count += usize::from(original != destination);
        // Most positions belong to this exact item. Reuse its verified
        // translation instead of searching the module again per operand.
        let mut function = function.clone();
        function.try_relocate(destination, |span| moves.apply(span))?;
        next.functions.push(function);
    }
    Some((next, count, reused))
}
