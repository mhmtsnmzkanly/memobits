//! Trivia between declarations can shift each item by a different amount.
//! Only translate spans contained in a unique, byte-identical resolved item.
use super::*;
use memobits_diagnostics::{SourceId, Span};
use memobits_syntax::ItemKind;
use std::collections::HashMap;

struct Moves {
    ranges: HashMap<SourceId, Vec<(Span, usize)>>,
    replacement: Option<(usize, memobits_ir::Function)>,
}

impl Moves {
    fn between(previous: &Resolution, current: &Resolution, program: &Program) -> Option<Self> {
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
            replacement: None,
        };
        let mut shifted = false;
        for (name, old) in modules {
            let new = current.modules.get(name)?;
            if old.id != new.id
                || old.path != new.path
                || old.qualified_overrides != new.qualified_overrides
                || old.syntax.items.len() != new.syntax.items.len()
            {
                return None;
            }
            let mut ranges = Vec::new();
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
                    if moves.replacement.is_some() || x.start != y.start || x.end == y.end {
                        return None;
                    }
                    let mut slots = program
                        .functions
                        .iter()
                        .enumerate()
                        .filter(|(_, f)| f.span == x);
                    let (slot, function) = slots.next()?;
                    if slots.next().is_some() {
                        return None;
                    }
                    let rebuilt = memobits_analysis::relower_shifted_local(a, b, function)?;
                    moves.replacement = Some((slot, rebuilt));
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
            let mut translated = a.clone();
            match &moves.replacement {
                Some((slot, f)) if a.span == program.functions[*slot].span => {
                    translated.span = f.span
                }
                _ => moves.apply(&mut translated.span)?,
            }
            if &translated != b {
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

    fn optional(&self, span: &mut Option<Span>) -> Option<()> {
        if let Some(value) = span {
            self.apply(value)?;
        }
        Some(())
    }
}

pub(super) fn program(
    previous: &Resolution,
    current: &Resolution,
    old: &Program,
) -> Option<(Program, usize, usize)> {
    // Generated helpers can share an origin and depend on registration order.
    if old.functions.iter().any(|f| f.path.name.contains('$')) {
        return None;
    }
    let mut moves = Moves::between(previous, current, old)?;
    let mut next = old.clone();
    for ty in &mut next.types {
        moves.apply(&mut ty.span)?;
    }
    let mut count = 0;
    let reused = old.functions.len() - usize::from(moves.replacement.is_some());
    for (index, function) in next.functions.iter_mut().enumerate() {
        if moves
            .replacement
            .as_ref()
            .is_some_and(|(slot, _)| *slot == index)
        {
            *function = moves.replacement.take()?.1;
            continue;
        }
        let original = function.span;
        moves.apply(&mut function.span)?;
        count += usize::from(original != function.span);
        for local in &mut function.locals {
            moves.apply(&mut local.span)?;
        }
        for block in &mut function.blocks {
            let mut valid = Some(());
            let mut translate = |operand: &mut memobits_ir::Operand| {
                valid = valid.and(moves.optional(&mut operand.span));
            };
            for instruction in &mut block.instructions {
                moves.optional(&mut instruction.span)?;
                instruction.kind.for_each_operand_mut(&mut translate);
            }
            moves.optional(&mut block.terminator.span)?;
            block.terminator.kind.for_each_operand_mut(translate);
            valid?;
        }
    }
    Some((next, count, reused))
}
