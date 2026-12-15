//! Confine type diagnostics to the declarations they affect (F38).
//!
//! Diagnostic recovery lowers every function that is independent of the
//! failed declarations into IR, so that ownership analysis can still report
//! problems in them. A diagnostic poisons the innermost declaration that
//! contains it:
//!
//! - an error inside a function or method body poisons only that body;
//! - any other error (a signature, field, variant, impl header, interface,
//!   constant or import) poisons the declaration itself, and through its
//!   resolved references every dependent signature, transitively.
//!
//! Skip bodies using those declarations. Methods and operators depend on
//! the function selected by type checking, not the spelling of a member.
//! Skipped functions keep their IDs as unreachable placeholders. The
//! resulting program must still pass IR validation before it is analyzed.

use std::collections::{HashMap, HashSet};

use memobits_diagnostics::{Diagnostic, Span};
use memobits_ir::{FunctionId, Primitive, Signature, Type};
use memobits_resolve::Resolution;
use memobits_syntax::ItemKind;

use crate::types::{FunctionFacts, PathTarget, TypedModule};

/// Module name of the typed facts that stand in for functions without a
/// representable signature. No source module can have this name.
pub(super) const UNAVAILABLE_MODULE: &str = "\0unavailable";

/// One declaration that a diagnostic can poison.
struct Unit {
    span: Span,
    body: Option<Span>,
    /// Method declarations are separate units inside an extension.
    members: Vec<Span>,
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.source == inner.source && outer.start <= inner.start && inner.end <= outer.end
}

fn units(resolution: &Resolution) -> Vec<Unit> {
    let mut units = Vec::new();
    for source in resolution.modules.values() {
        for item in &source.syntax.items {
            let mut unit = Unit {
                span: item.span,
                body: None,
                members: Vec::new(),
            };
            match &item.kind {
                ItemKind::Function { body, .. } => unit.body = Some(body.span),
                ItemKind::Extension { methods, .. }
                | ItemKind::InherentExtension { methods, .. } => {
                    for method in methods {
                        unit.members.push(method.span);
                        units.push(Unit {
                            span: method.span,
                            body: method.body.as_ref().map(|body| body.span),
                            members: Vec::new(),
                        });
                    }
                }
                _ => {}
            }
            units.push(unit);
        }
    }
    units
}

/// Edges point from a declaration to its users. Header edges propagate
/// failure transitively, while body edges stop at the first caller.
#[derive(Default)]
struct Dependents {
    headers: Vec<Span>,
    bodies: Vec<Span>,
}

fn dependents(
    resolution: &Resolution,
    units: &[Unit],
    typed: &TypedModule,
) -> Option<(HashMap<Span, Dependents>, Dependents)> {
    let mut edges = HashMap::<Span, Dependents>::new();
    let mut bodies = HashMap::new();
    for unit in units {
        if !unit.members.is_empty() {
            edges
                .entry(unit.span)
                .or_default()
                .headers
                .extend(&unit.members);
        }
        if let Some(body) = unit.body {
            bodies.insert(unit.span, body);
        }
    }
    let mut missing = Dependents::default();
    let mut record = |target: Option<Span>, owner: Span, span: Span| {
        let users = match target {
            Some(target) => edges.entry(target).or_default(),
            None => &mut missing,
        };
        if bodies.get(&owner).is_some_and(|&body| contains(body, span)) {
            users.bodies.push(owner);
        } else {
            users.headers.push(owner);
        }
    };
    for usage in resolution.symbols.references() {
        let target = resolution.symbols.get(usage.target)?;
        record(Some(target.span), usage.owner, usage.span);
    }

    // Dispatch and contextual variants only acquire a target during type
    // checking. A closure lowers together with its enclosing function.
    let functions: HashMap<_, _> = typed.functions.iter().map(|f| (f.id, f)).collect();
    'functions: for fact in &typed.functions {
        let mut owner = fact;
        while let Some(info) = &owner.anonymous {
            // A failed outer closure can lack facts even after its children
            // were checked. Its placeholder will skip those children.
            let Some(parent) = functions.get(&info.parent) else {
                continue 'functions;
            };
            owner = parent;
        }
        // A malformed generic method can fail before a specialization ID
        // exists. The diagnostic points at the declaration, but the call
        // also lacks the facts needed by lowering.
        let mut expressions = HashMap::with_capacity(fact.expressions.len());
        for expression in &fact.expressions {
            if expression.failed {
                record(None, owner.span, expression.span);
            }
            expressions.insert(expression.id, expression.span);
        }
        let calls = fact
            .selected_calls
            .iter()
            .chain(&fact.selected_operators)
            .chain(&fact.selected_assignments)
            .map(|call| (call.expression, call.function))
            .chain(
                fact.path_uses
                    .iter()
                    .filter_map(|usage| match usage.target {
                        PathTarget::Function(id) => Some((usage.expression, id)),
                        _ => None,
                    }),
            );
        for (expression, id) in calls {
            let span = expressions.get(&expression).copied().unwrap_or(fact.span);
            record(functions.get(&id).map(|f| f.span), owner.span, span);
        }
        for usage in &fact.variant_uses {
            if let Some(ty) = usage.enum_id.and_then(|id| typed.types.get(id.0 as usize)) {
                if let Some(&span) = expressions.get(&usage.expression) {
                    record(Some(ty.span), owner.span, span);
                }
            }
        }
    }
    Some((edges, missing))
}

/// Prepare `typed` for diagnostic IR and return the functions to replace with
/// unreachable placeholders, or `None` when a diagnostic cannot be attributed
/// to a source declaration.
pub(super) fn poisoned_functions(
    resolution: &Resolution,
    typed: &mut TypedModule,
    diagnostics: &[Diagnostic],
) -> Option<HashSet<FunctionId>> {
    let units = units(resolution);
    let mut pending = Vec::new();
    let mut failed_bodies = HashSet::new();
    for diagnostic in diagnostics {
        let span = diagnostic.span?;
        let unit = units
            .iter()
            .filter(|unit| contains(unit.span, span))
            .min_by_key(|unit| unit.span.end - unit.span.start)?;
        if unit.body.is_some_and(|body| contains(body, span)) {
            failed_bodies.insert(unit.span);
        } else {
            pending.push(unit.span);
        }
    }

    let mut unavailable = HashSet::new();
    if !pending.is_empty() {
        let (edges, missing) = dependents(resolution, &units, typed)?;
        pending.extend(missing.headers);
        failed_bodies.extend(missing.bodies);
        while let Some(span) = pending.pop() {
            if unavailable.insert(span) {
                if let Some(users) = edges.get(&span) {
                    pending.extend(&users.headers);
                    failed_bodies.extend(&users.bodies);
                }
            }
        }
    }

    // A function whose own declaration failed keeps only its ID: its
    // signature may not be valid IR. Nothing that remains can call it.
    let mut skipped = HashSet::new();
    for fact in &mut typed.functions {
        if fact.anonymous.is_some() {
            continue;
        }
        if unavailable.contains(&fact.span) {
            make_unavailable(fact);
            skipped.insert(fact.id);
        } else if failed_bodies.contains(&fact.span) {
            skipped.insert(fact.id);
        }
    }
    fill_unavailable_functions(resolution, typed, &mut skipped)?;
    Some(skipped)
}

fn make_unavailable(fact: &mut FunctionFacts) {
    fact.source_module = UNAVAILABLE_MODULE.to_owned();
    fact.source_name = String::new();
    fact.specialization_key = None;
    fact.signature = Signature {
        parameters: Vec::new(),
        result: Box::new(Type::Primitive(Primitive::Unit)),
        borrowed_result_source: None,
    };
    fact.locals.clear();
    fact.expressions.clear();
    fact.anonymous_functions.clear();
}

/// Fill the IDs of functions without representable signatures with
/// unavailable placeholders, so that IDs stay in canonical program order.
/// Only skipped bodies can refer to such functions.
fn fill_unavailable_functions(
    resolution: &Resolution,
    typed: &mut TypedModule,
    skipped: &mut HashSet<FunctionId>,
) -> Option<()> {
    let template = typed
        .functions
        .iter()
        .find(|fact| fact.anonymous.is_none())?
        .clone();
    // Functions and methods that are not specialized receive the first IDs;
    // a trailing one without facts has no successor that reveals the gap.
    let declared = resolution
        .modules
        .values()
        .flat_map(|source| &source.syntax.items)
        .map(|item| match &item.kind {
            ItemKind::Function {
                generic_parameters, ..
            } => usize::from(generic_parameters.is_empty()),
            ItemKind::Extension { methods, .. } => methods
                .iter()
                .filter(|method| method.generic_parameters.is_empty())
                .count(),
            ItemKind::InherentExtension {
                methods,
                generic_parameters,
                ..
            } if generic_parameters.is_empty() => methods
                .iter()
                .filter(|method| method.generic_parameters.is_empty())
                .count(),
            _ => 0,
        })
        .sum::<usize>();
    let present: HashSet<u32> = typed.functions.iter().map(|fact| fact.id.0).collect();
    let count = typed
        .functions
        .iter()
        .map(|fact| fact.id.0 as usize + 1)
        .max()
        .unwrap_or(0)
        .max(declared);
    for id in 0..count as u32 {
        if present.contains(&id) {
            continue;
        }
        let mut fact = template.clone();
        fact.id = FunctionId(id);
        make_unavailable(&mut fact);
        typed.functions.push(fact);
        skipped.insert(FunctionId(id));
    }
    typed.functions.sort_by_key(|fact| fact.id.0);
    Some(())
}
