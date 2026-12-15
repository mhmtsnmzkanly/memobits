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
//!   names every declaration whose signature mentions it, transitively.
//!
//! Each body that mentions a poisoned name is skipped as well. Dependency is
//! approximated lexically: a name counts as mentioned when it occurs as an
//! identifier in the source text, and method names only after `.` or `::`.
//! The approximation may skip independent code but does not keep code that
//! refers to a failed declaration. Skipped functions keep their IDs as
//! unreachable placeholders and are never reported again. The resulting
//! program must still pass IR validation before it is analyzed.

use std::collections::HashSet;

use memobits_diagnostics::{Diagnostic, Span};
use memobits_ir::{FunctionId, Primitive, Signature, Type};
use memobits_resolve::Resolution;
use memobits_syntax::{ItemKind, TypeDefinition};

use crate::types::{FunctionFacts, TypedModule};

/// Module name of the typed facts that stand in for functions without a
/// representable signature. No source module can have this name.
pub(super) const UNAVAILABLE_MODULE: &str = "\0unavailable";

/// One declaration that a diagnostic can poison.
struct Unit {
    span: Span,
    body: Option<Span>,
    /// The span carried by typed facts of this declaration, if it is lowered.
    fact_span: Option<Span>,
    /// For an extension header: the units of its methods.
    members: Vec<usize>,
    /// Names other declarations use to refer to this one. Method names are
    /// prefixed with `.` and match only member and path references.
    names: Vec<String>,
    header: HashSet<String>,
    body_tokens: HashSet<String>,
}

fn contains(outer: Span, inner: Span) -> bool {
    outer.source == inner.source && outer.start <= inner.start && inner.end <= outer.end
}

/// Collect the identifiers of `text[span]` outside the `excluded` spans.
/// Member and path segments are also recorded with a `.` prefix. In a
/// declaration header, identifiers in binding position (`name:`) such as
/// parameter and field names are not references and are left out. Bodies
/// keep them, since an interpolation format such as `{value:5}` refers to
/// its name.
fn scan(text: &str, span: Span, excluded: &[Span], header: bool, out: &mut HashSet<String>) {
    let end = span.end.min(text.len());
    let mut index = span.start.min(end);
    while index < end {
        if let Some(skip) = excluded
            .iter()
            .find(|excluded| excluded.start <= index && index < excluded.end)
        {
            index = skip.end.max(index + 1);
            continue;
        }
        if !text.is_char_boundary(index) {
            index += 1;
            continue;
        }
        let Some(character) = text[index..].chars().next() else {
            break;
        };
        if !(character.is_alphabetic() || character == '_') {
            index += character.len_utf8();
            continue;
        }
        let start = index;
        while index < end {
            match text[index..].chars().next() {
                Some(c) if c.is_alphanumeric() || c == '_' => index += c.len_utf8(),
                _ => break,
            }
        }
        let word = &text[start..index];
        let before = text[..start].trim_end().as_bytes();
        if before.ends_with(b".") || before.ends_with(b"::") {
            out.insert(format!(".{word}"));
        }
        let after = text[index..].trim_start().as_bytes();
        let binding = after.first() == Some(&b':') && after.get(1) != Some(&b':');
        if !(header && binding) {
            out.insert(word.to_owned());
        }
    }
}

fn tokens(text: &str, span: Span, excluded: &[Span]) -> HashSet<String> {
    let mut out = HashSet::new();
    scan(text, span, excluded, true, &mut out);
    out
}

fn body_tokens(text: &str, span: Span) -> HashSet<String> {
    let mut out = HashSet::new();
    scan(text, span, &[], false, &mut out);
    out
}

fn units(resolution: &Resolution) -> Vec<Unit> {
    let mut units = Vec::new();
    for source in resolution.modules.values() {
        let text = source.text.as_str();
        for item in &source.syntax.items {
            let whole = || tokens(text, item.span, &[]);
            match &item.kind {
                ItemKind::Function { name, body, .. } => units.push(Unit {
                    span: item.span,
                    body: Some(body.span),
                    fact_span: Some(item.span),
                    members: Vec::new(),
                    names: vec![name.rsplit("::").next().unwrap_or(name).to_owned()],
                    header: tokens(text, item.span, &[body.span]),
                    body_tokens: body_tokens(text, body.span),
                }),
                ItemKind::Extension { methods, .. }
                | ItemKind::InherentExtension { methods, .. } => {
                    let method_spans: Vec<Span> = methods.iter().map(|m| m.span).collect();
                    let header = tokens(text, item.span, &method_spans);
                    let group = units.len();
                    units.push(Unit {
                        span: item.span,
                        body: None,
                        fact_span: None,
                        members: Vec::new(),
                        names: Vec::new(),
                        header: header.clone(),
                        body_tokens: HashSet::new(),
                    });
                    for method in methods {
                        let body = method.body.as_ref().map(|body| body.span);
                        let mut method_header = tokens(text, method.span, body.as_slice());
                        method_header.extend(header.iter().cloned());
                        let member = units.len();
                        units[group].members.push(member);
                        units.push(Unit {
                            span: method.span,
                            body,
                            fact_span: Some(method.span),
                            members: Vec::new(),
                            names: vec![format!(".{}", method.name)],
                            header: method_header,
                            body_tokens: body
                                .map(|body| body_tokens(text, body))
                                .unwrap_or_default(),
                        });
                    }
                }
                ItemKind::Interface { name, methods, .. } => units.push(Unit {
                    span: item.span,
                    body: None,
                    fact_span: None,
                    members: Vec::new(),
                    names: std::iter::once(name.clone())
                        .chain(methods.iter().map(|method| format!(".{}", method.name)))
                        .collect(),
                    header: whole(),
                    body_tokens: HashSet::new(),
                }),
                ItemKind::Type {
                    name, definition, ..
                } => {
                    let mut names = vec![name.clone()];
                    if let TypeDefinition::Enum(variants) = definition {
                        names.extend(variants.iter().map(|variant| variant.name.clone()));
                    }
                    units.push(Unit {
                        span: item.span,
                        body: None,
                        fact_span: None,
                        members: Vec::new(),
                        names,
                        header: whole(),
                        body_tokens: HashSet::new(),
                    });
                }
                ItemKind::Const { name, .. } => units.push(Unit {
                    span: item.span,
                    body: None,
                    fact_span: None,
                    members: Vec::new(),
                    names: vec![name.clone()],
                    header: whole(),
                    body_tokens: HashSet::new(),
                }),
                ItemKind::Use {
                    path, alias, group, ..
                } => {
                    units.push(Unit {
                        span: item.span,
                        body: None,
                        fact_span: None,
                        members: Vec::new(),
                        names: alias
                            .iter()
                            .chain(path.last())
                            .chain(group.iter().flat_map(|member| {
                                std::iter::once(&member.name).chain(&member.alias)
                            }))
                            .cloned()
                            .collect(),
                        header: whole(),
                        body_tokens: HashSet::new(),
                    })
                }
            }
        }
    }
    units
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
    let mut header_poisoned = vec![false; units.len()];
    let mut body_poisoned = vec![false; units.len()];
    for diagnostic in diagnostics {
        let span = diagnostic.span?;
        // Poison the innermost declarations; a default interface method can
        // be shared by several extensions with the same span.
        let innermost = units
            .iter()
            .filter(|unit| contains(unit.span, span))
            .map(|unit| unit.span.end - unit.span.start)
            .min()?;
        for (index, unit) in units.iter().enumerate() {
            if !contains(unit.span, span) || unit.span.end - unit.span.start != innermost {
                continue;
            }
            if unit.body.is_some_and(|body| contains(body, span)) {
                body_poisoned[index] = true;
            } else {
                header_poisoned[index] = true;
            }
        }
    }

    // A failed declaration fails every declaration whose signature mentions
    // one of its names, transitively.
    let mut names = HashSet::new();
    let mut named = vec![false; units.len()];
    loop {
        let mut changed = false;
        for index in 0..units.len() {
            if !header_poisoned[index]
                && units[index]
                    .header
                    .iter()
                    .any(|token| names.contains(token))
            {
                header_poisoned[index] = true;
            }
            if header_poisoned[index] {
                for &member in &units[index].members {
                    header_poisoned[member] = true;
                }
                if !named[index] {
                    named[index] = true;
                    names.extend(units[index].names.iter().cloned());
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (index, unit) in units.iter().enumerate() {
        if unit.body_tokens.iter().any(|token| names.contains(token)) {
            body_poisoned[index] = true;
        }
    }

    let spans = |poisoned: &[bool]| -> HashSet<Span> {
        units
            .iter()
            .zip(poisoned)
            .filter(|(_, poisoned)| **poisoned)
            .filter_map(|(unit, _)| unit.fact_span)
            .collect()
    };
    let unavailable = spans(&header_poisoned);
    let failed_bodies = spans(&body_poisoned);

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

#[cfg(test)]
mod tests {
    use super::*;
    use memobits_diagnostics::SourceId;

    fn span(start: usize, end: usize) -> Span {
        Span {
            source: SourceId(0),
            start,
            end,
        }
    }

    #[test]
    fn scan_records_references_and_member_names() {
        let text = "fn f(value: Bad) { let x := value.size(); Type::make(x) }";
        let found = tokens(text, span(0, text.len()), &[]);
        for expected in ["Bad", "value", ".size", "Type", ".make", "make"] {
            assert!(found.contains(expected), "{expected}: {found:?}");
        }
        // The header excludes the body; a parameter name in binding position
        // is not a reference.
        let body = span(text.find('{').unwrap(), text.len());
        let header = tokens(text, span(0, text.len()), &[body]);
        assert!(header.contains("Bad"), "{header:?}");
        assert!(!header.contains("value"), "{header:?}");
        assert!(!header.contains(".size"), "{header:?}");
    }
}
