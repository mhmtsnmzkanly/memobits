//! Forward calls need the complete module's declarations. Only generated
//! state fields carry this private path, which source tokens cannot spell.
use super::*;
use std::collections::{BTreeMap, HashSet};

const SAVED: &str = "\0__taskCallResult";

pub(super) fn defer(ty: &mut Type, callee: &str, span: Span) {
    ty.path = vec![SAVED.into(), callee.into()];
    ty.span = span;
}

pub(in crate::parser) fn resolve_saved_calls(
    items: &mut [Item],
    diagnostics: &mut Vec<Diagnostic>,
) {
    if !items.iter().any(|item| {
        matches!(&item.kind, ItemKind::Type { name, .. }
        if name.starts_with("\0__taskStateOf"))
    }) {
        return;
    }
    // Grouped uses have already been expanded. Any second binding,
    // including an import alias, makes a name unsuitable for inference.
    // As in call checking, a declared function takes precedence over
    // an unqualified intrinsic. Intrinsics alone have no entry here.
    let mut names = BTreeMap::new();
    for item in items.iter() {
        let (name, result) = match &item.kind {
            ItemKind::Function {
                name,
                external: false,
                test: false,
                generic_parameters,
                result: Some(ty),
                return_source: None,
                ..
            } if generic_parameters.is_empty()
                && ty.path.len() == 1
                && ty.arguments.is_empty()
                && primitive(&ty.path[0]) =>
            {
                (name, Some(ty.path[0].clone()))
            }
            ItemKind::Function { name, .. }
            | ItemKind::Const { name, .. }
            | ItemKind::Type { name, .. }
            | ItemKind::Interface { name, .. } => (name, None),
            ItemKind::Use { alias, path, .. } => {
                let Some(name) = alias.as_ref().or_else(|| path.last()) else {
                    continue;
                };
                (name, None)
            }
            _ => continue,
        };
        names
            .entry(name.clone())
            .and_modify(|r| *r = None)
            .or_insert(result);
    }
    let mut reported = HashSet::new();
    for item in items {
        let ItemKind::Type {
            name,
            definition: TypeDefinition::Enum(variants),
            ..
        } = &mut item.kind
        else {
            continue;
        };
        if !name.starts_with("\0__taskStateOf") {
            continue;
        }
        for ty in variants.iter_mut().flat_map(|v| &mut v.payload) {
            let [marker, callee] = ty.path.as_slice() else {
                continue;
            };
            if marker != SAVED {
                continue;
            }
            let result = names
                .get(callee)
                .and_then(Option::as_ref)
                .filter(|name| !names.contains_key(*name));
            if result.is_none() && reported.insert(ty.span) {
                diagnostics.push(diagnostic(
                    2,
                    ty.span,
                    "bind this call before the await or cast its result to a primitive type",
                ));
            }
            ty.path = vec![result.cloned().unwrap_or_else(|| "u32".into())];
        }
    }
}

#[test]
fn incremental_edits_resolve_saved_results_like_a_fresh_parse() {
    let mut cache = ParsedSource::default();
    let prefix =
        "fn first() -> u32 { 1u32 } async fn task_value() -> u32 { side() + (await 1u32) }";
    for (suffix, valid) in [
        ("fn side() -> u32 { 1u32 }", true),
        ("fn side() -> Alias { 1u32 } type Alias = u32;", false),
        ("fn side() -> u32 { 1u32 } use x::{other as side};", false),
        ("fn side() -> u32 { 1u32 }", true),
    ] {
        let source = format!("{prefix} {suffix}");
        let (parsed, _) = cache.update(SourceId(0), &source);
        let cold = parse(SourceId(0), &source);
        assert_eq!(parsed.module, cold.module);
        assert_eq!(parsed.diagnostics, cold.diagnostics);
        assert_eq!(parsed.diagnostics.is_empty(), valid);
        for id in [127, 128, 0] {
            let (rebound, _) = cache.update(SourceId(id), &source);
            let expected = parse(SourceId(id), &source);
            assert_eq!(rebound.module, expected.module);
            assert_eq!(rebound.diagnostics, expected.diagnostics);
        }
    }
}

#[test]
fn incremental_intrinsic_shadowing_tracks_module_declarations() {
    let mut cache = ParsedSource::default();
    let prefix = "async fn job() -> u32 { swap(0u32, 1u32) + (await 1u32) }";
    for (suffix, valid) in [
        ("", false),
        ("fn swap(a:u32,b:u32)->u32 { a+b }", true),
        ("use helpers::{other as swap};", false),
        (
            "fn swap(a:u32,b:u32)->u32 { a+b } use helpers::{other as swap};",
            false,
        ),
        ("fn swap(a:u32,b:u32)->u32 { a+b }", true),
        ("", false),
    ] {
        let source = format!("{prefix} {suffix}");
        let (parsed, _) = cache.update(SourceId(0), &source);
        let cold = parse(SourceId(0), &source);
        assert_eq!(parsed.module, cold.module);
        assert_eq!(parsed.diagnostics, cold.diagnostics);
        assert_eq!(parsed.diagnostics.is_empty(), valid);
    }
}
