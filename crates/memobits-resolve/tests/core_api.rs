//! The frozen packages represent clients that still select explicit imports.
//! Compare signatures and layouts independently of implementation and order.
use memobits_core::library;
use memobits_diagnostics::SourceId;
use memobits_syntax::{
    core_module, format::syntax_fingerprint, parse, ItemKind, Module, ParseResult,
};

fn signatures(parsed: ParseResult) -> Vec<String> {
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let mut signatures = Vec::new();
    for mut item in parsed.module.items {
        match &mut item.kind {
            ItemKind::Function {
                public: true, body, ..
            } => {
                body.statements.clear();
                body.tail = None;
            }
            ItemKind::InherentExtension { methods, .. } => {
                methods.retain(|m| m.public);
                methods.sort_by(|a, b| a.name.cmp(&b.name));
                for method in methods {
                    method.body = None;
                }
            }
            ItemKind::Interface { .. } | ItemKind::Type { .. } => {}
            _ => continue,
        }
        signatures.push(syntax_fingerprint(&Module { items: vec![item] }));
    }
    signatures
}

#[test]
fn rust_core_preserves_collection_and_byte_signatures() {
    let id = SourceId(0);
    let mut expected = Vec::new();
    for text in [
        include_str!("../../memobits-cli/tests/fixtures/legacy-core/collections/src/api.mb"),
        include_str!("../../memobits-cli/tests/fixtures/legacy-core/byte_io/src/api.mb"),
    ] {
        expected.extend(signatures(parse(id, text)));
    }
    let mut actual = Vec::new();
    for module in &library::MODULES {
        actual.extend(signatures(core_module(id, module).1));
    }
    expected.sort();
    actual.sort();
    assert_eq!(expected.len(), actual.len());
    for (old, new) in expected.iter().zip(&actual) {
        assert_eq!(old, new);
    }
}
