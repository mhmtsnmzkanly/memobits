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
    // The frozen clients predate scoped IntMap access (b4342e45).
    // Include its two public signatures in the expected extension while
    // continuing to compare every other signature and layout in full.
    let collections =
        include_str!("../../memobits-cli/tests/fixtures/legacy-core/collections/src/api.mb");
    let extension = "pub type IntMap<V> { entries: List<MapEntry<V>> } extend {";
    assert_eq!(collections.matches(extension).count(), 1);
    let collections = collections.replacen(
        extension,
        &format!(
            "{extension}
    pub fn read<R>(borrow self, key: u32, reader: borrow fn(borrow V) -> R) -> R? {{ None }}
    pub fn update<R>(share self, key: u32, writer: borrow fn(share V) -> R) -> R? {{ None }}
"
        ),
        1,
    );
    // The frozen ByteView predates find, slice and is_empty.
    let byte_io = include_str!("../../memobits-cli/tests/fixtures/legacy-core/byte_io/src/api.mb");
    let extension = "pub type ByteView<const N: u32> { start: u32, end: u32 } extend {";
    assert_eq!(byte_io.matches(extension).count(), 1);
    let byte_io = byte_io.replacen(
        extension,
        &format!(
            "{extension}
    pub fn slice(borrow self, start: u32, end: u32) -> Self? {{ None }}
    pub fn is_empty(borrow self) -> bool {{ false }}
    pub fn find(borrow self, bytes: borrow array<u8, N>, needle: u8) -> u32? {{ None }}
    pub fn copy_to<const M: u32>(borrow self, bytes: borrow array<u8, N>, destination: share array<u8, M>, offset: u32) -> bool {{ false }}
    pub fn matches<const M: u32>(borrow self, bytes: borrow array<u8, N>, other: borrow array<u8, M>, offset: u32) -> bool {{ false }}
"
        ),
        1,
    );
    let embedded = r#"
pub type EmbeddedByteView { start: u32, end: u32 } extend {
    pub fn all(bytes: EmbeddedBytes) -> Self { self }
    pub fn new(bytes: EmbeddedBytes, start: u32, end: u32) -> Self? { None }
    pub fn len(borrow self) -> u32 { 0 }
    pub fn is_empty(borrow self) -> bool { false }
    pub fn slice(borrow self, start: u32, end: u32) -> Self? { None }
    pub fn get(borrow self, bytes: EmbeddedBytes, index: u32) -> u8? { None }
    pub fn copy_to<const N: u32>(borrow self, bytes: EmbeddedBytes, destination: share array<u8, N>, offset: u32) -> bool { false }
    pub fn matches<const N: u32>(borrow self, bytes: EmbeddedBytes, other: borrow array<u8, N>, offset: u32) -> bool { false }
}
"#;
    for text in [collections.as_str(), byte_io.as_str(), embedded] {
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
