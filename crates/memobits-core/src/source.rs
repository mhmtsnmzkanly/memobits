//! Memobits implementations compiled only when resolution selects their types.
//! Internal paths cannot collide with user module paths.

use std::sync::LazyLock;

pub const COLLECTIONS: &str = "$core_collections";

pub struct Module {
    pub path: &'static str,
    pub label: &'static str,
    pub names: &'static [&'static str],
    pub source: &'static str,
}

// Keep the basic and custom-key collections independently loadable. Explicit
// package users compile the same source as a single ordinary module.
pub static MODULES: LazyLock<[Module; 3]> = LazyLock::new(|| {
    let (basic, keys) = include_str!("../../../libraries/collections/src/api.mb")
        .split_once("// Core key collections.")
        .expect("missing Core key collections boundary");
    [
        Module {
            path: COLLECTIONS,
            label: "Core collections",
            names: &["Queue", "IntSet", "IntMap", "Map", "Set"],
            source: basic,
        },
        Module {
            path: "$core_keys",
            label: "Core key collections",
            names: &[
                "KeyIdentity",
                "KeySet",
                "KeyMap",
                "KeyEquality",
                "EqSet",
                "EqMap",
            ],
            source: keys,
        },
        Module {
            path: "$core_byte_io",
            label: "Core byte I/O",
            names: &["ByteView", "ByteCursor"],
            source: include_str!("../../../libraries/byte_io/src/api.mb"),
        },
    ]
});

pub fn lookup(path: &str) -> Option<&'static Module> {
    MODULES.iter().find(|module| module.path == path)
}

pub fn split(path: &str) -> Option<(&'static Module, &str)> {
    let (module, item) = path.split_once("::")?;
    Some((lookup(module)?, item))
}
