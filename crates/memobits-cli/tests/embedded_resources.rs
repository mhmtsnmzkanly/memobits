//! End-to-end checks for compile-time resources.
mod common;
use common::Fixture;
use std::fs;

#[test]
fn resources_are_pooled_rebuilt_and_independent_of_sources() {
    let f = Fixture::new("embedded-resources");
    f.write(
        "project.toml",
        "[package]\nname='embedded'\n[host.cli]\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        r#"
fn main() -> i32 {
    let first := embed_bytes("asset.bin");
    let second := embed_bytes("asset.bin");
    let empty := embed_bytes("empty.bin");
    let text := embed_text("text.txt");
    assert(first.len() == second.len());
    assert(empty.len() == 0);
    assert(text.len() == 2);
    assert((first.byte_at(0) ?? 1) == 0);
    assert((second.byte_at(1) ?? 0) == 255);
    first.len() as i32
}
"#,
    );
    let asset = f.0.join("asset.bin");
    let mut bytes = vec![42; 2 * 1024 * 1024];
    bytes[0] = 0;
    bytes[1] = 255;
    fs::write(&asset, &bytes).unwrap();
    fs::write(f.0.join("empty.bin"), []).unwrap();
    fs::write(f.0.join("text.txt"), "é").unwrap();
    let build = || {
        let out = f.run(&["build", "--core", "--output", "embedded.wasm"]);
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        fs::read(f.0.join("embedded.wasm")).unwrap()
    };
    let first = build();
    assert_eq!(first, build());
    assert!(
        first.len() < bytes.len() + 256 * 1024,
        "resource was duplicated"
    );
    bytes.push(9);
    fs::write(&asset, bytes).unwrap();
    let changed = build();
    assert_ne!(first, changed);
    fs::remove_file(asset).unwrap();
    fs::remove_file(f.0.join("empty.bin")).unwrap();
    fs::remove_file(f.0.join("text.txt")).unwrap();
    let out = f.run(&["run", "embedded.wasm"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("i32(2097153)"));
}

#[test]
fn invalid_resources_are_compile_errors() {
    let f = Fixture::new("invalid-embedded-resources");
    f.write(
        "project.toml",
        "[package]\nname='embedded'\n[host.cli]\nentry='app::main'\n",
    );
    fs::write(f.0.join("invalid.bin"), [255]).unwrap();
    for (expression, message) in [
        ("embed_text(\"invalid.bin\")", "not valid UTF-8"),
        ("embed_bytes(\"missing.bin\")", "cannot be found"),
        ("embed_bytes(\"../secret\")", "relative"),
        ("embed_bytes(\"C:/secret\")", "portable"),
        ("embed_bytes(path)", "string literal"),
    ] {
        f.write(
            "src/app.mb",
            format!(
                "fn main() -> i32 {{ let path := \"invalid.bin\"; let value := {expression}; 0 }}"
            ),
        );
        let out = f.run(&["check"]);
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(message),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn descriptors_are_copyable_internal_values_without_raw_access() {
    let f = Fixture::new("static-descriptors");
    f.write(
        "project.toml",
        "[package]\nname='static-data'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("text.txt", "hello");
    f.write(
        "src/main.mb",
        r#"
fn bytes() -> EmbeddedBytes { embed_bytes("text.txt") }
fn size(data: EmbeddedBytes) -> u32 { data.len() }
fn main() -> i32 {
    let a := bytes();
    let b := a;
    var text := embed_text("text.txt");
    text.push_str("!");
    assert(text.len() == 6);
    assert(embed_text("text.txt").len() == 5);
    assert(size(a) == 5);
    assert(size(a) == size(b));
    assert(b.byte_at(5).is_none());
    assert(bytes().byte_at(0xFFFFFFFF).is_none());
    (a.byte_at(0) ?? 0) as i32
}
"#,
    );
    let out = f.run(&["run"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "Result: i32(104)"
    );
    for rejected in [
        "let a: EmbeddedBytes = 0;",
        "let s: string = a;",
        "a[0] = 1;",
        "let ptr := a as i32;",
        "let r := a.share();",
        "let ch := a.scalar_at(0);",
    ] {
        let source = if rejected.starts_with("let a:") {
            rejected.to_owned()
        } else {
            format!("var a := embed_bytes(\"text.txt\"); {rejected}")
        };
        f.write("src/main.mb", format!("fn main() -> i32 {{ {source} 0 }}"));
        let out = f.run(&["check"]);
        assert!(!out.status.success(), "{source}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("error[TE"),
            "{out:?}"
        );
    }
    f.write(
        "src/main.mb",
        "fn main() -> EmbeddedBytes { embed_bytes(\"text.txt\") }",
    );
    let out = f.run(&["build", "--core"]);
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("ABI"),
        "{out:?}"
    );
}

#[test]
fn locks_cover_assets_relative_to_the_declaring_source_package() {
    let f = Fixture::new("embedded-package");
    f.write("project.toml", "[package]\nname='consumer'\n[host.cli]\nentry='main::main'\n[dependencies.data]\ntype='source'\npath='lib'\nimport=[]\n");
    f.write(
        "lib/project.toml",
        "[package]\nname='library'\nversion='0.1.0'\n[exports]\nvalue='api::value'\n",
    );
    f.write(
        "lib/src/api.mb",
        "pub fn value() -> i32 { (embed_bytes(\"asset\").byte_at(0) ?? 0) as i32 }",
    );
    f.write(
        "src/main.mb",
        "use data::value; fn main() -> i32 { value() + (embed_text(\"asset\").len() as i32) }",
    );
    f.write("asset", "ab");
    f.write("lib/asset", [40]);
    let lock = || {
        let out = f.run(&["lock"]);
        assert!(out.status.success(), "{out:?}");
    };
    let check = |expected| {
        let out = f.run(&["run", "--locked"]);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            format!("Result: i32({expected})")
        );
    };
    lock();
    check(42);
    f.write("lib/asset", [41]);
    assert!(!f.run(&["lock", "--check"]).status.success());
    assert!(!f.run(&["run", "--locked"]).status.success());
    lock();
    check(43);
    f.write("asset", "xy");
    assert!(!f.run(&["lock", "--check"]).status.success());
}

#[test]
fn existing_source_declarations_keep_their_meaning() {
    let f = Fixture::new("embedded-shadow");
    f.write(
        "project.toml",
        "[package]\nname='shadow'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
type EmbeddedBytes { value: i32 }
fn embed_bytes(path: string) -> EmbeddedBytes { EmbeddedBytes { value: 40 } }
fn main() -> i32 {
    let embed_text := fn(path: string) -> i32 { 2 };
    let data: EmbeddedBytes = embed_bytes("absent");
    data.value + embed_text("../absent")
}
"#,
    );
    let lock = f.run(&["lock"]);
    assert!(lock.status.success(), "{lock:?}");
    let out = f.run(&["run", "--locked"]);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "Result: i32(42)"
    );
}
