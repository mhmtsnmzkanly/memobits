mod common;

use common::Fixture;
use std::fs;

#[test]
fn fixed_root_round_trips_a_string_through_a_binary_package() {
    let fixture = Fixture::new("memobits-fixed-binary-echo");
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[build]\nalloc=false\n[export]\necho='api::echo'\n",
    );
    fixture.write(
        "codec/src/api.mb",
        "pub fn echo(value: string) -> string { value }\n",
    );
    let library = fixture.run(&[
        "build",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(library.status.success(), "{library:?}");

    fixture.write(
        "project.toml",
        "[package]\nname='app'\nentry='main::run'\n[build]\nalloc=false\n[dependencies.codec]\ntype='binary'\nsrc='codec.wasm'\nimport=['api::echo']\n",
    );
    fixture.write(
        "src/main.mb",
        "use codec::echo;\nfn run() -> i32 { let text := echo(\"şeker 🌍\"); if text.len() == 11 && text.starts_with(\"şeker 🌍\") { 42 } else { 0 } }\n",
    );
    let source_run = fixture.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");

    let build = fixture.run(&["build", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact_run = fixture.run(&["run", "app.wasm"]);
    assert!(artifact_run.status.success(), "{artifact_run:?}");
    assert_eq!(artifact_run.stdout, b"Result: i32(42)\n");
    let bytes = fs::read(fixture.0.join("app.wasm")).unwrap();
    assert!(!has_memory_grow(&bytes));
}

#[test]
fn fixed_root_rejects_growable_binary_package() {
    let fixture = Fixture::new("memobits-fixed-binary-growth");
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[export]\ncount='api::count'\n",
    );
    fixture.write(
        "codec/src/api.mb",
        "use alloc::List;\npub fn count() -> u32 { var values: List<u32> = []; values.push(1); values.len() }\n",
    );
    let library = fixture.run(&[
        "build",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(library.status.success(), "{library:?}");
    assert!(has_memory_grow(
        &fs::read(fixture.0.join("codec.wasm")).unwrap()
    ));

    fixture.write(
        "project.toml",
        "[package]\nname='app'\nentry='main::run'\n[build]\nalloc=false\n[dependencies.codec]\ntype='binary'\nsrc='codec.wasm'\nimport=['api::count']\n",
    );
    fixture.write(
        "src/main.mb",
        "use codec::count;\nfn run() -> i32 { count() as i32 }\n",
    );
    let output = fixture.run(&["run"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{output:?}");
    assert!(stderr.contains("build.alloc = false"), "{stderr}");
    assert!(stderr.contains("memory.grow"), "{stderr}");
}

#[test]
fn fixed_root_accepts_heap_free_binary_with_default_alloc_setting() {
    let fixture = Fixture::new("memobits-fixed-binary-heap-free");
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[export]\nanswer='api::answer'\n",
    );
    fixture.write("codec/src/api.mb", "pub fn answer() -> i32 { 42 }\n");
    let library = fixture.run(&[
        "build",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(library.status.success(), "{library:?}");
    assert!(!has_memory_grow(
        &fs::read(fixture.0.join("codec.wasm")).unwrap()
    ));

    fixture.write(
        "project.toml",
        "[package]\nname='app'\nentry='main::run'\n[build]\nalloc=false\n[dependencies.codec]\ntype='binary'\nsrc='codec.wasm'\nimport=['api::answer']\n",
    );
    fixture.write(
        "src/main.mb",
        "use codec::answer;\nfn run() -> i32 { answer() }\n",
    );
    let output = fixture.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");
}

#[test]
fn fixed_root_reports_source_package_policy_conflicts() {
    for external in [false, true] {
        let fixture = Fixture::new("memobits-fixed-source-conflict");
        let external_line = if external { "external=true\n" } else { "" };
        fixture.write(
            "project.toml",
            format!(
                "[package]\nname='app'\nentry='main::run'\n[build]\nalloc=false\n[dependencies.dep]\ntype='source'\nsrc='dep'\nimport=[]\n{external_line}"
            ),
        );
        fixture.write("src/main.mb", "fn run() -> i32 { 42 }\n");
        fixture.write(
            "dep/project.toml",
            "[package]\nname='dep'\n[build]\nalloc=true\n[export]\nvalue='api::value'\n",
        );
        fixture.write("dep/src/api.mb", "pub fn value() -> i32 { 1 }\n");

        let output = fixture.run(&["run"]);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success(), "{output:?}");
        assert!(stderr.contains("source package 'dep'"), "{stderr}");
        assert!(
            stderr.contains("conflicts with its parent's memory policy"),
            "{stderr}"
        );
    }
}

#[test]
fn fixed_root_builds_external_source_collection_with_fixed_memory() {
    let fixture = Fixture::new("memobits-fixed-source-list");
    fixture.write(
        "project.toml",
        "[package]\nname='app'\nentry='main::run'\n[build]\nalloc=false\n[dependencies.codec]\ntype='source'\nsrc='codec'\nimport=['api::count']\nexternal=true\n",
    );
    fixture.write(
        "src/main.mb",
        "use codec::count;\nfn run() -> i32 { count() as i32 }\n",
    );
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[export]\ncount='api::count'\n",
    );
    fixture.write(
        "codec/src/api.mb",
        "use alloc::List;\npub fn count() -> u32 { var values: List<u32> = List::with_capacity(20000); values.push(42); values.len() }\n",
    );

    let output = fixture.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(1)\n");
}

#[test]
fn fixed_root_checks_growable_modules_nested_in_bundled_packages() {
    let fixture = Fixture::new("memobits-fixed-nested-binary-growth");
    fixture.write(
        "inner/project.toml",
        "[package]\nname='inner'\nversion='1'\n[export]\ncount='api::count'\n",
    );
    fixture.write(
        "inner/src/api.mb",
        "use alloc::List;\npub fn count() -> u32 { var values: List<u32> = []; values.push(1); values.len() }\n",
    );
    let inner = fixture.run(&[
        "build",
        "--lib",
        "--project",
        "inner/project.toml",
        "--output",
        "inner.wasm",
    ]);
    assert!(inner.status.success(), "{inner:?}");
    let inner_bytes = fs::read(fixture.0.join("inner.wasm")).unwrap();
    assert!(has_memory_grow(&inner_bytes));

    fixture.write(
        "outer/project.toml",
        "[package]\nname='outer'\nversion='1'\n[build]\nalloc=false\n[export]\nanswer='api::answer'\n",
    );
    fixture.write("outer/src/api.mb", "pub fn answer() -> i32 { 42 }\n");
    let outer = fixture.run(&[
        "build",
        "--lib",
        "--project",
        "outer/project.toml",
        "--output",
        "outer.wasm",
    ]);
    assert!(outer.status.success(), "{outer:?}");
    let outer_bytes = fs::read(fixture.0.join("outer.wasm")).unwrap();
    let bundled = memobits_package_abi::append_bundled_dependency(
        &outer_bytes,
        "memobits:package:inner@1",
        &["count".to_owned()],
        &inner_bytes,
    )
    .unwrap();
    fixture.write("outer.wasm", bundled);

    fixture.write(
        "project.toml",
        "[package]\nname='app'\nentry='main::run'\n[build]\nalloc=false\n[dependencies.outer]\ntype='binary'\nsrc='outer.wasm'\nimport=['api::answer']\n",
    );
    fixture.write(
        "src/main.mb",
        "use outer::answer;\nfn run() -> i32 { answer() }\n",
    );
    let output = fixture.run(&["run"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{output:?}");
    assert!(stderr.contains("memobits:package:inner@1"), "{stderr}");
}

fn has_memory_grow(bytes: &[u8]) -> bool {
    wasmparser::Parser::new(0)
        .parse_all(bytes)
        .filter_map(Result::ok)
        .filter_map(|payload| match payload {
            wasmparser::Payload::CodeSectionEntry(body) => Some(body),
            _ => None,
        })
        .flat_map(|body| {
            body.get_operators_reader()
                .unwrap()
                .into_iter()
                .filter_map(Result::ok)
        })
        .any(|operator| matches!(operator, wasmparser::Operator::MemoryGrow { .. }))
}
