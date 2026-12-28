mod common;
#[path = "fixtures/workloads/mod.rs"]
mod workloads;

use common::Fixture;
use std::fs;

#[test]
fn fixed_root_round_trips_a_string_through_a_binary_package() {
    let fixture = Fixture::new("memobits-fixed-binary-echo");
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[host.cli]\nallocator='fixed'\n[exports]\necho='api::echo'\n",
    );
    fixture.write(
        "codec/src/api.mb",
        "pub fn echo(value: string) -> string { value }\n",
    );
    let library = fixture.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(library.status.success(), "{library:?}");

    fixture.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo']\n",
    );
    fixture.write(
        "src/main.mb",
        "use codec::echo;\nfn run() -> i32 { let text := echo(\"şeker 🌍\"); if text.len() == 11 && text.starts_with(\"şeker 🌍\") { 42 } else { 0 } }\n",
    );
    check_component_echo(&fixture, b"Result: i32(42)\n");
    let source_run = fixture.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");

    let build = fixture.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact_run = fixture.run(&["run", "app.wasm"]);
    assert!(artifact_run.status.success(), "{artifact_run:?}");
    assert_eq!(artifact_run.stdout, b"Result: i32(42)\n");
    let bytes = fs::read(fixture.0.join("app.wasm")).unwrap();
    assert_fixed_layout(&bytes, 1);
    let dependencies = memobits_package_abi::bundled_dependencies(&bytes).unwrap();
    assert_eq!(dependencies.len(), 1);
    assert_fixed_layout(&dependencies[0].wasm, 1);
    #[cfg(feature = "wasmtime")]
    assert_artifact_result(&fixture, "wasmtime", 42);

    fixture.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo']\nexternal=true\n",
    );
    check_fixed_sidecar(&fixture, 42, 1);
}

fn assert_fixed_layout(bytes: &[u8], expected_memories: usize) {
    let mut memories = 0;
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::MemorySection(section) = payload.unwrap() {
            for memory in section {
                let memory = memory.unwrap();
                assert_eq!(memory.maximum, Some(memory.initial));
                memories += 1;
            }
        }
    }
    assert_eq!(memories, expected_memories);
    assert!(!has_memory_grow(bytes));
}

fn assert_artifact_result(fixture: &Fixture, command: &str, expected: i32) {
    let output = fixture.run(&["run", "--engine", command, "app.wasm"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        output.stdout,
        format!("Result: i32({expected})\n").as_bytes()
    );
}

fn check_fixed_sidecar(fixture: &Fixture, expected: i32, root_memories: usize) {
    let built = fixture.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(built.status.success(), "{built:?}");
    for (file, memories) in [
        ("app.wasm", root_memories),
        ("app.wasm.dependencies/dependency-0000.wasm", 1),
    ] {
        assert_fixed_layout(&fs::read(fixture.0.join(file)).unwrap(), memories);
    }
    assert_artifact_result(fixture, "wasmi", expected);
    #[cfg(feature = "wasmtime")]
    assert_artifact_result(fixture, "wasmtime", expected);
}

#[test]
fn fixed_root_rejects_growable_binary_package() {
    let fixture = Fixture::new("memobits-fixed-binary-growth");
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[exports]\ncount='api::count'\n",
    );
    fixture.write(
        "codec/src/api.mb",
        "use alloc::List;\npub fn count() -> u32 { var values: List<u32> = []; values.push(1); values.len() }\n",
    );
    let library = fixture.run(&[
        "build",
        "--core",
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
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::count']\n",
    );
    fixture.write(
        "src/main.mb",
        "use codec::count;\nfn run() -> i32 { count() as i32 }\n",
    );
    let output = fixture.run(&["run"]);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(!output.status.success(), "{output:?}");
    assert!(stderr.contains("fixed allocator"), "{stderr}");
    assert!(stderr.contains("memory.grow"), "{stderr}");
}

#[test]
fn fixed_root_accepts_heap_free_binary_with_default_alloc_setting() {
    let fixture = Fixture::new("memobits-fixed-binary-heap-free");
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[exports]\nanswer='api::answer'\n",
    );
    fixture.write("codec/src/api.mb", "pub fn answer() -> i32 { 42 }\n");
    let library = fixture.run(&[
        "build",
        "--core",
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
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::answer']\n",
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
                "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.dep]\ntype='source'\npath='dep'\nimport=[]\n{external_line}"
            ),
        );
        fixture.write("src/main.mb", "fn run() -> i32 { 42 }\n");
        fixture.write(
            "dep/project.toml",
            "[package]\nname='dep'\n[host.cli]\nallocator='growable'\n[exports]\nvalue='api::value'\n",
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
fn explicit_fixed_page_counts_must_agree_across_source_edges() {
    for external in [false, true] {
        let fixture = Fixture::new("memobits-fixed-source-pages");
        fixture.write(
            "project.toml",
            format!("[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\nfixed_heap_pages=2\n[dependencies.dep]\ntype='source'\npath='dep'\nimport=['api::answer']\nexternal={external}\n"),
        );
        fixture.write(
            "src/main.mb",
            "use dep::answer; fn run() -> i32 { answer() }",
        );
        fixture.write("dep/src/api.mb", "pub fn answer() -> i32 { 42 }");
        for pages in [1, 2] {
            fixture.write(
                "dep/project.toml",
                format!("[package]\nname='dep'\n[host.cli]\nallocator='fixed'\nfixed_heap_pages={pages}\n[exports]\nanswer='api::answer'\n"),
            );
            let run = fixture.run(&["run"]);
            if pages == 1 {
                assert!(!run.status.success(), "{run:?}");
                assert!(
                    String::from_utf8_lossy(&run.stderr).contains("different fixed_heap_pages"),
                    "{run:?}"
                );
            } else {
                assert!(run.status.success(), "{run:?}");
                assert_eq!(run.stdout, b"Result: i32(42)\n");
            }
        }
    }
}

#[test]
fn fixed_root_builds_external_source_collection_with_fixed_memory() {
    let fixture = Fixture::new("memobits-fixed-source-list");
    fixture.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.codec]\ntype='source'\npath='codec'\nimport=['api::count']\nexternal=true\n",
    );
    fixture.write(
        "src/main.mb",
        "use codec::count;\nfn run() -> i32 { count() as i32 }\n",
    );
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[exports]\ncount='api::count'\n",
    );
    fixture.write(
        "codec/src/api.mb",
        "use alloc::List;\npub fn count() -> u32 { var values: List<u32> = List::with_capacity(20000); values.push(42); values.len() }\n",
    );

    let output = fixture.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(1)\n");
    // The scalar-only root needs no memory. The external List does.
    check_fixed_sidecar(&fixture, 1, 0);

    // The root estimates its own pool. A separately built source package
    // can pin its own smaller pool, while inline code shares the root pool.
    fixture.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[host.cli]\nallocator='fixed'\nfixed_heap_pages=1\n[exports]\ncount='api::count'\n",
    );
    let refused = fixture.run(&["run"]);
    assert!(!refused.status.success(), "{refused:?}");
    let diagnostic = String::from_utf8_lossy(&refused.stderr);
    assert!(diagnostic.contains("RE007"), "{diagnostic}");
    fixture.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.codec]\ntype='source'\npath='codec'\nimport=['api::count']\n",
    );
    let inline = fixture.run(&["run"]);
    assert!(inline.status.success(), "{inline:?}");
    assert_eq!(inline.stdout, b"Result: i32(1)\n");
}

#[test]
fn fixed_root_checks_growable_modules_nested_in_bundled_packages() {
    let fixture = Fixture::new("memobits-fixed-nested-binary-growth");
    fixture.write(
        "inner/project.toml",
        "[package]\nname='inner'\nversion='1'\n[exports]\ncount='api::count'\n",
    );
    fixture.write(
        "inner/src/api.mb",
        "use alloc::List;\npub fn count() -> u32 { var values: List<u32> = []; values.push(1); values.len() }\n",
    );
    let inner = fixture.run(&[
        "build",
        "--core",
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
        "[package]\nname='outer'\nversion='1'\n[host.cli]\nallocator='fixed'\n[exports]\nanswer='api::answer'\n",
    );
    fixture.write("outer/src/api.mb", "pub fn answer() -> i32 { 42 }\n");
    let outer = fixture.run(&[
        "build",
        "--core",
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
    // Keep the envelope valid so this exercises the nested memory check.
    use memobits_package_abi::artifact::{self, Header};
    let mut header = Header::read(&outer_bytes).unwrap().unwrap();
    header.dependencies.push(artifact::Dependency {
        package: Header::read(&inner_bytes).unwrap().unwrap().package,
        sha256: artifact::digest(&inner_bytes),
        external: false,
    });
    let bundled = header
        .append(&memobits_runtime::without_custom_section(
            &bundled,
            artifact::SECTION,
        ))
        .unwrap();
    fixture.write(
        "outer.json",
        header.locator_json("outer.wasm", &bundled).unwrap(),
    );
    fixture.write("outer.wasm", bundled);

    fixture.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\n[dependencies.outer]\ntype='binary'\npath='outer.wasm'\nimport=['api::answer']\n",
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
        .map(Result::unwrap)
        .filter_map(|payload| match payload {
            wasmparser::Payload::CodeSectionEntry(body) => Some(body),
            _ => None,
        })
        .flat_map(|body| {
            body.get_operators_reader()
                .unwrap()
                .into_iter()
                .map(Result::unwrap)
        })
        .any(|operator| matches!(operator, wasmparser::Operator::MemoryGrow { .. }))
}

#[test]
fn string_transfer_reports_the_side_that_refused_the_copy() {
    let fixture = Fixture::new("memobits-fixed-transfer-limits");
    fixture.write(
        "codec/src/api.mb",
        "pub fn echo(value: string) -> string { value }",
    );
    // A literal needs no caller heap until the result is copied back.
    for (callee, caller, bytes, refused) in [
        (
            1,
            2,
            70_000,
            Some("callee string argument requested 70000 bytes"),
        ),
        (
            2,
            1,
            70_000,
            Some("caller string result requested 70000 bytes"),
        ),
        // The payload and its eight-byte header consume both pages.
        (
            2,
            3,
            131_064,
            Some("callee string argument descriptor requested 12 bytes"),
        ),
        (2, 2, 70_000, None),
    ] {
        let text = "ş".repeat(bytes / 2);
        fixture.write(
            "src/main.mb",
            format!(
                r#"use codec::echo; fn run() -> u32 {{ let text := echo("{text}"); text.len() }}"#
            ),
        );
        check_echo_limits(&fixture, callee, caller, bytes, refused);
    }
}

#[test]
fn nested_list_transfer_reports_direction_after_a_partial_copy() {
    let fixture = Fixture::new("memobits-nested-transfer-limits");
    fixture.write(
        "codec/src/api.mb",
        "pub fn echo(rows: List<List<string>>) -> List<List<string>> { rows }",
    );
    // The first element fits. The second literal only needs heap space
    // when the bridge copies it to the other module and back.
    let text = "ş".repeat(35_000);
    fixture.write(
        "src/main.mb",
        format!(
            r#"use codec::echo;
            fn run() -> u32 {{
                let rows: List<List<string>> = [["first", "{text}"]];
                let copied := echo(rows);
                assert(copied[0][0].starts_with("first"));
                copied[0][1].len()
            }}"#
        ),
    );
    for (callee, caller, direction) in [
        (1, 2, Some("callee argument copy")),
        (2, 1, Some("caller result copy")),
        (2, 2, None),
    ] {
        let error = direction.map(|step| {
            format!(
            "{step}: package memory allocation failed: nested package value requested 70000 bytes"
        )
        });
        check_echo_limits(&fixture, callee, caller, 70_000, error.as_deref());
        if error.is_none() {
            check_component_echo(&fixture, b"Result: i32(70000)\n");
        } else if cfg!(feature = "wasmtime") {
            let built = fixture.run(&["build", "--output", "limited.wasm"]);
            assert!(built.status.success(), "{built:?}");
            let run = fixture.run(&["run", "limited.wasm"]);
            assert!(
                !run.status.success() && String::from_utf8_lossy(&run.stderr).contains("RE007"),
                "{run:?}"
            );
        }
    }
}

#[test]
fn primitive_array_round_trip_preserves_chunk_boundaries_in_fixed_memory() {
    let fixture = Fixture::new("memobits-fixed-array-chunks");
    fixture.write(
        "codec/src/api.mb",
        "pub fn echo(data: array<u8, 16387>) -> array<u8, 16387> { data }",
    );
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        fn run() -> u32 {
            var data: array<u8, 16387> = [0; 16387];
            data[0] = 1;
            data[8191] = 2;
            data[8192] = 3;
            data[16383] = 4;
            data[16384] = 5;
            data[16386] = 6;
            let copy := echo(data);
            assert(copy[0] == 1 && copy[8191] == 2 && copy[8192] == 3);
            assert(copy[16383] == 4 && copy[16384] == 5 && copy[16386] == 6);
            16387
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 16_387, None);
    check_component_echo(&fixture, b"Result: i32(16387)\n");
}

fn check_echo_limits(
    fixture: &Fixture,
    callee: u32,
    caller: u32,
    bytes: usize,
    refused: Option<&str>,
) {
    fixture.write(
            "codec/project.toml",
            format!("[package]\nname='codec'\n[host.cli]\nallocator='fixed'\nfixed_heap_pages={callee}\n[exports]\necho='api::echo'\n"),
        );
    fixture.write(
            "project.toml",
            format!("[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\nfixed_heap_pages={caller}\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo']\n"),
        );
    check_fixed_package(fixture, bytes, refused);
}

fn check_fixed_package(fixture: &Fixture, expected: usize, refused: Option<&str>) {
    let library = fixture.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(library.status.success(), "{library:?}");
    let build = fixture.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for file in ["codec.wasm", "app.wasm"] {
        assert!(!has_memory_grow(&fs::read(fixture.0.join(file)).unwrap()));
    }
    for args in [
        &["run"][..],
        &["run", "app.wasm"],
        #[cfg(feature = "wasmtime")]
        &["run", "--engine", "wasmtime", "app.wasm"],
    ] {
        let output = fixture.run(args);
        if let Some(step) = refused {
            assert!(!output.status.success(), "{args:?}");
            let error = String::from_utf8_lossy(&output.stderr);
            assert!(error.contains("RE007"), "{error}");
            assert!(error.contains(step), "{error}");
        } else {
            assert!(output.status.success(), "{output:?}");
            let ty = if args.len() == 1 { "u32" } else { "i32" };
            assert_eq!(
                output.stdout,
                format!("Result: {ty}({expected})\n").as_bytes()
            );
        }
    }
}

#[test]
fn primitive_list_round_trip_copies_only_live_elements_and_reuses_storage() {
    let fixture = Fixture::new("memobits-fixed-list-chunks");
    fixture.write(
        "codec/src/api.mb",
        "pub fn echo(data: List<u32>) -> List<u32> { data }",
    );
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        fn run() -> u32 {
            loop round in 0u32..8u32 {
                var data: List<u32> = List::with_capacity(5000);
                loop i in 0u32..4097u32 { data.push(i + round); }
                let copy := echo(data);
                assert(copy.len() == 4097);
                assert(copy[0] == round);
                assert(copy[2047] == 2047 + round);
                assert(copy[2048] == 2048 + round);
                assert(copy[4096] == 4096 + round);
            }
            16388
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 16_388, None);
    check_component_echo(&fixture, b"Result: i32(16388)\n");
}

#[test]
fn owned_utf8_round_trip_preserves_split_scalars_and_reuses_the_pool() {
    let fixture = Fixture::new("memobits-fixed-utf8-chunks");
    fixture.write(
        "codec/src/api.mb",
        "pub fn echo(value: string) -> string { value }",
    );
    let prefix = "a".repeat(8191);
    fixture.write(
        "src/main.mb",
        format!(
            r#"use codec::echo;
        fn run() -> u32 {{
            loop i in 0..12 {{
                let value := "{prefix}".concat("🌍ş");
                let copy := echo(value);
                assert(copy.len() == 8197);
                assert(copy.starts_with("{prefix}🌍ş"));
            }}
            8197
        }}"#
        ),
    );
    check_echo_limits(&fixture, 1, 1, 8197, None);
    check_component_echo(&fixture, b"Result: i32(8197)\n");
}

#[test]
fn imported_array_of_string_literals_releases_caller_copies() {
    let fixture = Fixture::new("memobits-fixed-utf8-array-result");
    // The callee's literals have no allocation. Their copies in the caller
    // do, even though the import has no owned parameters or visible body.
    let text = "ş".repeat(4097);
    fixture.write(
        "codec/src/api.mb",
        format!(r#"pub fn echo() -> array<string, 2> {{ ["{text}", "end"] }}"#),
    );
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        fn run() -> u32 {
            loop i in 0..12 {
                let pair := echo();
                assert(pair[0].len() == 8194);
                assert(pair[1].starts_with("end"));
            }
            8194
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 8194, None);
    check_component_echo(&fixture, b"Result: i32(8194)\n");
}

fn check_owned_result(name: &str, api: &str, main: &str) {
    let fixture = Fixture::new("memobits-fixed-owned-result");
    fixture.write(
        "codec/project.toml",
        format!("[package]\nname='codec'\n[host.cli]\nallocator='fixed'\nfixed_heap_pages=1\n[exports]\necho='api::echo'\n{name}='api::{name}'\n"),
    );
    fixture.write(
        "project.toml",
        format!("[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\nfixed_heap_pages=1\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo','api::{name}']\n"),
    );
    // Twelve copies of this payload cannot fit in either one-page pool.
    fixture.write(
        "codec/src/api.mb",
        api.replace("PAYLOAD", &"ş".repeat(4097)),
    );
    fixture.write("src/main.mb", main);
    check_fixed_package(&fixture, 42, None);
    check_component_echo(&fixture, b"Result: i32(42)\n");
}

#[test]
fn owned_record_results_release_on_discard_return_and_scope_exit() {
    check_owned_result(
        "Label",
        r#"pub type Label { pub number: u32, pub text: string }
        pub fn echo() -> Label {
            Label { number: 42, text: "PAYLOAD".concat("") }
        }"#,
        r#"use codec::{echo, Label};
        fn forward() -> Label { echo() }
        fn read(early: bool) -> u32 {
            let label := forward();
            if early { return label.number; }
            label.text.len()
        }
        fn run() -> u32 {
            loop i in 0..12 {
                echo();
                assert(read(true) == 42);
                assert(read(false) == 8194);
                let retained := echo();
                loop j in 0..3 {
                    let temporary := echo();
                    if j == 0 { continue; }
                    assert(temporary.number == 42);
                    break;
                }
                assert(retained.text.len() == 8194);
            }
            42
        }"#,
    );
}

#[test]
fn owned_enum_results_release_before_and_after_payload_extraction() {
    check_owned_result(
        "Message",
        r#"pub type Message [ Empty, Text(string) ]
        pub fn echo(empty: bool) -> Message {
            if empty { Message::Empty } else {
                let text := "PAYLOAD".concat("");
                Message::Text(text)
            }
        }"#,
        r#"use codec::{echo, Message};
        fn forward(empty: bool) -> Message { echo(empty) }
        fn read(early: bool, empty: bool) -> u32 {
            let message := forward(empty);
            if early { return 42; }
            match message {
                Message::Text(text) => {
                    if text.starts_with("ş") { return text.len(); }
                    1
                }
                Message::Empty => 0
            }
        }
        fn run() -> u32 {
            loop i in 0..12 {
                echo(false);
                assert(read(true, false) == 42);
                assert(read(false, false) == 8194);
                assert(read(false, true) == 0);
                loop j in 0..3 {
                    let pending := echo(false);
                    if j == 0 { continue; }
                    break;
                }
            }
            42
        }"#,
    );
}

// An imported result is already allocated when evaluation of the next
// argument exits. Exercise both ownership transfer and a temporary loan.
// Twelve leaked copies would exceed a single page even for one exit path.
fn check_staged_result(ty: &str, definition: &str, value: &str, read: &str) {
    let api = format!("{definition}\npub fn echo() -> {ty} {{ {value} }}");
    let imports = if definition.is_empty() {
        "use codec::echo;".to_owned()
    } else {
        format!("use codec::{{echo, {ty}}};")
    };
    let main = format!(
        r#"{imports}
        fn consume(v: {ty}, n: u32) -> u32 {{
            let len := {read};
            len + n
        }}
        fn inspect(v: borrow {ty}, n: u32) -> u32 {{
            let len := {read};
            len + n
        }}
        fn owned(early: bool) -> u32 {{
            consume(echo(), {{ if early {{ return 42; }} 1 }})
        }}
        fn borrowed(early: bool) -> u32 {{
            inspect(echo().borrow(), {{ if early {{ return 43; }} 2 }})
        }}
        fn run() -> u32 {{
            loop i in 0..12 {{
                assert(owned(true) == 42);
                assert(owned(false) == 8195);
                assert(borrowed(true) == 43);
                assert(borrowed(false) == 8196);
                loop j in 0..3 {{
                    consume(echo(), {{ if j == 0 {{ continue; }} break; 0 }});
                    assert(false);
                }}
                loop j in 0..3 {{
                    inspect(echo().borrow(), {{ if j == 0 {{ continue; }} break; 0 }});
                    assert(false);
                }}
            }}
            42
        }}"#
    );
    if definition.is_empty() {
        let fixture = Fixture::new("memobits-fixed-staged-result");
        fixture.write(
            "codec/src/api.mb",
            api.replace("PAYLOAD", &"ş".repeat(4097)),
        );
        fixture.write("src/main.mb", main);
        check_echo_limits(&fixture, 1, 1, 42, None);
    } else {
        check_owned_result(ty, &api, &main);
    }
}

#[test]
fn later_argument_exit_releases_imported_strings() {
    check_staged_result("string", "", r#""PAYLOAD""#, "v.len()");
}

#[test]
fn later_argument_exit_releases_imported_records() {
    check_staged_result(
        "Label",
        "pub type Label { pub text: string }",
        r#"Label { text: "PAYLOAD" }"#,
        "v.text.len()",
    );
}

#[test]
fn later_argument_exit_releases_imported_enums() {
    check_staged_result(
        "Message",
        "pub type Message [ Empty, Text(string) ]",
        r#"Message::Text("PAYLOAD")"#,
        "match v.borrow() { Message::Text(text) => text.len(), Message::Empty => 0 }",
    );
}

#[test]
fn later_argument_exit_releases_imported_arrays() {
    check_staged_result("array<string, 2>", "", r#"["PAYLOAD", "ok"]"#, "v[0].len()");
}

#[test]
fn later_argument_exit_releases_imported_lists() {
    check_staged_result("List<string>", "", r#"["PAYLOAD"]"#, "v[0].len()");
}

fn mixed_import_fixture(name: &str) -> Fixture {
    let fixture = Fixture::new(name);
    let payload = "ş".repeat(4097);
    fixture.write(
        "codec/src/api.mb",
        format!(
            r#"pub fn echo(first: bool) -> string {{
            if first {{ "A{payload}" }} else {{ "B{payload}" }}
        }}"#
        ),
    );
    fixture
}

#[test]
fn third_argument_exit_releases_owned_and_borrowed_imports_together() {
    let fixture = mixed_import_fixture("memobits-staged-mixed-imports");
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        fn combine(a: string, b: borrow string, n: u32) -> u32 {
            assert(a.starts_with("A"));
            assert(b.starts_with("B"));
            a.len() + b.len() + n
        }
        fn attempt(early: bool) -> u32 {
            combine(echo(true), echo(false).borrow(), { if early { return 42; } 1 })
        }
        fn run() -> u32 {
            loop i in 0..12 {
                assert(attempt(true) == 42);
                assert(attempt(false) == 16391);
            }
            42
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 42, None);
}

#[test]
fn third_argument_propagation_releases_owned_and_borrowed_imports() {
    let fixture = mixed_import_fixture("memobits-staged-result-propagation");
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        fn checked(ok: bool) -> u32 ! Error {
            if !ok { return Err(Error { code: 17 }); }
            Ok(1)
        }
        fn combine(a: string, b: borrow string, n: u32) -> u32 {
            assert(a.starts_with("A"));
            assert(b.starts_with("B"));
            assert(n == 1);
            a.len() + b.len() + n
        }
        fn attempt(ok: bool) -> u32 ! Error {
            Ok(combine(echo(true), echo(false).borrow(), checked(ok)?))
        }
        fn run() -> u32 {
            loop i in 0..12 {
                let code := match attempt(false) {
                    Err(e) => e.code,
                    Ok(_) => 0,
                };
                assert(code == 17);
                let value := match attempt(true) {
                    Ok(v) => v,
                    Err(_) => 0,
                };
                assert(value == 16391);
            }
            42
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 42, None);
}

#[test]
fn third_argument_propagation_preserves_owned_error_message() {
    let fixture = mixed_import_fixture("memobits-staged-error-message");
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        pub type MessageError: Error { pub message: string }
        fn checked() -> u32 ! MessageError {
            let detail := echo(false);
            Err(MessageError { code: 31, message: detail })
        }
        fn combine(a: string, b: borrow string, n: u32) -> u32 {
            a.len() + b.len() + n
        }
        fn attempt() -> u32 ! MessageError {
            let value := combine(echo(true), echo(false).borrow(), checked()?);
            Ok(value)
        }
        fn run() -> u32 {
            loop i in 0..12 {
                let code := match attempt() {
                    Err(e) => {
                        let other := echo(true);
                        assert(other.starts_with("A"));
                        let expected := echo(false);
                        assert(e.message.len() == 8195);
                        assert(e.message.starts_with(expected.borrow()));
                        e.code
                    },
                    Ok(_) => 0,
                };
                assert(code == 31);
            }
            42
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 42, None);
}

#[test]
fn owned_error_survives_three_propagation_frames_in_fixed_memory() {
    let fixture = mixed_import_fixture("memobits-nested-error-message");
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        pub type MessageError: Error { pub message: string }
        fn checked(ok: bool) -> u32 ! MessageError {
            if ok { return Ok(1); }
            let detail := echo(false);
            Err(MessageError { code: 37, message: detail })
        }
        fn add_owned(text: string, n: u32) -> u32 {
            assert(text.starts_with("A"));
            text.len() + n
        }
        fn add_borrowed(text: borrow string, n: u32) -> u32 {
            assert(text.starts_with("A"));
            text.len() + n
        }
        fn inner(ok: bool) -> u32 ! MessageError {
            let n := add_owned(echo(true), checked(ok)?);
            Ok(n)
        }
        fn middle(ok: bool) -> u32 ! MessageError {
            let n := add_borrowed(echo(true).borrow(), inner(ok)?);
            Ok(n)
        }
        fn outer(ok: bool) -> u32 ! MessageError {
            let local := echo(true);
            let n := middle(ok)?;
            Ok(local.len() + n)
        }
        fn run() -> u32 {
            loop i in 0..12 {
                let code := match outer(false) {
                    Err(e) => {
                        let value := match outer(true) {
                            Ok(n) => n,
                            Err(_) => 0,
                        };
                        assert(value == 24586);
                        assert(e.message.starts_with("B"));
                        let expected := echo(false);
                        assert(e.message.len() == 8195);
                        assert(e.message.starts_with(expected.borrow()));
                        e.code
                    },
                    Ok(_) => 0,
                };
                assert(code == 37);
            }
            42
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 42, None);
}

#[test]
fn discarded_propagated_errors_release_imported_messages() {
    let fixture = mixed_import_fixture("memobits-discarded-error");
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        pub type MessageError: Error { pub message: string }
        fn checked(ok: bool) -> u32 ! MessageError {
            if ok { return Ok(42); }
            let detail := echo(false);
            Err(MessageError { code: 41, message: detail })
        }
        fn attempt(ok: bool) -> u32 ! MessageError {
            let value := checked(ok)?;
            Ok(value)
        }
        fn run() -> u32 {
            let retained := echo(true);
            loop i in 0..12 {
                try attempt(false);
                var target: u32 = 7;
                target = try attempt(false);
                assert(target == 7);
                target = try attempt(true);
                assert(target == 42);
                let fallback := try attempt(false) else { 13 };
                assert(fallback == 13);
                let failed := match attempt(false) {
                    Err(_) => true,
                    Ok(_) => false,
                };
                assert(failed);
                assert(retained.starts_with("A"));
                assert(retained.len() == 8195);
            }
            42
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 42, None);
}

#[test]
fn replacing_propagated_error_releases_original_and_preserves_new_message() {
    let fixture = mixed_import_fixture("memobits-replaced-error");
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        pub type MessageError: Error { pub message: string }
        fn checked(ok: bool) -> u32 ! MessageError {
            if ok { return Ok(42); }
            let original := echo(true);
            Err(MessageError { code: 51, message: original })
        }
        fn attempt(ok: bool) -> u32 ! MessageError {
            let value := checked(ok)?;
            Ok(value)
        }
        fn handle(ok: bool) -> u32 ! MessageError {
            let value := try attempt(ok) else old {
                let replacement := echo(false);
                assert(old.code == 51);
                assert(old.message.starts_with("A"));
                assert(old.message.len() == 8195);
                return Err(MessageError { code: 52, message: replacement });
            };
            Ok(value)
        }
        fn run() -> u32 {
            loop i in 0..12 {
                let code := match handle(false) {
                    Err(e) => {
                        let other := echo(true);
                        assert(other.starts_with("A"));
                        assert(e.message.starts_with("B"));
                        assert(e.message.len() == 8195);
                        let expected := echo(false);
                        assert(e.message.starts_with(expected.borrow()));
                        e.code
                    },
                    Ok(_) => 0,
                };
                assert(code == 52);
                let value := match handle(true) {
                    Ok(n) => n,
                    Err(_) => 0,
                };
                assert(value == 42);
            }
            42
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 42, None);
}

#[test]
fn failed_error_replacement_releases_original_and_unfinished_message() {
    let fixture = mixed_import_fixture("memobits-failed-error-replacement");
    fixture.write(
        "src/main.mb",
        r#"use codec::echo;
        pub type MessageError: Error { pub message: string }
        fn original() -> u32 ! MessageError {
            let detail := echo(true);
            Err(MessageError { code: 61, message: detail })
        }
        fn replacement_code(ok: bool) -> u32 ! MessageError {
            if ok { return Ok(62); }
            let detail := echo(false);
            Err(MessageError { code: 63, message: detail })
        }
        fn handle(ok: bool) -> u32 ! MessageError {
            let value := try original() else old {
                let pending := echo(true);
                assert(old.code == 61);
                assert(old.message.starts_with("A"));
                let code := replacement_code(ok)?;
                return Err(MessageError { code: code, message: pending });
            };
            Ok(value)
        }
        fn run() -> u32 {
            loop i in 0..12 {
                let code := match handle(false) {
                    Err(e) => {
                        let replaced := match handle(true) {
                            Err(r) => {
                                assert(r.message.starts_with("A"));
                                assert(r.message.len() == 8195);
                                r.code
                            },
                            Ok(_) => 0,
                        };
                        assert(replaced == 62);
                        assert(e.message.starts_with("B"));
                        assert(e.message.len() == 8195);
                        let expected := echo(false);
                        assert(e.message.starts_with(expected.borrow()));
                        e.code
                    },
                    Ok(_) => 0,
                };
                assert(code == 63);
            }
            42
        }"#,
    );
    check_echo_limits(&fixture, 1, 1, 42, None);
}

#[test]
fn source_memory_is_independent_of_bundling() {
    let f = Fixture::new("memory-models");
    for name in ["left", "right"] {
        f.write(
            format!("{name}/project.toml"),
            format!("[package]\nname='{name}'\n[exports]\n{name}='api::{name}'\n"),
        );
        f.write(
            format!("{name}/src/api.mb"),
            format!("pub fn {name}() -> i32 {{ 21 }}"),
        );
    }
    f.write(
        "project.toml",
        r#"[package]
name="app"
[host.cli]
entry="main::run"
[dependencies.left]
type="source"
path="left"
memory="internal"
import=[]
[dependencies.right]
type="source"
path="right"
memory="isolated"
import=[]
"#,
    );
    f.write(
        "src/main.mb",
        "use left::left;\nuse right::right;\nfn run() -> i32 { left() + right() }",
    );
    for args in [
        vec!["lock"],
        vec!["run", "--locked"],
        vec!["build", "--core", "--output", "core.wasm"],
        vec!["run", "core.wasm"],
        vec!["build", "--output", "component.wasm"],
    ] {
        let out = f.run(&args);
        assert!(out.status.success(), "{args:?} {out:?}");
        if args[0] == "run" {
            assert_eq!(out.stdout, b"Result: i32(42)\n");
        }
    }
    for file in ["component", "core"] {
        let json: serde_json::Value =
            serde_json::from_slice(&fs::read(f.0.join(format!("{file}.json"))).unwrap()).unwrap();
        assert_eq!(
            json["dependency_memory"],
            serde_json::json!({"left":"internal","right":"isolated"})
        );
        assert!(!f.0.join(format!("{file}.wasm.dependencies")).exists());
    }
    let core = fs::read(f.0.join("core.wasm")).unwrap();
    assert_eq!(
        memobits_package_abi::bundled_dependencies(&core)
            .unwrap()
            .len(),
        1
    );
    #[cfg(feature = "wasmtime")]
    assert_eq!(
        f.run(&["run", "component.wasm"]).stdout,
        b"Result: i32(42)\n"
    );
}

fn check_component_echo(fixture: &Fixture, expected: &[u8]) {
    let built = fixture.run(&["build", "--output", "echo-component.wasm"]);
    assert!(built.status.success(), "{built:?}");
    if cfg!(feature = "wasmtime") {
        let out = fixture.run(&["run", "echo-component.wasm"]);
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, expected);
    }
}

#[test]
fn component_copies_strings_across_nested_isolated_packages() {
    let f = Fixture::new("component-isolated-chain");
    f.write("project.toml","[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='source'\nmemory='isolated'\npath='codec'\nimport=[]\n");
    f.write("codec/project.toml","[package]\nname='codec'\n[exports]\nsize='api::size'\nanswer='api::answer'\n[dependencies.texts]\ntype='source'\nmemory='isolated'\npath='../texts'\nimport=[]\n");
    f.write(
        "texts/project.toml",
        "[package]\nname='texts'\n[exports]\ncombine='api::combine'\n",
    );
    f.write("texts/src/api.mb",r#"pub fn combine(a: string, b: string) -> string { let joined := a.concat(b.borrow()); joined }"#);
    f.write(
        "codec/src/api.mb",
        r#"use texts::combine;
pub fn size(a: string, b: string) -> u32 { let text := combine(a, b); text.len() }
pub fn answer() -> i32 { 42 }"#,
    );
    f.write(
        "src/main.mb",
        r#"use codec::{size, answer};
fn run() -> i32 {
    assert(size("", "") == 0);
    assert(size("şeker", " 🌍") == 11);
    answer()
}"#,
    );
    check_component_echo(&f, b"Result: i32(42)\n");
}

#[test]
fn component_rejects_reference_imports_before_publication() {
    let f = Fixture::new("component-borrow");
    f.write(
        "lib/project.toml",
        "[package]\nname='codec'\n[exports]\nsize='api::size'\n",
    );
    f.write(
        "lib/src/api.mb",
        "pub fn size(text: borrow string) -> u32 { text.len() }",
    );
    f.write("project.toml","[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='source'\npath='lib'\nmemory='isolated'\nimport=[]\n");
    f.write(
        "src/main.mb",
        r#"use codec::size; fn run() -> u32 { let s := "abc"; size(s.borrow()) }"#,
    );
    let rejected = f.run(&["build", "--output", "unsupported.wasm"]);
    assert!(
        !rejected.status.success()
            && String::from_utf8_lossy(&rejected.stderr).contains("cross-memory reference"),
        "{rejected:?}"
    );
    assert!(!f.0.join("unsupported.wasm").exists());
    let core = f.run(&["build", "--core", "--output", "ok.wasm"]);
    assert!(core.status.success(), "{core:?}");
}

#[test]
fn package_engines_validate_string_descriptors_and_report_traps() {
    use memobits_package_abi::{
        FunctionSignature, PackageExport, PackageIdentity, PackageInterface, ValueType,
    };
    let f = Fixture::new("component-invalid-string");
    f.write("project.toml","[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=[]\n");
    f.write(
        "src/main.mb",
        "use codec::text; fn run() -> u32 { let s := text(); s.len() }",
    );
    let interface = PackageInterface::new(
        PackageIdentity {
            name: "codec".into(),
            version: None,
        },
        vec![PackageExport {
            alias: "text".into(),
            target: "api::text".into(),
            signature: FunctionSignature {
                parameters: vec![],
                result: Some(ValueType::String),
            },
        }],
    )
    .unwrap();
    let descriptor = |address| {
        format!(
            "local.get 0 i32.const {address} i32.store
         local.get 0 i32.const 1 i32.store offset=4
         local.get 0 i32.const 0 i32.store offset=8"
        )
    };
    for (case, body, core_error) in [
        ("unwritten", String::new(), None),
        (
            "invalid UTF-8",
            descriptor(16),
            Some("String package result is not valid UTF-8"),
        ),
        (
            "out of bounds",
            descriptor(65536),
            Some("String package value exceeds its memory"),
        ),
        ("callee trap", "unreachable".into(), Some("unreachable")),
    ] {
        let wasm = wat::parse_str(format!(
            r#"(module
            (memory (export "__memobits_package_memory_v1") 1 1)
            (data (i32.const 16) "\ff")
            (func (export "__memobits_package_reserve_v1") (param i32) (result i32) i32.const 128)
            (func (export "__memobits_package_release_v1") (param i32))
            (func (export "text") (param i32) {body}))"#
        ))
        .unwrap();
        f.write("codec.wasm", interface.append_to_wasm(&wasm).unwrap());
        let build = f.run(&["build", "--core", "--output", "app.wasm"]);
        assert!(build.status.success(), "{case}: {build:?}");
        for engine in [
            "wasmi",
            #[cfg(feature = "wasmtime")]
            "wasmtime",
        ] {
            // This fixture reserves a fresh zero-filled cell. Core reads its
            // three zeros as an empty String. The Component bridge guards
            // against unwritten results separately.
            let run = f.run(&["run", "--engine", engine, "app.wasm"]);
            let Some(reason) = core_error else {
                assert!(run.status.success(), "{engine} {case}: {run:?}");
                assert_eq!(run.stdout, b"Result: i32(0)\n");
                continue;
            };
            let error = String::from_utf8_lossy(&run.stderr);
            assert!(
                !run.status.success() && error.contains("RE007") && error.contains(reason),
                "{engine} {case}: {run:?}"
            );
        }
        #[cfg(feature = "wasmtime")]
        {
            let build = f.run(&["build", "--output", "component.wasm"]);
            assert!(build.status.success(), "{case}: {build:?}");
            let run = f.run(&["run", "component.wasm"]);
            assert!(
                !run.status.success() && String::from_utf8_lossy(&run.stderr).contains("RE007"),
                "Component {case}: {run:?}"
            );
        }
    }
}

#[test]
fn owned_echo_matches_across_source_and_binary_memory_boundaries() {
    for allocator in ["fixed", "growable"] {
        let f = Fixture::new("owned-echo-graph");
        f.write("codec/project.toml", format!(
            "[package]\nname='codec'\n[host.cli]\nallocator='{allocator}'\n[exports]\necho='api::echo'\n"
        ));
        f.write(
            "codec/src/api.mb",
            "pub fn echo(value: string) -> string { value }",
        );
        let lib = f.run(&[
            "build",
            "--core",
            "--lib",
            "--project",
            "codec/project.toml",
            "--output",
            "codec.wasm",
        ]);
        assert!(lib.status.success(), "{lib:?}");
        f.write(
            "src/main.mb",
            r#"
            use codec::echo as bounce;
            fn run() -> i32 {
                var n: i32 = 0;
                loop if n < 128 {
                    let s := "şeker ".concat("🌍");
                    let reply := bounce(s);
                    if reply.len() != 11 { return 0; }
                    if !reply.starts_with("şeker 🌍") { return 0; }
                    n += 1;
                }
                42
            }
        "#,
        );
        let valid = fs::read_to_string(f.0.join("src/main.mb")).unwrap();
        for edge in [
            "type='source'\npath='codec'\nmemory='internal'",
            "type='source'\npath='codec'\nmemory='isolated'",
            "type='binary'\npath='codec.wasm'\nexternal=false",
            "type='binary'\npath='codec.wasm'\nexternal=true",
        ] {
            f.write("project.toml", format!(
                "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='{allocator}'\n[dependencies.codec]\n{edge}\nimport=[]\n"
            ));
            let moved_twice = valid.replace(
                "let reply := bounce(s);",
                "let first := bounce(s); let reply := bounce(s);",
            );
            f.write("src/main.mb", moved_twice);
            let rejected = f.run(&["check"]);
            assert!(
                !rejected.status.success()
                    && String::from_utf8_lossy(&rejected.stderr).contains("BE001"),
                "{allocator} {edge}: {rejected:?}"
            );
            f.write("src/main.mb", &valid);
            let source = f.run(&["run"]);
            assert!(source.status.success(), "{allocator} {edge}: {source:?}");
            assert_eq!(source.stdout, b"Result: i32(42)\n");
            let built = f.run(&["build", "--core", "--output", "app.wasm"]);
            assert!(built.status.success(), "{allocator} {edge}: {built:?}");
            assert_artifact_result(&f, "wasmi", 42);
            #[cfg(feature = "wasmtime")]
            assert_artifact_result(&f, "wasmtime", 42);
        }
    }
}
