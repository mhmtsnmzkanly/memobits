//! Public source-package clients, including standalone execution after source removal.
mod common;
use common::Fixture;
use std::path::Path;

fn fixture(src: &str, fixed: bool, unicode: bool) -> Fixture {
    let f = Fixture::new("mb-portable-v3");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../memobits-core");
    let policy = if fixed {
        "allocator='fixed'\nfixed_heap_pages=1"
    } else {
        "allocator='growable'"
    };
    let mut manifest =
        format!("[package]\nname='report'\n[host.cli]\nentry='main::main'\n{policy}\n");
    for (name, alias) in [("portable", "portable"), ("unicode", "uc")] {
        if name == "unicode" && !unicode {
            continue;
        }
        let package = root.join(name);
        f.write(
            format!("deps/{name}/project.toml"),
            std::fs::read(package.join("project.toml")).unwrap(),
        );
        for folder in ["src", "data"] {
            let path = package.join(folder);
            if !path.exists() {
                continue;
            }
            for entry in std::fs::read_dir(path).unwrap() {
                let entry = entry.unwrap();
                if entry.file_type().unwrap().is_file() {
                    f.write(
                        Path::new("deps")
                            .join(name)
                            .join(folder)
                            .join(entry.file_name()),
                        std::fs::read(entry.path()).unwrap(),
                    );
                }
            }
        }
        manifest +=
            &format!("[dependencies.{alias}]\ntype='source'\npath='deps/{name}'\nimport=[]\n");
    }
    f.write("project.toml", manifest);
    f.write("src/main.mb", src);
    f
}

fn verify(f: Fixture, fixed: bool) {
    let check = |args: &[&str]| {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
        if args[0] == "run" {
            assert_eq!(output.stdout, b"Result: i32(42)\n");
        }
    };
    check(&["run"]);
    check(&["build", "--core", "--output", "app.wasm"]);
    let mut memories = 0;
    let bytes = std::fs::read(f.0.join("app.wasm")).unwrap();
    for payload in wasmparser::Parser::new(0).parse_all(&bytes) {
        match payload.unwrap() {
            wasmparser::Payload::ImportSection(imports) => assert_eq!(imports.count(), 0),
            wasmparser::Payload::MemorySection(section) => {
                for memory in section {
                    let memory = memory.unwrap();
                    memories += 1;
                    assert_eq!(memory.maximum == Some(memory.initial), fixed);
                }
            }
            _ => {}
        }
    }
    assert_eq!(memories, 1);
    #[cfg(feature = "wasmtime")]
    check(&["build", "--output", "app.component.wasm"]);
    for dir in ["src", "deps"] {
        std::fs::remove_dir_all(f.0.join(dir)).unwrap();
    }
    check(&["run", "app.wasm"]);
    #[cfg(feature = "wasmtime")]
    {
        check(&["run", "--engine", "wasmtime", "app.wasm"]);
        check(&["run", "app.component.wasm"]);
    }
}

#[test]
fn source_packages_run_under_both_allocator_policies() {
    for fixed in [true, false] {
        for (src, unicode) in [
            (
                include_str!("../../../examples/apps/cargo-index/src/main.mb"),
                true,
            ),
            (
                include_str!("../../../examples/apps/stream-report/src/main.mb"),
                false,
            ),
        ] {
            verify(fixture(src, fixed, unicode), fixed);
        }
    }
}

#[test]
fn allocator_refusal_keeps_buffers_and_the_original_cause() {
    for (src, unicode) in [
        (include_str!("fixtures/portable/codec_pressure.mb"), true),
        (include_str!("fixtures/portable/json_pressure.mb"), false),
    ] {
        verify(fixture(src, true, unicode), true);
    }
}

#[test]
fn table_traversal_cannot_alias_mutation_or_self_append() {
    let f = fixture("", true, false);
    for body in [
        "t.visit(fn(k,v) => { t.clear(); true });",
        "t.try_append(t.share());",
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"use portable;
use portable::{{Table, TextPolicy}};
fn main() -> i32 {{
    let made: Table<string, u32, TextPolicy>? = portable::table(1, TextPolicy {{}});
    var t := try made else {{ return 1; }};
    {body}
    42
}}"#
            ),
        );
        let output = f.run(&["build", "--core", "--output", "rejected.wasm"]);
        assert_eq!(output.status.code(), Some(1));
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("BE005"),
            "{output:?}"
        );
        assert!(!f.0.join("rejected.wasm").exists());
    }
}
