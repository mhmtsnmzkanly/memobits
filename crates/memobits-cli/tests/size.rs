mod common;
use common::Fixture;
use serde_json::Value;

fn report(f: &Fixture, file: &str) -> Value {
    let output = f.run(&["size", file, "--json"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let json: Value = serde_json::from_slice(&output.stdout).unwrap();
    let len = std::fs::metadata(f.0.join(file)).unwrap().len();
    assert_eq!(json["total_bytes"], len);
    reconcile(&json);
    json
}

fn reconcile(report: &Value) {
    let mut offset = report["header_bytes"].as_u64().unwrap();
    assert_eq!(offset, 8);
    for section in report["sections"].as_array().unwrap() {
        assert_eq!(section["offset"], offset);
        let payload = section["payload_bytes"].as_u64().unwrap();
        let size = payload + section["framing_bytes"].as_u64().unwrap();
        assert_eq!(section["total_bytes"], size);
        offset += size;
        if let Some(nested) = section.get("nested") {
            assert!(nested["total_bytes"].as_u64().unwrap() <= payload);
            reconcile(nested);
        }
        if section["kind"] == "code" {
            let mut bytes = section["function_count_bytes"].as_u64().unwrap();
            for function in report["functions"].as_array().unwrap() {
                bytes += function["body_bytes"].as_u64().unwrap()
                    + function["length_prefix_bytes"].as_u64().unwrap();
            }
            assert_eq!(bytes, payload);
        }
    }
    assert_eq!(report["total_bytes"], offset);
}

#[test]
fn functions_use_core_indices_and_include_prefixes_only_in_code_totals() {
    let f = Fixture::new("size-core");
    let bytes = wat::parse_str(format!(
        r#"(module
        (import "env" "callback" (func))
        (import "env" "heap" (memory 2 7))
        (func)
        (func $large (export "a") (export "b") {})
        (data (i32.const 0) "abc"))"#,
        "nop ".repeat(130)
    ))
    .unwrap();
    f.write("a.wasm", bytes);
    f.write("a.json", b"unrelated locator");
    let r = report(&f, "a.wasm");
    assert_eq!(r["encoding"], "core");
    assert_eq!(r["imported_functions"], 1);
    assert_eq!(r["memories"][0]["minimum_pages"], 2);
    assert_eq!(r["memories"][0]["maximum_pages"], 7);
    assert_eq!(r["memories"][0]["imported"], true);
    let large = &r["functions"][0];
    assert_eq!(large["index"], 2);
    assert_eq!(large["name"], "large");
    assert_eq!(large["exports"], serde_json::json!(["a", "b"]));
    assert_eq!(large["body_bytes"], 132);
    assert_eq!(large["length_prefix_bytes"], 2);
    assert_eq!(r["functions"][1]["index"], 1);
    assert!(r["functions"][1]["name"].is_null());
    for kind in ["type", "import", "code", "data", "custom"] {
        assert!(r["sections"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["kind"] == kind));
    }
    let text = String::from_utf8(f.run(&["size", "a.wasm"]).stdout).unwrap();
    assert!(text.contains("<private name unavailable>"));
    assert!(text.contains("large"));
}

#[test]
fn nested_components_and_bundled_custom_sections_are_subtotals() {
    let f = Fixture::new("size-component");
    let bytes = wat::parse_str("(component (component (core module (memory 1) (func))))").unwrap();
    f.write("nested.wasm", bytes);
    let r = report(&f, "nested.wasm");
    let child = &r["sections"][0]["nested"]["sections"][0]["nested"];
    assert_eq!(child["encoding"], "core");
    assert_eq!(child["memories"][0]["minimum_pages"], 1);
    assert!(child["memories"][0]["maximum_pages"].is_null());
    let module = b"memobits:package:math";
    let embedded = wat::parse_str("(module (func))").unwrap();
    let mut payload = vec![1, 0, module.len() as u8];
    payload.extend_from_slice(module);
    payload.extend_from_slice(&[0, embedded.len() as u8]);
    payload.extend_from_slice(&embedded);
    let bundle = |data: &[u8]| {
        memobits_runtime::with_custom_section(
            b"\0asm\x01\0\0\0",
            memobits_package_abi::BUNDLED_DEPENDENCY_SECTION,
            data,
        )
    };
    f.write("bundle.wasm", bundle(&payload));
    let r = report(&f, "bundle.wasm");
    assert_eq!(r["sections"][0]["package"], "memobits:package:math");
    assert_eq!(r["sections"][0]["nested"]["total_bytes"], embedded.len());
    let mut invalid_alias = payload.clone();
    invalid_alias.splice(3 + module.len()..4 + module.len(), [1, 3, b'a', b'-', b'b']);
    f.write("invalid.wasm", bundle(&invalid_alias));
    assert!(!f.run(&["size", "invalid.wasm"]).status.success());
    payload.pop();
    f.write("bundle.wasm", bundle(&payload));
    assert!(!f.run(&["size", "bundle.wasm"]).status.success());
}

#[test]
fn validation_and_depth_limits_apply_without_execution() {
    let f = Fixture::new("size-limits");
    let valid = wat::parse_str("(module (func unreachable) (start 0))").unwrap();
    f.write("trap.wasm", valid);
    report(&f, "trap.wasm");
    for bytes in [
        b"bad".to_vec(),
        b"\0asm\x01\0\0\0\x01\xff\xff\xff\xff\x0f".to_vec(),
        wat::parse_str("(module (func (result i32)))").unwrap(),
        wat::parse_str(format!("{}{}", "(component ".repeat(18), ")".repeat(18))).unwrap(),
    ] {
        f.write("bad.wasm", bytes);
        let result = f.run(&["size", "bad.wasm", "--json"]);
        assert!(!result.status.success());
        assert!(result.stdout.is_empty());
    }
    assert!(!f
        .run(&["size", "trap.wasm", "--json", "--json"])
        .status
        .success());
}

#[test]
fn compiler_function_names_are_opt_in() {
    let f = Fixture::new("size-compiler");
    f.write(
        "project.toml",
        "[package]\nname='sizes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    for named in [false, true] {
        let mut args = vec!["build", "--core", "--output", "app.wasm"];
        if named {
            args.push("--function-names");
        }
        let output = f.run(&args);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        let r = report(&f, "app.wasm");
        let functions = r["functions"].as_array().unwrap();
        assert_eq!(
            functions.iter().any(|item| item["name"]
                .as_str()
                .is_some_and(|name| name.contains("main"))),
            named
        );
    }
}

#[test]
fn padded_leb_lengths_are_measured_as_stored() {
    let f = Fixture::new("size-padded");
    let mut bytes = b"\0asm\x01\0\0\0".to_vec();
    bytes.extend_from_slice(&[1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0]);
    // Padded payload length, function count and body length.
    bytes.extend_from_slice(&[10, 0x86, 0, 0x81, 0, 0x82, 0, 0, 0x0b]);
    f.write("padded.wasm", bytes);
    let r = report(&f, "padded.wasm");
    assert_eq!(r["sections"][2]["framing_bytes"], 3);
    assert_eq!(r["sections"][2]["function_count_bytes"], 2);
    assert_eq!(r["functions"][0]["length_prefix_bytes"], 2);
    assert_eq!(r["functions"][0]["body_bytes"], 2);
}

#[test]
fn switching_names_on_cached_optimized_builds_tracks_real_functions() {
    let f = Fixture::new("size-cache");
    f.write(
        "project.toml",
        "[package]\nname='probe'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"fn count(x: i32) -> i32 { let s := "{x}"; s.len() as i32 }
    fn unused() -> i32 { 0 }
    fn main() -> i32 { count(42) }"#,
    );
    let mut previous = None;
    for named in [false, true, true, false] {
        let mut args = vec![
            "build",
            "--core",
            "--optimize",
            "--cache-dir",
            "cache",
            "--split-debug",
            "--output",
            "probe.wasm",
        ];
        if named {
            args.push("--function-names");
        }
        let out = f.run(&args);
        assert!(out.status.success(), "{out:?}");
        let r = report(&f, "probe.wasm");
        let labels: Vec<_> = r["functions"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|row| row["name"].as_str())
            .collect();
        if named {
            assert!(
                labels.iter().any(|n| n.ends_with("main::count")),
                "{labels:?}"
            );
            assert!(labels.contains(&"format::int_write"));
            assert!(!labels.iter().any(|n| n.contains("unused")));
        } else {
            assert!(labels.is_empty());
            let bytes = std::fs::read(f.0.join("probe.wasm")).unwrap();
            assert_eq!(&bytes, previous.get_or_insert(bytes.clone()));
        }
        let run = f.run(&["run", "probe.wasm", "--debug-file", "probe.wasm.debug"]);
        assert_eq!(run.stdout, b"Result: i32(2)\n", "{run:?}");
    }
}
