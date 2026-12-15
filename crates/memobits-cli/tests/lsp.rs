#[allow(dead_code)]
mod common;

use common::Fixture;
#[path = "../src/file_uri.rs"]
mod file_uri;
use file_uri::path_to_uri;
use serde_json::{json, Value};

fn frame(value: Value, output: &mut Vec<u8>) {
    let body = serde_json::to_vec(&value).unwrap();
    output.extend_from_slice(format!("Content-Length: {}\r\n\r\n", body.len()).as_bytes());
    output.extend_from_slice(&body);
}

fn packets(mut bytes: &[u8]) -> Vec<Value> {
    let mut values = Vec::new();
    while !bytes.is_empty() {
        let separator = bytes
            .windows(4)
            .position(|window| window == b"\r\n\r\n")
            .unwrap();
        let headers = std::str::from_utf8(&bytes[..separator]).unwrap();
        let length = headers
            .lines()
            .find_map(|line| line.strip_prefix("Content-Length:"))
            .unwrap()
            .trim()
            .parse::<usize>()
            .unwrap();
        let start = separator + 4;
        let end = start + length;
        values.push(serde_json::from_slice(&bytes[start..end]).unwrap());
        bytes = &bytes[end..];
    }
    values
}

#[test]
fn lsp_stdio_supports_workspace_navigation_diagnostics_and_incremental_sync() {
    let fixture = Fixture::new("memobits-lsp");
    let help = fixture.run(&["lsp", "--help"]);
    assert!(help.status.success());
    assert!(String::from_utf8_lossy(&help.stdout)
        .contains("Start the Language Server Protocol over stdio"));
    fixture.write(
        "project.toml",
        "[package]\nname='lsp-demo'\n[host.cli]\nentry='main::main'\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\nimport=['api::answer']\n",
    );
    fixture.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\n[host.cli]\nentry='api::answer'\n\
         [exports]\nanswer='api::answer'\n",
    );
    fixture.write("geometry/src/api.mb", "pub fn answer() -> i32 { 42 }\n");
    let module_only_source = "use geometry;\nfn call() -> i32 { geometry::answer() }\n";
    fixture.write("src/module_only.mb", module_only_source);
    fixture.write("src/lib.mb", "pub fn answer() -> i32 { true }\n");
    fixture.write("src/other.mb", "pub fn answer() -> i32 { 7 }\n");
    fixture.write(
        "src/scope.mb",
        "use lib::answer;\nfn scoped(input: i32) -> i32 {\n    let local := input;\n    local\n}\nfn shadow(input: i32) -> i32 {\n    let answer := input;\n    answer\n}\n",
    );
    let source = "use lib::answer;\nuse newmod::future;\
        \nuse geometry::{answer as geom_answer};\nfn main() -> i32 { answer() + future() }\n";
    fixture.write("src/main.mb", source);
    let uri = path_to_uri(&fixture.0.join("src/main.mb")).unwrap();
    let lib_uri = path_to_uri(&fixture.0.join("src/lib.mb")).unwrap();
    let new_uri = path_to_uri(&fixture.0.join("src/newmod.mb")).unwrap();
    let geometry_uri = path_to_uri(&fixture.0.join("geometry/src/api.mb")).unwrap();
    let module_only_uri = path_to_uri(&fixture.0.join("src/module_only.mb")).unwrap();
    let scope_uri = path_to_uri(&fixture.0.join("src/scope.mb")).unwrap();
    let mut input = Vec::new();
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "rootUri": path_to_uri(&fixture.0).unwrap() }
        }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": uri, "languageId": "memobits", "version": 1, "text": source } }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": { "textDocument": { "uri": new_uri, "languageId": "memobits", "version": 1, "text": "pub fn future() -> i32 { true }\n" } }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": lib_uri, "version": 2 },
                "contentChanges": [{ "text": "pub fn answer() -> i32 { 42 }\n" }]
            }
        }),
        &mut input,
    );
    let usage_character = source.lines().nth(3).unwrap().find("answer()").unwrap() + 1;
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/definition",
            "params": { "textDocument": { "uri": uri }, "position": { "line": 3, "character": usage_character } }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/completion",
            "params": { "textDocument": { "uri": uri }, "position": { "line": 1, "character": 0 } }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": scope_uri },
                "position": { "line": 3, "character": 6 }
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 6,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": scope_uri },
                "position": { "line": 2, "character": 18 }
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 7,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": scope_uri },
                "position": { "line": 3, "character": 6 }
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 8,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": scope_uri },
                "position": { "line": 7, "character": 6 }
            }
        }),
        &mut input,
    );
    let alias_position = source.lines().nth(2).unwrap().find("geom_answer").unwrap() + 2;
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 9,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 2, "character": alias_position }
            }
        }),
        &mut input,
    );
    let qualified_position = module_only_source
        .lines()
        .nth(1)
        .unwrap()
        .find("answer")
        .unwrap()
        + 1;
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "textDocument/definition",
            "params": {
                "textDocument": { "uri": module_only_uri },
                "position": { "line": 1, "character": qualified_position }
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 11,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": module_only_uri },
                "position": { "line": 1, "character": qualified_position }
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": "fn main( {\n" }]
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 3 },
                "contentChanges": [{ "text": "use lib::answer;\nuse newmod::future;\nfn main() -> i32 { /* 🐸 */ true }\n" }]
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 4 },
                "contentChanges": [{
                    "range": {
                        "start": { "line": 2, "character": 28 },
                        "end": { "line": 2, "character": 32 }
                    },
                    "text": "future()"
                }]
            }
        }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "id": 4, "method": "shutdown", "params": null }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
        &mut input,
    );

    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let packets = packets(&output.stdout);
    let initialize = packets.iter().find(|packet| packet["id"] == 1).unwrap();
    assert_eq!(
        initialize["result"]["capabilities"]["textDocumentSync"]["change"],
        2
    );
    assert_eq!(
        initialize["result"]["capabilities"]["definitionProvider"],
        true
    );
    let definition = packets
        .iter()
        .find(|packet| packet["id"] == 2)
        .unwrap_or_else(|| panic!("missing definition response: {packets:#?}"));
    assert_eq!(definition["result"]["uri"], lib_uri, "{packets:#?}");
    let local_definition = packets.iter().find(|packet| packet["id"] == 5).unwrap();
    assert_eq!(local_definition["result"]["uri"], scope_uri);
    assert_eq!(local_definition["result"]["range"]["start"]["line"], 2);
    assert_eq!(local_definition["result"]["range"]["start"]["character"], 8);
    let parameter_definition = packets.iter().find(|packet| packet["id"] == 6).unwrap();
    assert_eq!(parameter_definition["result"]["uri"], scope_uri);
    assert_eq!(parameter_definition["result"]["range"]["start"]["line"], 1);
    assert_eq!(
        parameter_definition["result"]["range"]["start"]["character"],
        10
    );
    let scope_completion = packets.iter().find(|packet| packet["id"] == 7).unwrap();
    let completion_labels = scope_completion["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|item| item["label"].as_str())
        .collect::<Vec<_>>();
    assert!(completion_labels.contains(&"input"));
    assert!(completion_labels.contains(&"local"));
    let shadowed_definition = packets.iter().find(|packet| packet["id"] == 8).unwrap();
    assert_eq!(shadowed_definition["result"]["uri"], scope_uri);
    assert_eq!(shadowed_definition["result"]["range"]["start"]["line"], 6);
    let package_definition = packets.iter().find(|packet| packet["id"] == 9).unwrap();
    assert_eq!(package_definition["result"]["uri"], geometry_uri);
    let module_definition = packets.iter().find(|packet| packet["id"] == 10).unwrap();
    assert_eq!(module_definition["result"]["uri"], geometry_uri);
    let module_completion = packets.iter().find(|packet| packet["id"] == 11).unwrap();
    assert!(module_completion["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .any(|item| item["label"] == "answer"));
    let completion = packets.iter().find(|packet| packet["id"] == 3).unwrap();
    assert!(completion["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .any(|item| item["label"] == "answer"));
    assert!(completion["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .any(|item| item["label"] == "geom_answer"));
    let diagnostics = packets
        .iter()
        .filter(|packet| packet["method"] == "textDocument/publishDiagnostics")
        .collect::<Vec<_>>();
    assert!(
        diagnostics.iter().any(|packet| {
            packet["params"]["uri"] == uri
                && packet["params"]["version"] == 2
                && packet["params"]["diagnostics"]
                    .as_array()
                    .is_some_and(|items| !items.is_empty())
        }),
        "{diagnostics:#?}"
    );
    assert!(diagnostics.iter().any(|packet| {
        packet["params"]["uri"] == lib_uri
            && packet["params"]["diagnostics"]
                .as_array()
                .is_some_and(|items| {
                    items.iter().any(|diagnostic| {
                        diagnostic["code"]
                            .as_str()
                            .is_some_and(|code| code.starts_with("TE"))
                    })
                })
    }));
    assert!(
        diagnostics.iter().any(|packet| {
            packet["params"]["uri"] == uri
                && packet["params"]["version"] == 3
                && packet["params"]["diagnostics"]
                    .as_array()
                    .is_some_and(|items| {
                        items.iter().any(|diagnostic| {
                            diagnostic["code"]
                                .as_str()
                                .is_some_and(|code| code.starts_with("TE"))
                        })
                    })
        }),
        "{diagnostics:#?}"
    );
    let latest_main_diagnostics = diagnostics
        .iter()
        .rev()
        .find(|packet| packet["params"]["uri"] == uri)
        .unwrap();
    assert_eq!(latest_main_diagnostics["params"]["version"], 4);
    assert!(latest_main_diagnostics["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .is_empty());
    assert_eq!(
        packets.iter().find(|packet| packet["id"] == 4).unwrap()["result"],
        Value::Null
    );
}

#[test]
fn lsp_workspace_folder_replacement_reloads_workspace_documents() {
    let fixture = Fixture::new("memobits-lsp-folders");
    fixture.write(
        "first/project.toml",
        "[package]\nname='first'\n[host.cli]\nentry='main::first'\n",
    );
    fixture.write("first/src/main.mb", "fn first() -> i32 { 1 }\n");
    fixture.write(
        "second/project.toml",
        "[package]\nname='second'\n[host.cli]\nentry='main::second'\n",
    );
    fixture.write("second/src/main.mb", "fn second() -> i32 { 2 }\n");
    let first_root = path_to_uri(&fixture.0.join("first")).unwrap();
    let second_root = path_to_uri(&fixture.0.join("second")).unwrap();
    let first_uri = format!("{first_root}/src/main.mb");
    let second_uri = format!("{second_root}/src/main.mb");
    let mut input = Vec::new();
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "rootUri": first_root }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "method": "workspace/didChangeWorkspaceFolders",
            "params": {
                "event": {
                    "added": [{ "uri": second_root, "name": "second" }],
                    "removed": [{ "uri": first_root, "name": "first" }]
                }
            }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": second_uri },
                "position": { "line": 0, "character": 6 }
            }
        }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": null }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
        &mut input,
    );

    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let packets = packets(&output.stdout);
    assert!(packets.iter().any(|packet| {
        packet["method"] == "textDocument/publishDiagnostics"
            && packet["params"]["uri"] == first_uri
            && packet["params"]["diagnostics"] == json!([])
    }));
    assert!(packets.iter().any(|packet| {
        packet["method"] == "textDocument/publishDiagnostics"
            && packet["params"]["uri"] == second_uri
    }));
    let completion = packets.iter().find(|packet| packet["id"] == 2).unwrap();
    assert!(completion["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .any(|item| item["label"] == "second"));
    assert!(!completion["result"]["items"]
        .as_array()
        .unwrap()
        .iter()
        .any(|item| item["label"] == "first"));
}

#[test]
fn lsp_document_formatting_returns_edits_and_skips_unchanged() {
    let fixture = Fixture::new("memobits-lsp-format");
    fixture.write(
        "project.toml",
        "[package]\nname='fmt_test'\n[host.cli]\nentry='main::main'\n",
    );
    let unformatted = "fn main()->i32{1+2}\n";
    fixture.write("src/main.mb", unformatted);
    let root = path_to_uri(&fixture.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let mut input = Vec::new();
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "rootUri": root }
        }),
        &mut input,
    );
    frame(
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/formatting",
            "params": { "textDocument": { "uri": uri } }
        }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": null }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
        &mut input,
    );

    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    let packets = packets(&output.stdout);
    let init = packets.iter().find(|packet| packet["id"] == 1).unwrap();
    assert_eq!(
        init["result"]["capabilities"]["documentFormattingProvider"],
        true
    );
    let fmt = packets.iter().find(|packet| packet["id"] == 2).unwrap();
    let edits = fmt["result"].as_array().unwrap();
    assert_eq!(edits.len(), 1);
    assert_eq!(edits[0]["newText"], "fn main() -> i32 { 1 + 2 }\n");
}

#[test]
fn lsp_reports_independent_type_and_ownership_errors_together() {
    let fixture = Fixture::new("memobits-lsp-independent-errors");
    fixture.write(
        "project.toml",
        "[package]\nname='lsp-errors'\n[host.cli]\nentry='main::main'\n",
    );
    let source = r#"fn bad() -> i32 { let n := 1; let f := fn() -> i32 { n }; f(); true }
fn take(value: string) {}
fn main() { let value := "hello".concat("!"); take(value); take(value); }
"#;
    fixture.write("src/main.mb", source);
    let uri = path_to_uri(&fixture.0.join("src/main.mb")).unwrap();
    let mut input = Vec::new();
    frame(
        json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"rootUri":path_to_uri(&fixture.0).unwrap()}}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","method":"initialized","params":{}}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"languageId":"memobits","version":1,"text":source}}}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","method":"exit","params":null}),
        &mut input,
    );
    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    let packets = packets(&output.stdout);
    let diagnostics = packets
        .iter()
        .find(|packet| {
            packet["method"] == "textDocument/publishDiagnostics" && packet["params"]["uri"] == uri
        })
        .unwrap();
    let codes = diagnostics["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|diagnostic| diagnostic["code"].as_str())
        .collect::<Vec<_>>();
    assert!(
        codes.iter().any(|code| code.starts_with("TE")),
        "{diagnostics:#?}"
    );
    assert!(codes.contains(&"BE001"), "{diagnostics:#?}");
    assert_eq!(
        codes.iter().filter(|code| code.starts_with("TE")).count(),
        1,
        "{diagnostics:#?}"
    );
    assert!(!fixture.0.join("target").exists());
}

#[test]
fn lsp_rejects_an_oversized_message_instead_of_hanging() {
    let fixture = Fixture::new("memobits-lsp-oversized");
    let output = fixture.run_with_stdin(
        &["lsp"],
        format!("Content-Length: {}\r\n\r\n{{}}", usize::MAX).as_bytes(),
    );
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("exceeds"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[test]
fn lsp_reports_deep_nesting_as_a_diagnostic() {
    let fixture = Fixture::new("memobits-lsp-deep");
    fixture.write(
        "project.toml",
        "[package]\nname='deep'\n[host.cli]\nentry='main::main'\n",
    );
    let deep = 100_000;
    let source = format!(
        "pub fn main() -> i32 {{ {}1{} }}\n",
        "(".repeat(deep),
        ")".repeat(deep)
    );
    fixture.write("src/main.mb", &source);
    let root = path_to_uri(&fixture.0).unwrap();
    let uri = path_to_uri(&fixture.0.join("src/main.mb")).unwrap();
    let mut input = Vec::new();
    frame(
        json!({ "jsonrpc": "2.0", "id": 1, "method": "initialize", "params": { "rootUri": root } }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {
            "textDocument": { "uri": uri, "languageId": "memobits", "version": 1, "text": source } } }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "id": 2, "method": "textDocument/formatting",
            "params": { "textDocument": { "uri": uri } } }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "id": 3, "method": "shutdown", "params": null }),
        &mut input,
    );
    frame(
        json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
        &mut input,
    );
    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    let packets = packets(&output.stdout);
    let diagnostics = packets
        .iter()
        .find(|packet| {
            packet["method"] == "textDocument/publishDiagnostics" && packet["params"]["uri"] == uri
        })
        .unwrap();
    let codes = diagnostics["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|diagnostic| diagnostic["code"].as_str())
        .collect::<Vec<_>>();
    assert!(codes.contains(&"SE002"), "{diagnostics:#?}");
    let formatting = packets.iter().find(|packet| packet["id"] == 2).unwrap();
    assert!(formatting.get("result").is_some(), "{formatting:#?}");
}

#[test]
fn lsp_reports_ownership_errors_beside_declaration_errors() {
    let fixture = Fixture::new("memobits-lsp-declaration-errors");
    fixture.write(
        "project.toml",
        "[package]\nname='lsp-errors'\n[host.cli]\nentry='main::main'\n",
    );
    // `broken` has an invalid signature. Its dependents are skipped, so the
    // move in `dependent` is not reported; `main` is still analyzed.
    let source = r#"fn broken(var text: borrow string) -> i32 { 1 }
fn dependent() -> i32 { let owned := "a".concat("b"); take(owned); broken(owned.borrow()) }
fn take(value: string) {}
fn main() { let broken := "hello".concat("!"); take(broken); take(broken); }
"#;
    fixture.write("src/main.mb", source);
    let uri = path_to_uri(&fixture.0.join("src/main.mb")).unwrap();
    let mut input = Vec::new();
    frame(
        json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"rootUri":path_to_uri(&fixture.0).unwrap()}}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","method":"initialized","params":{}}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"languageId":"memobits","version":1,"text":source}}}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","id":2,"method":"shutdown","params":null}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","method":"exit","params":null}),
        &mut input,
    );
    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    let packets = packets(&output.stdout);
    let diagnostics = packets
        .iter()
        .find(|packet| {
            packet["method"] == "textDocument/publishDiagnostics" && packet["params"]["uri"] == uri
        })
        .unwrap();
    let published = diagnostics["params"]["diagnostics"].as_array().unwrap();
    let codes = published
        .iter()
        .filter_map(|diagnostic| diagnostic["code"].as_str())
        .collect::<Vec<_>>();
    assert_eq!(codes, ["TE017", "BE001"], "{diagnostics:#?}");
    assert_eq!(
        published[1]["range"]["start"]["line"], 3,
        "{diagnostics:#?}"
    );
    assert!(!fixture.0.join("target").exists());
}

#[test]
fn label_definitions_are_distinct_from_loop_bindings() {
    let fixture = Fixture::new("memobits-lsp-loop-label");
    let source = "fn f() { loop row: row in 0..3 { let n := row; break row; } }";
    fixture.write("main.mb", source);
    let uri = path_to_uri(&fixture.0.join("main.mb")).unwrap();
    let offsets: Vec<_> = source.match_indices("row").map(|(i, _)| i).collect();
    let mut input = Vec::new();
    frame(
        json!({"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}),
        &mut input,
    );
    frame(
        json!({"jsonrpc":"2.0","method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"text":source,"version":1}}}),
        &mut input,
    );
    for (i, offset) in offsets.iter().enumerate() {
        frame(
            json!({"jsonrpc":"2.0","id":i+2,"method":"textDocument/definition","params":{"textDocument":{"uri":uri},"position":{"line":0,"character":offset+1}}}),
            &mut input,
        );
    }
    frame(
        json!({"jsonrpc":"2.0","id":6,"method":"shutdown"}),
        &mut input,
    );
    frame(json!({"jsonrpc":"2.0","method":"exit"}), &mut input);
    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success());
    let messages = packets(&output.stdout);
    for (i, expected) in [0, 1, 1, 0].into_iter().enumerate() {
        let result = &messages
            .iter()
            .find(|packet| packet["id"] == i + 2)
            .unwrap()["result"];
        assert_eq!(
            result["range"]["start"]["character"], offsets[expected],
            "{result:?}"
        );
    }
}
