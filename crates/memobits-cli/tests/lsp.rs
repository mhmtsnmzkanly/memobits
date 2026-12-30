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
        "[package]\nname='lsp-demo'\n[host.cli]\nentry='main::main'\npermissions.required=['console','args','custom']\n[host.cli.custom]\nscore={params=['i32'],result='i32'}\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\nimport=['api::answer']\n",
    );
    fixture.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\n[host.cli]\nentry='api::answer'\n\
         [exports]\nanswer='api::answer'\n",
    );
    fixture.write("geometry/src/api.mb", "pub fn answer() -> i32 { 42 }\n");
    let module_only_source =
        "use geometry; use host::cli::io; use host::cli::args as argv; use host::cli::custom as app;\nfn call() -> i32 { geometry::answer() }\n";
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
    let console_items = module_completion["result"]["items"].as_array().unwrap();
    assert!(console_items
        .iter()
        .any(|item| item["label"] == "app::score"));
    assert!(console_items
        .iter()
        .any(|item| item["label"] == "argv::get"));
    assert!(console_items
        .iter()
        .any(|item| item["label"] == "io::write_str"));
    assert!(!console_items
        .iter()
        .any(|item| item["label"] == "io::console_granted"));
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
    assert!(
        diagnostics.iter().any(|packet| {
            packet["params"]["uri"] == lib_uri
                && packet["params"]["version"] == 2
                && packet["params"]["diagnostics"] == json!([])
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

#[test]
fn equivalent_file_uris_share_one_open_buffer_and_workspace() {
    let fixture = Fixture::new("memobits-lsp-alias");
    fixture.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='main::main'\n",
    );
    fixture.write("src/main.mb", "fn main() -> i32 { 7 }\n");
    let root = path_to_uri(&fixture.0).unwrap();
    let disk = format!("{root}/src/main.mb");
    let client = format!("{root}/src/%6dain.mb");
    let alternate = root.replacen("file:///", "file://localhost/", 1);
    let mut input = Vec::new();
    for packet in [
        json!({"id":1,"method":"initialize","params":{"workspaceFolders":[{"uri":root},{"uri":alternate}]}}),
        json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":client,"version":1,"text":"fn main() -> i32 { true }\n"}}}),
        json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":disk,"version":2},"contentChanges":[{"text":"fn main() -> i32 { 42 }\n"}]}}),
        // A stale edit must not replace the open snapshot or republish it.
        json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":disk,"version":1},"contentChanges":[{"text":"fn main("}]}}),
        json!({"method":"workspace/didChangeWorkspaceFolders","params":{"event":{"removed":[{"uri":alternate}],"added":[]}}}),
        json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":disk}}}),
        json!({"id":2,"method":"shutdown"}),
        json!({"method":"exit"}),
    ] {
        frame(packet, &mut input);
    }
    let output = fixture.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    let messages = packets(&output.stdout);
    let diagnostics: Vec<_> = messages
        .iter()
        .filter(|m| m["method"] == "textDocument/publishDiagnostics")
        .map(|m| &m["params"])
        .collect();
    assert_eq!(diagnostics.len(), 4, "{diagnostics:#?}");
    assert!(diagnostics.iter().all(|p| p["uri"] == client));
    assert_eq!(diagnostics[0]["version"], 1);
    let errors = diagnostics[0]["diagnostics"].as_array().unwrap();
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert_eq!(errors[0]["code"], "TE002");
    assert_eq!(diagnostics[1]["version"], 2);
    assert_eq!(diagnostics[2]["version"], 2);
    assert!(diagnostics[1..]
        .iter()
        .all(|p| p["diagnostics"] == json!([])));
}

fn session(f: &Fixture, requests: Vec<Value>) -> Vec<Value> {
    let mut input = Vec::new();
    for packet in requests.into_iter().chain([
        json!({"id":900,"method":"shutdown"}),
        json!({"method":"exit"}),
    ]) {
        frame(packet, &mut input);
    }
    let output = f.run_with_stdin(&["lsp"], &input);
    assert!(output.status.success(), "{output:?}");
    packets(&output.stdout)
}

#[test]
fn rename_references_and_tokens_use_the_open_snapshot_and_utf16() {
    let f = Fixture::new("memobits-lsp-symbols");
    f.write(
        "project.toml",
        "[package]\nname='demo'\nversion='1.0.0'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 0 }");
    f.write("src/lib.mb", "pub fn answer() -> i32 { 42 }");
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/%6dain.mb");
    let lib = format!("{root}/src/lib.mb");
    let text="use lib::answer;\nfn main() -> i32 { let note := \"🌙\"; let value := answer(); { let value := 0; } value }";
    let line = text.lines().nth(1).unwrap();
    let col = |word: &str| line[..line.find(word).unwrap()].encode_utf16().count();
    let request = |id, method: &str, at, new: &str| {
        json!({"id":id,"method":format!("textDocument/{method}"),"params":{
            "textDocument":{"uri":uri},"position":{"line":1,"character":at},"newName":new,
            "context":{"includeDeclaration":id!=5}
        }})
    };
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":2,"text":text}}}),
            request(2, "references", col("answer()"), ""),
            request(3, "rename", col("answer()"), "compute"),
            request(4, "rename", col("value }"), "total"),
            request(5, "references", col("value :="), ""),
            request(6, "semanticTokens/full", 0, ""),
            request(7, "rename", col("value }"), "note"),
            request(8, "rename", col("value }"), "if"),
            request(9, "prepareRename", col("value }") + 1, ""),
            request(10, "prepareRename", col("answer()"), ""),
            json!({"id":11,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":uri}}}),
        ],
    );
    let result = |id: i32| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    assert_eq!(result(1)["capabilities"]["renameProvider"], true);
    assert_eq!(result(9)["placeholder"], "value");
    assert_eq!(result(9)["range"], result(4)["changes"][&uri][1]["range"]);
    assert_eq!(result(10)["placeholder"], "answer");
    assert_eq!(result(10)["range"], result(3)["changes"][&uri][1]["range"]);
    assert_eq!(result(11)[0]["location"]["uri"], uri);
    assert_eq!(result(11)[0]["name"], "main");
    assert_eq!(result(2).as_array().unwrap().len(), 3);
    assert_eq!(result(3)["changes"][&lib][0]["newText"], "compute");
    assert_eq!(result(3)["changes"][&uri].as_array().unwrap().len(), 2);
    let edits = result(4)["changes"][&uri].as_array().unwrap();
    assert_eq!(edits.len(), 2);
    assert_eq!(edits[0]["range"]["start"]["character"], col("value :="));
    assert_eq!(edits[1]["range"]["start"]["character"], col("value }"));
    assert_eq!(result(5).as_array().unwrap().len(), 1);
    assert!(result(7).is_null());
    assert!(result(8).is_null());
    let mut position = (0, 0);
    let mut positions = Vec::new();
    for group in result(6)["data"].as_array().unwrap().chunks(5) {
        let values: Vec<_> = group.iter().map(|v| v.as_u64().unwrap() as usize).collect();
        if values[0] > 0 {
            position.0 += values[0];
            position.1 = 0;
        }
        position.1 += values[1];
        positions.push((position, values[2], values[3]));
    }
    assert!(positions.contains(&((1, col("answer()")), 6, 2)));
    assert!(positions.contains(&((1, col("\"🌙\"")), 4, 5)));
}

#[test]
fn closed_removed_files_and_replaced_uri_spellings_clear_diagnostics() {
    for missing in [false, true] {
        check_removed_folder(missing);
    }
}

fn check_removed_folder(missing: bool) {
    let f = Fixture::new("memobits-lsp-close");
    for dir in ["", "nested/"] {
        f.write(
            format!("{dir}project.toml"),
            "[package]\nname='demo'\n[host.cli]\nentry='main::main'\n",
        );
        f.write(format!("{dir}src/main.mb"), "fn main() -> i32 { 42 }");
    }
    if missing {
        f.write("project.toml", "[package]\nname='demo'\n[host.cli]\nentry='main::main'\n[dependencies.missing]\ntype='source'\npath='missing'\nimport=[]\n");
    }
    f.write("nested/src/bad.mb", "fn invalid( {}");
    f.write("src/lib.mb", "pub fn answer() -> i32 { 42 }");
    let root = path_to_uri(&f.0).unwrap();
    let child = format!("{root}/nested");
    let main = format!("{root}/src/main.mb");
    let lib = format!("{root}/src/lib.mb");
    let bad = format!("{child}/src/bad.mb");
    let alias = bad.replace("bad.mb", "%62ad.mb");
    let open = |uri: &str, text: &str| json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"text":text,"version":1}}});
    let close =
        |uri: &str| json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":uri}}});
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"workspaceFolders":[{"uri":root},{"uri":child}]}}),
            open(&main, "use lib::answer; fn main() -> i32 { answer() }"),
            open(&alias, "fn valid() {}"),
            open(&lib, "pub fn answer() -> bool { true }"),
            close(&lib),
            json!({"id":37,"method":"textDocument/definition","params":{"textDocument":{"uri":main},"position":{"line":0,"character":37}}}),
            json!({"method":"workspace/didChangeWorkspaceFolders","params":{"event":{"removed":[{"uri":child}],"added":[]}}}),
            close(&alias),
            json!({"method":"textDocument/didSave","params":{"textDocument":{"uri":main}}}),
        ],
    );
    let reports = |uri: &str| {
        messages
            .iter()
            .filter(|m| m["params"]["uri"] == uri)
            .map(|m| m["params"]["diagnostics"].as_array().unwrap().len())
            .collect::<Vec<_>>()
    };
    let parent = reports(&main);
    if !missing {
        assert!(parent.contains(&1), "{parent:?}");
    }
    assert_eq!(
        messages.iter().find(|m| m["id"] == 37).unwrap()["result"]["uri"],
        lib
    );
    assert_eq!(parent.last(), Some(&0));
    let removed = reports(&bad);
    assert!(removed[0] > 0);
    assert_eq!(&removed[1..], &[0]);
    assert!(reports(&alias).iter().all(|n| *n == 0));
}

#[test]
fn rename_preserves_parentheses_and_rejects_ambiguous_or_manifest_bindings() {
    let f = Fixture::new("memobits-lsp-rename-boundaries");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='main::main'\n[host.core]\nentry='main::work'\n",
    );
    let text = "fn work() -> i32 { 42 }\nfn main() -> i32 { let x := work(); (x) }";
    f.write("src/main.mb", text);
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let rename = |id, line, character| json!({"id":id,"method":"textDocument/rename","params":{"textDocument":{"uri":uri},"position":{"line":line,"character":character},"newName":"fresh"}});
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            rename(2, 0, 4),
            rename(3, 1, 23),
            json!({"id":4,"method":"textDocument/prepareRename","params":{"textDocument":{"uri":uri},"position":{"line":0,"character":4}}}),
        ],
    );
    let result = |id: i32| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    assert!(result(2).is_null());
    assert!(result(4).is_null());
    let edits = result(3)["changes"][&uri].as_array().unwrap();
    assert_eq!(edits.len(), 2);
    assert_eq!(
        edits[1]["range"]["start"]["character"],
        text.lines().nth(1).unwrap().rfind('x').unwrap()
    );
}

#[test]
fn interpolated_alias_references_and_comments_have_exact_spans() {
    let f = Fixture::new("memobits-alias-spans");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/lib.mb", "pub fn work() -> i32 { 42 }");
    let text="use lib::work as worker;\nfn main() -> i32 { let t := \"{worker()}\"; let x := worker(); (/* comment */ x) }";
    f.write("src/main.mb", text);
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let at = |word: &str| text.lines().nth(1).unwrap().find(word).unwrap();
    let req = |id, method, word| json!({"id":id,"method":method,"params":{"textDocument":{"uri":uri},"position":{"line":1,"character":at(word)},"context":{"includeDeclaration":true},"newName":"fresh"}});
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            req(2, "textDocument/references", "worker()"),
            req(3, "textDocument/rename", "comment"),
            req(4, "textDocument/rename", "x :="),
            req(5, "textDocument/prepareRename", "worker()"),
            req(6, "textDocument/prepareRename", "comment"),
        ],
    );
    let result = |id: i32| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    assert_eq!(result(2).as_array().unwrap().len(), 4);
    assert!(result(3).is_null());
    assert!(result(5).is_null());
    assert!(result(6).is_null());
    assert_eq!(
        result(4)["changes"][&uri][1]["range"]["start"]["character"],
        at("x)")
    );
}

#[test]
fn queued_feature_cancellations_return_no_edits_or_tokens() {
    let f = Fixture::new("memobits-lsp-cancel-features");
    let mut requests = vec![json!({"id":1,"method":"initialize","params":{}})];
    for (id, method) in [
        (2, "textDocument/references"),
        (3, "textDocument/rename"),
        (4, "textDocument/semanticTokens/full"),
        (5, "textDocument/prepareRename"),
        (6, "textDocument/documentSymbol"),
    ] {
        requests.push(json!({"method":"$/cancelRequest","params":{"id":id}}));
        requests.push(json!({"id":id,"method":method,"params":{}}));
    }
    let messages = session(&f, requests);
    for id in 2..=6 {
        let response = messages.iter().find(|m| m["id"] == id).unwrap();
        assert_eq!(response["error"]["code"], -32800);
        assert!(response.get("result").is_none());
    }
}

#[test]
fn relocated_example_reports_the_cli_dependency_error_before_opening_source() {
    let f = Fixture::new("mb-relocated");
    // Keep all three parent segments of the example's dependency path inside
    // the fixture. This copy deliberately lacks the portable library.
    let moved = "sample/apps/moved # ü";
    let manifest = format!("{moved}/project.toml");
    let toml = include_str!("../../../examples/apps/reading-parser/project.toml");
    f.write(&manifest, toml);
    f.write(
        format!("{moved}/src/main.mb"),
        include_str!("../../../examples/apps/reading-parser/src/main.mb"),
    );
    let cli = f.run(&["check", "--project", &manifest]);
    assert!(!cli.status.success());
    let stderr = String::from_utf8(cli.stderr).unwrap();
    let root = path_to_uri(&f.0.join(moved)).unwrap();
    let uri = path_to_uri(&f.0.join(&manifest)).unwrap();
    let replies = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"initialized","params":{}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{
                "uri":uri,"languageId":"toml","version":1,"text":toml
            }}}),
        ],
    );
    assert_eq!(
        replies[0]["result"]["capabilities"]["textDocumentSync"]["save"],
        true
    );
    // The first publication contains only the manifest error, with no
    // empty report for the clean, closed main module.
    assert_eq!(replies[1]["params"]["uri"], uri);
    let reports: Vec<_> = replies
        .iter()
        .filter(|p| p["params"]["uri"] == uri)
        .collect();
    assert_eq!(reports.len(), 2, "{replies:?}");
    for report in reports {
        let errors = report["params"]["diagnostics"].as_array().unwrap();
        assert_eq!(errors.len(), 1, "{errors:?}");
        assert_eq!(errors[0]["code"], "PE001");
        let message = errors[0]["message"].as_str().unwrap();
        assert!(
            stderr.contains(&format!("error[PE001]: {message}")),
            "{stderr} {message}"
        );
    }
}

fn check_project_input_alias(f: &Fixture, name: &str, code: &str) {
    let root = path_to_uri(&f.0).unwrap();
    let logical = format!("{root}/{name}");
    let client = logical
        .replacen("file:///", "file://localhost/", 1)
        .replace(&format!("/{name}"), &format!("/%70{}", &name[1..]));
    let replies = session(
        f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"initialized","params":{}}),
            // This draft must never reach either the source parser or the disk loader.
            json!({"method":"textDocument/didOpen","params":{"textDocument":{
                "uri":client,"version":1,"text":"("
            }}}),
            json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":logical}}}),
        ],
    );
    let reports: Vec<_> = replies
        .iter()
        .filter(|p| {
            p["method"] == "textDocument/publishDiagnostics"
                && p["params"]["uri"] != format!("{root}/src/main.mb")
        })
        .map(|p| &p["params"])
        .collect();
    assert_eq!(reports.len(), 5, "{replies:?}");
    for (report, expected) in reports
        .iter()
        .zip([&logical, &logical, &client, &client, &logical])
    {
        assert_eq!(report["uri"], *expected);
        assert!(report.get("version").is_none());
    }
    let errors = reports[0]["diagnostics"].as_array().unwrap();
    assert_eq!(errors.len(), 1, "{reports:?}");
    assert_eq!(errors[0]["code"], code);
    assert_eq!(reports[1]["diagnostics"], json!([]));
    assert_eq!(reports[2]["diagnostics"], reports[0]["diagnostics"]);
    assert_eq!(reports[3]["diagnostics"], json!([]));
    assert_eq!(reports[4], reports[0]);
}

#[test]
fn project_input_diagnostics_follow_client_aliases_and_clear_previous_uris() {
    for (name, contents, code) in [
        ("project.toml", "[package", "PE002"),
        ("policy.json", "{", "PE003"),
    ] {
        let f = Fixture::new("mb-input-alias");
        f.write("src/main.mb", "");
        f.write(name, contents);
        check_project_input_alias(&f, name, code);
    }
}

#[cfg(unix)]
#[test]
fn symlinked_manifest_keeps_its_logical_uri_and_disk_diagnostic() {
    let f = Fixture::new("mb-linked-manifest");
    f.write("src/main.mb", "");
    f.write(
        "other.toml",
        include_str!("../../../examples/apps/reading-parser/project.toml")
            .replace("../../../crates/memobits-core/portable", "missing"),
    );
    std::os::unix::fs::symlink("other.toml", f.0.join("project.toml")).unwrap();
    check_project_input_alias(&f, "project.toml", "PE001");
}

#[test]
fn dependency_overlays_recheck_aliased_calls_and_report_invalid_bodies() {
    for memory in ["internal", "isolated"] {
        let f = Fixture::new("mb-aliased-overlay");
        let dependency = format!("type='source'\npath='lib'\nimport=[]\nmemory='{memory}'\n");
        f.write(
            "project.toml",
            format!(
                "[package]\nname='app'\n[host.cli]\nentry='main::main'\n\
                 [dependencies.left]\n{dependency}[dependencies.right]\n{dependency}"
            ),
        );
        f.write(
            "lib/project.toml",
            "[package]\nname='common'\n[exports]\nanswer='api::answer'\n",
        );
        let saved = "pub fn answer() -> i32 { 42 }";
        f.write("lib/src/api.mb", saved);
        f.write(
            "src/main.mb",
            "fn main() -> i32 { left::answer(); right::answer() }",
        );
        let root = path_to_uri(&f.0).unwrap();
        let main = format!("{root}/src/main.mb");
        let api = format!("{root}/lib/src/api.mb");
        let hover = |id| {
            json!({"id":id,"method":"textDocument/hover","params":{
                "textDocument":{"uri":main},"position":{"line":0,"character":4}
            }})
        };
        let edit = |version, text: &str| {
            json!({"method":"textDocument/didChange","params":{
                "textDocument":{"uri":api,"version":version},"contentChanges":[{"text":text}]
            }})
        };
        let messages = session(
            &f,
            vec![
                json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
                json!({"method":"textDocument/didOpen","params":{"textDocument":{
                    "uri":api,"version":1,"text":"pub fn answer() -> bool { true }"
                }}}),
                hover(2),
                // A client's file notification must recheck the caller
                // without replacing the dependency draft with saved bytes.
                json!({"method":"workspace/didChangeWatchedFiles","params":{
                    "changes":[{"uri":api,"type":2}]
                }}),
                edit(2, "pub fn answer() -> i32 { false }"),
                hover(3),
                edit(3, "pub fn answer() -> i32 { 43 }"),
                hover(4),
                json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":api}}}),
                hover(5),
            ],
        );
        let reports = |uri: &str| {
            messages
                .iter()
                .filter(|m| {
                    m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri
                })
                .map(|m| &m["params"])
                .collect::<Vec<_>>()
        };
        let mismatch = |p: &Value| {
            p["diagnostics"]
                .as_array()
                .unwrap()
                .iter()
                .any(|d| d["code"] == "TE002")
        };
        let client = reports(&main);
        assert_eq!(client.len(), 5, "{memory}: {client:?}");
        assert!(mismatch(client[0]), "{memory}: {client:?}");
        assert_eq!(client[0], client[1], "{memory}: {client:?}");
        assert_eq!(client.last().unwrap()["diagnostics"], json!([]));
        let dependency = reports(&api);
        assert!(
            dependency.iter().any(|p| p["version"] == 2 && mismatch(p)),
            "{memory}: {dependency:?}"
        );
        assert!(
            dependency
                .iter()
                .any(|p| p["version"] == 3 && p["diagnostics"] == json!([])),
            "{memory}: {dependency:?}"
        );
        assert_eq!(
            std::fs::read_to_string(f.0.join("lib/src/api.mb")).unwrap(),
            saved
        );
    }
}

#[test]
fn shared_dependency_preserves_aliases_and_keeps_roots_isolated() {
    let f = Fixture::new("memobits-lsp-shared");
    f.write(
        "lib/project.toml",
        "[package]\nname='common'\n[exports]\nanswer='api::answer'\n",
    );
    f.write(
        "lib/src/api.mb",
        "pub fn answer() -> i32 { 42 } pub fn hidden() {}",
    );
    let mut roots = vec![];
    let mut requests = vec![];
    let base = path_to_uri(&f.0).unwrap();
    for (id, name) in [(2, "one"), (3, "two")] {
        f.write(format!("{name}/project.toml"), format!("[package]\nname='{name}'\n[host.cli]\nentry='main::main'\n[dependencies.left]\ntype='source'\npath='../lib'\nimport=[]\n[dependencies.right]\ntype='source'\npath='../lib'\nimport=[]\n"));
        let source =
            "use left::answer as a; use right::answer as b; fn main() -> i32 { a() + b() }";
        f.write(format!("{name}/src/main.mb"), source);
        let root = format!("{base}/{name}");
        roots.push(json!({"uri":root}));
        let uri = format!("{root}/src/main.mb");
        requests.push(json!({"id":id+10,"method":"textDocument/completion","params":{"textDocument":{"uri":uri},"position":{"line":0,"character":source.rfind("a()").unwrap()}}}));
        for (offset, call) in [(0, "a()"), (2, "b()")] {
            requests.push(json!({"id":id+offset,"method":"textDocument/definition","params":{"textDocument":{"uri":uri},"position":{"line":0,"character":source.rfind(call).unwrap()}}}));
        }
    }
    requests.insert(
        0,
        json!({"id":1,"method":"initialize","params":{"workspaceFolders":roots}}),
    );
    let messages = session(&f, requests);
    for id in 12..=13 {
        let labels = messages.iter().find(|m| m["id"] == id).unwrap()["result"]["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["label"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert!(labels.contains(&"a") && labels.contains(&"b"), "{labels:?}");
        assert!(!labels.contains(&"hidden"));
    }
    for id in 2..=5 {
        let response = messages.iter().find(|m| m["id"] == id).unwrap();
        assert_eq!(
            response["result"]["uri"],
            format!("{base}/lib/src/api.mb"),
            "{response}"
        );
    }
}

#[test]
fn package_local_imports_never_redirect_rename_to_a_dependency() {
    let f = Fixture::new("memobits-lsp-import-owner");
    f.write("project.toml","[package]\nname='app'\n[host.cli]\nentry='main::main'\n[dependencies.left]\ntype='source'\npath='lib'\nimport=[]\n");
    f.write("src/helpers.mb", "pub fn work() -> i32 { 21 }");
    f.write(
        "src/main.mb",
        "use helpers::work; use left::answer; fn main() -> i32 { work() + answer() }",
    );
    f.write(
        "lib/project.toml",
        "[package]\nname='left'\n[exports]\nanswer='api::answer'\n",
    );
    f.write(
        "lib/src/helpers.mb",
        "pub fn work() -> i32 { 21 } pub fn compute() -> i32 { 7 }",
    );
    let foreign = "use helpers::work as w; pub fn answer() -> i32 { w() }";
    f.write("lib/src/api.mb", foreign);
    let root = path_to_uri(&f.0).unwrap();
    let helper = format!("{root}/src/helpers.mb");
    let api = format!("{root}/lib/src/api.mb");
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"id":2,"method":"textDocument/definition","params":{"textDocument":{"uri":api},"position":{"line":0,"character":foreign.rfind("w()").unwrap()}}}),
            json!({"id":3,"method":"textDocument/references","params":{"textDocument":{"uri":helper},"position":{"line":0,"character":8},"context":{"includeDeclaration":true}}}),
            json!({"id":4,"method":"textDocument/rename","params":{"textDocument":{"uri":helper},"position":{"line":0,"character":8},"newName":"compute"}}),
        ],
    );
    let result = |id| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    assert_eq!(result(2)["uri"], format!("{root}/lib/src/helpers.mb"));
    let sites = result(3).as_array().unwrap();
    assert_eq!(sites.len(), 3, "{sites:?}");
    assert!(sites.iter().all(|m| m["uri"] != api));
    let edits = result(4)["changes"].as_object().unwrap();
    assert_eq!(edits.len(), 2);
    assert!(!edits.contains_key(&api));
}

#[test]
fn grouped_rename_edits_every_import_and_preserves_each_alias() {
    let f = Fixture::new("memobits-grouped-rename");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/helpers.mb", "pub fn work() -> i32 { 21 }");
    let source = "use helpers::{work as a, work as b}; fn main() -> i32 { a() + b() }";
    f.write("src/main.mb", source);
    let root = path_to_uri(&f.0).unwrap();
    let main = format!("{root}/src/main.mb");
    let position = json!({"line":0,"character":source.rfind("a()").unwrap()});
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"id":2,"method":"textDocument/references","params":{"textDocument":{"uri":main},"position":position,"context":{"includeDeclaration":true}}}),
            json!({"id":3,"method":"textDocument/rename","params":{"textDocument":{"uri":main},"position":position,"newName":"compute"}}),
        ],
    );
    let result = |id| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    assert_eq!(result(2).as_array().unwrap().len(), 5);
    let edits = result(3)["changes"][&main].as_array().unwrap();
    assert_eq!(edits.len(), 2);
    for (edit, (start, _)) in edits.iter().zip(source.match_indices("work")) {
        assert_eq!(edit["range"]["start"]["character"], start);
    }
}

#[test]
fn grouped_constant_definition_points_to_the_declaration_after_a_forward_use() {
    let f = Fixture::new("group-lsp");
    f.write(
        "project.toml",
        "[package]\nname='group'\n[host.cli]\nentry='main::main'\n",
    );
    let text = "const { A: i32 = B, B: i32 = 42 };\nfn main() -> i32 { A }";
    f.write("src/main.mb", text);
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":text}}}),
            json!({"id":2,"method":"textDocument/definition","params":{"textDocument":{"uri":uri},"position":{"line":0,"character":text.find("B,").unwrap()}}}),
            json!({"id":3,"method":"textDocument/documentSymbol","params":{"textDocument":{"uri":uri}}}),
        ],
    );
    let outline = &messages.iter().find(|m| m["id"] == 3).unwrap()["result"];
    assert_eq!(outline[1]["name"], "B");
    assert_eq!(outline[1]["kind"], 21);
    assert_eq!(
        outline[1]["location"]["range"]["start"]["character"],
        text.find("B:").unwrap()
    );
    let answer = &messages.iter().find(|m| m["id"] == 2).unwrap()["result"];
    let target = answer.get(0).unwrap_or(answer);
    assert_eq!(
        target["range"]["start"],
        json!({"line":0,"character":text.find("B:").unwrap()}),
        "{messages:?}"
    );
}

#[test]
fn membership_diagnostics_clear_when_the_needle_type_matches() {
    let f = Fixture::new("membership-lsp");
    f.write(
        "project.toml",
        "[package]\nname='membership'\n[host.cli]\nentry='main::main'\n",
    );
    let text="fn main() -> i32 { let ids: array<u8, 2> = [1, 2]; if 42i32 not in ids { 42 } else { 0 } }";
    f.write("src/main.mb", text);
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":text}}}),
            json!({"id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":uri},"position":{"line":0,"character":4}}}),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":text.replace("42i32","42u8")}]}}),
            json!({"id":3,"method":"textDocument/hover","params":{"textDocument":{"uri":uri},"position":{"line":0,"character":4}}}),
        ],
    );
    for version in [1, 2] {
        let packet = messages
            .iter()
            .find(|m| {
                m["method"] == "textDocument/publishDiagnostics"
                    && m["params"]["version"] == version
            })
            .unwrap_or_else(|| panic!("{messages:?}"));
        let diagnostics = packet["params"]["diagnostics"].as_array().unwrap();
        if version == 1 {
            assert!(
                diagnostics.iter().any(|d| d["code"] == "TE002"),
                "{messages:?}"
            );
        } else {
            assert!(diagnostics.is_empty(), "{messages:?}");
        }
    }
}

// Compare the same source revision at the actual CLI and stdio boundaries.
// All primary spans in this corpus fit on one line.
fn check_clients(source: &str, expected: &[&str]) {
    let f = Fixture::new("client-parity");
    f.write(
        "project.toml",
        "[package]\nname='parity'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", source);
    let cli = f.run(&["check"]);
    assert_eq!(
        cli.status.success(),
        expected.is_empty(),
        "{source}: {cli:?}"
    );
    let stderr = String::from_utf8(cli.stderr).unwrap();
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let replies = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":source}}}),
        ],
    );
    let published = replies
        .iter()
        .find(|m| m["params"]["uri"] == uri && m["params"]["version"] == 1)
        .unwrap_or_else(|| panic!("{replies:?}"));
    let errors: Vec<_> = published["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|d| d["severity"] == 1)
        .collect();
    let codes: Vec<_> = errors.iter().map(|d| d["code"].as_str().unwrap()).collect();
    assert_eq!(codes, expected, "{source}: {stderr}, {errors:?}");
    let mut lines = stderr.lines().filter(|line| {
        line.starts_with("error[")
            || line.starts_with(" note: ")
            || line.starts_with(" --> ")
            || line.starts_with("   | ")
    });
    for error in errors {
        let header = format!(
            "error[{}]: {}",
            error["code"].as_str().unwrap(),
            error["message"].as_str().unwrap()
        );
        assert_eq!(lines.next(), Some(header.as_str()), "{stderr}");
        let related = error["relatedInformation"].as_array().into_iter().flatten();
        for entry in std::iter::once(None).chain(related.map(Some)) {
            let range = match entry {
                None => &error["range"],
                Some(note) => {
                    let expected = format!(" note: {}", note["message"].as_str().unwrap());
                    assert_eq!(lines.next(), Some(expected.as_str()));
                    assert_eq!(note["location"]["uri"], uri);
                    &note["location"]["range"]
                }
            };
            let row = range["start"]["line"].as_u64().unwrap() as usize;
            assert_eq!(range["start"]["line"], range["end"]["line"]);
            let line = source.split('\n').nth(row).unwrap();
            let column = |edge: &str| {
                let units = range[edge]["character"].as_u64().unwrap() as usize;
                let prefix = line.encode_utf16().take(units).collect::<Vec<_>>();
                assert_eq!(prefix.len(), units);
                String::from_utf16(&prefix).unwrap().chars().count()
            };
            let start = column("start");
            let len = (column("end") - start).max(1);
            let suffix = format!("main.mb:{}:{}", row + 1, start + 1);
            assert!(
                lines.next().unwrap().ends_with(&suffix),
                "{stderr} {suffix}"
            );
            assert_eq!(
                lines.next().unwrap(),
                format!("   | {}{}", " ".repeat(start), "^".repeat(len))
            );
        }
    }
    // A malformed entry has no declaration. The CLI also reports the
    // project-level error, which has no source span for the editor.
    if source == "fn main() -> i32 { 42" {
        assert_eq!(
            lines.next(),
            Some("error[ME006]: definition 'main::main' does not exist")
        );
    }
    assert_eq!(lines.next(), None, "{stderr}");
}

#[test]
fn cli_and_editor_agree_on_valid_syntax_type_and_ownership_revisions() {
    for (source, expected) in [
        ("fn main() -> i32 { 42 }", &[][..]),
        ("fn main() -> i32 { let a := [1, 2]; if 2 in a { 42 } else { 0 } }", &[]),
        ("fn main() -> i32 { /* 🌙 */ true }", &["TE002"]),
        ("fn main() -> i32 { let text := \"a\".concat(\"b\"); let moved := text; text.len() as i32 }", &["BE001"]),
        ("fn main() -> i32 { 42", &["SE002", "SE002"]),
        ("fn first() -> u32 { true }\r\nfn main() -> i32 { false }", &["TE002","TE002"]),
    ] { check_clients(source,expected); }
}

#[test]
fn cli_and_editor_agree_on_core_record_layout_and_call_boundaries() {
    let mixed = r#"type Queues { head: array<u32, 2>, data: List<u32> }
fn main() -> i32 {
    var q := Queues { head: [0; 2], data: [] };
    q.data.push(42);
    q.data[q.head[0]] as i32
}"#;
    check_clients(mixed, &[]);
    check_clients(
        "type Bucket { items: List<u32>, tag: array<u64, 536870912> } fn main() {}",
        &["LE900"],
    );
    check_clients(
        &mixed
            .replace("array<u32, 2>", "u32")
            .replace("[0; 2]", "0")
            .replace("q.head[0]", "q.head"),
        &[],
    );
    check_clients(
        r#"type Record { pair: (string, string), count: u32 }
fn consume(record: Record) {}
fn main() {
    let left := "a".concat("");
    let right := "b".concat("");
    let pair := (left, right);
    consume(Record { pair: pair, count: 0 });
}"#,
        &[],
    );
}

#[test]
fn editor_replays_ownership_and_lookup_regressions_with_the_cli() {
    check_clients(
        r#"fn read(items: borrow List<string?>) -> u32? { let x := items[0]?; Some(x.len()) }
fn main() -> i32 { let items: List<string?> = [Some("ok")]; (read(items.borrow()) ?? 0) as i32 }"#,
        &["TE022"],
    );
    for source in [
        r#"type Ctx { pub msg: string }
type Hook = fn(share Ctx);
fn hook(ctx: share Ctx) { ctx.msg = "up".concat("dated"); }
fn run(hooks: borrow List<Hook>, ctx: share Ctx) { hooks[0](ctx); }
fn main() -> i32 { let hooks: List<Hook> = [hook]; var c := Ctx { msg: "" }; run(hooks.borrow(), c.share()); 42 }"#,
        r#"fn fetch() -> List<u32>? { let data: List<u32> = [1]; Some(data) }
fn go() -> i32? { var q: List<u32> = [2, 3]; q = fetch()?; Some(q.len() as i32) }
fn main() -> i32 { 41 + (go() ?? 0) }"#,
        r#"type Ev { pub page: string }
fn make(s: string?) -> Ev { Ev { page: s ?? "" } }
fn main() -> i32 { let e := make(None); 42 + e.page.len() as i32 }"#,
        "fn main() -> i32 { let n: u32? = Some(41); (n?.checked_add(1) ?? 0) as i32 }",
        "fn take(xs: List<u32>) -> u32 { xs.len() } fn main() -> i32 { 42 + take([]) as i32 }",
    ] {
        check_clients(source, &[]);
    }
    check_clients(
        r#"type State { text: string, hits: i32 }
extend State { fn change(share self) { let live := self.text.borrow(); self.text = "new"; self.hits++; assert(live.len() > 0); } }
fn main() -> i32 { var s := State { text: "old", hits: 0 }; s.change(); 42 }"#,
        &["BE005"],
    );
}

#[test]
fn dependency_edits_invalidate_exports_and_stale_versions_do_not_restore_them() {
    let f = Fixture::new("dependency-replay");
    f.write("project.toml", "[package]\nname='consumer'\n[host.cli]\nentry='main::main'\n[dependencies.foo]\ntype='source'\npath='dep'\nimport=[]\n");
    f.write("dep/project.toml","[package]\nname='library'\nversion='0.1.0'\n[host.cli]\nentry='api::main'\n[exports]\nanswer='api::id'\n");
    f.write("dep/src/foo.mb", "pub fn value() -> i32 { 42 }");
    let source = "use foo::answer; fn main() -> i32 { answer() }";
    let good = "pub fn id() -> i32 { foo::value() } fn main() -> i32 { 0 }";
    let missing = "pub fn changed() -> i32 { 42 } fn main() -> i32 { 0 }";
    let wrong = "pub fn id() -> bool { false } fn main() -> i32 { 0 }";
    f.write("src/main.mb", source);
    for (text, code) in [(missing, "PE003"), (wrong, "TE002"), (good, "")] {
        f.write("dep/src/api.mb", text);
        let result = f.run(&["check"]);
        assert_eq!(result.status.success(), code.is_empty(), "{result:?}");
        if !code.is_empty() {
            assert!(
                String::from_utf8_lossy(&result.stderr).contains(code),
                "{result:?}"
            );
        }
    }
    // Only an unsaved edit restores the exported name. Navigation and
    // diagnostics must use the same overlay, including after a stale edit.
    f.write("dep/src/api.mb", missing);
    let root = path_to_uri(&f.0).unwrap();
    let main = format!("{root}/src/main.mb");
    let dep = format!("{root}/dep/src/api.mb");
    let manifest = format!("{root}/project.toml");
    let edit = |version, text: &str| json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":dep,"version":version},"contentChanges":[{"text":text}]}});
    let definition = |id| json!({"id":id,"method":"textDocument/definition","params":{"textDocument":{"uri":main},"position":{"line":0,"character":source.rfind("answer()").unwrap()}}});
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":main,"version":1,"text":source}}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":dep,"version":1,"text":good}}}),
            edit(2, wrong),
            edit(3, missing),
            edit(2, good),
            definition(2),
            edit(4, good),
            definition(3),
        ],
    );
    // The unsaved export repair must also restore the unopened sibling
    // to the workspace inventory, even though the disk graph is invalid.
    let sibling = format!("{root}/dep/src/foo.mb");
    assert!(
        messages.iter().any(|message| {
            message["params"]["uri"] == sibling && message["params"]["diagnostics"] == json!([])
        }),
        "{messages:#?}"
    );
    let codes = |uri: &str| {
        messages
            .iter()
            .filter(|m| m["params"]["uri"] == uri)
            .map(|m| {
                m["params"]["diagnostics"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|d| d["code"].as_str().unwrap())
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        codes(&main),
        vec![vec![], vec![], vec!["TE002"], vec![], vec![]]
    );
    let result = |id| &messages.iter().find(|msg| msg["id"] == id).unwrap()["result"];
    assert!(result(2).is_null(), "{:?}", result(2));
    assert_eq!(result(3)["uri"], dep);
    assert_eq!(
        codes(&manifest),
        vec![vec!["PE003"], vec![], vec!["PE003"], vec![]]
    );
}

#[test]
fn removing_and_restoring_an_imported_enum_function_updates_the_consumer() {
    let f = Fixture::new("enum-replay");
    f.write(
        "project.toml",
        "[package]\nname='lookup'\n[host.cli]\nentry='main::main'\n",
    );
    let source = "use a; use a::E; fn main() -> i32 { match E::parse() { E::A => 42 } }";
    f.write("src/main.mb", source);
    let missing = "pub type E [A]";
    let good = "pub type E [A] pub extend E { pub fn parse() -> E { E::A } }";
    f.write("src/a.mb", missing);
    let bad = f.run(&["check"]);
    assert!(!bad.status.success());
    assert!(
        String::from_utf8_lossy(&bad.stderr).contains("ME006"),
        "{bad:?}"
    );
    f.write("src/a.mb", good);
    assert!(f.run(&["check"]).status.success());
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let api = format!("{root}/src/a.mb");
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":source}}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":api,"version":1,"text":missing}}}),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":api,"version":2},"contentChanges":[{"text":good}]}}),
        ],
    );
    let updates = messages
        .iter()
        .filter(|m| m["params"]["uri"] == uri)
        .map(|m| &m["params"]["diagnostics"])
        .collect::<Vec<_>>();
    assert_eq!(updates.len(), 3);
    assert_eq!(updates[0], &json!([]));
    assert_eq!(updates[1][0]["code"], "ME006");
    assert_eq!(updates[2], &json!([]));
}

#[test]
fn a_removed_root_clears_its_manifest_diagnostic() {
    let f = Fixture::new("manifest-removal");
    f.write("project.toml", "[package\n");
    let source = "fn main() -> i32 { 42 }";
    f.write("src/main.mb", source);
    let root = path_to_uri(&f.0).unwrap();
    let manifest = format!("{root}/project.toml");
    let uri = format!("{root}/src/main.mb");
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":source}}}),
            json!({"method":"workspace/didChangeWorkspaceFolders","params":{"event":{"removed":[{"uri":root}],"added":[]}}}),
        ],
    );
    let updates = messages
        .iter()
        .filter(|m| m["params"]["uri"] == manifest)
        .map(|m| &m["params"]["diagnostics"])
        .collect::<Vec<_>>();
    assert_eq!(updates.len(), 2, "{messages:?}");
    assert_eq!(updates[0][0]["code"], "PE002");
    assert_eq!(updates[1], &json!([]));
}

#[test]
fn formatting_burst_observes_ordered_snapshots_and_drains_after_exit() {
    let f = Fixture::new("memobits-lsp-burst");
    f.write(
        "project.toml",
        "[package]\nname='burst'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main()->i32{0}\n");
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let mut requests = vec![
        json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
        json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"text":"fn main()->i32{1}\n","version":1}}}),
    ];
    for id in 2..26 {
        if id == 14 {
            requests.push(json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":"fn main()->i32{2}\n"}]}}));
        }
        if id == 20 {
            requests.push(json!({"method":"textDocument/didSave","params":{"textDocument":{"uri":uri},"text":"fn main()->i32{3}\n"}}));
        }
        requests.push(json!({"id":id,"method":"textDocument/formatting","params":{"textDocument":{"uri":uri}}}));
    }
    requests.push(json!({"method":"textDocument/didClose","params":{"textDocument":{"uri":uri}}}));
    let messages = session(&f, requests);
    for id in 2..26 {
        let mut matching = messages.iter().filter(|m| m["id"] == id);
        let response = matching.next().unwrap();
        let value = match id {
            2..=13 => 1,
            14..=19 => 2,
            _ => 3,
        };
        assert_eq!(
            response["result"][0]["newText"],
            format!("fn main() -> i32 {{ {value} }}\n")
        );
        assert!(matching.next().is_none());
    }
}

#[test]
fn web_project_without_a_manifest_resolves_sdk_and_unsaved_type_errors() {
    let f = Fixture::new("web-lsp");
    let init = f.run(&["init", "--web"]);
    assert!(init.status.success(), "{init:?}");
    let path = f.0.join("src/main.mb");
    let source = std::fs::read_to_string(&path).unwrap();
    let uri = path_to_uri(&path).unwrap();
    let line = source
        .lines()
        .position(|l| l.contains("ui::padding(base, 16)"))
        .unwrap();
    let pos = json!({"line":line, "character":10});
    let typo = source.replacen("padding(base, 16)", "padding(base, false)", 1);
    let root = path_to_uri(&f.0).unwrap();
    let doc = json!({"uri":uri});
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"text":source,"version":1}}}),
            json!({"id":2,"method":"textDocument/definition","params":{"textDocument":doc,"position":pos}}),
            json!({"id":3,"method":"textDocument/rename","params":{"textDocument":doc,"position":pos,"newName":"privatePadding"}}),
            json!({"id":4,"method":"textDocument/prepareRename","params":{"textDocument":doc,"position":pos}}),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":typo}]}}),
            json!({"method":"textDocument/didSave","params":{"textDocument":doc}}),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":3},"contentChanges":[{"text":source}]}}),
        ],
    );
    let result = |id: i32| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    assert!(result(2)["uri"].as_str().unwrap().ends_with("/ui.mb"));
    assert!(result(3).is_null());
    assert!(result(4).is_null());
    let published = |version: i32| {
        &messages
            .iter()
            .find(|m| m["params"]["uri"] == uri && m["params"]["version"] == version)
            .unwrap_or_else(|| panic!("missing version {version}: {messages:?}"))["params"]
            ["diagnostics"]
    };
    assert_eq!(published(1), &json!([]));
    assert_eq!(published(2)[0]["code"], "TE002");
    assert_eq!(published(2)[0]["range"]["start"]["line"], line);
    assert_eq!(published(3), &json!([]));
    assert!(!f.0.join("project.toml").exists());
}

#[test]
fn punctuation_actions_follow_the_versioned_open_buffer() {
    let f = Fixture::new("lsp-quick-fixes");
    let disk = "fn main()->i32 { 42 }";
    f.write("src/main.mb", disk);
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/%6dain.mb");
    let canonical = format!("{root}/src/main.mb");
    let prefix = "/* 🌙 */ const N: i32 = 42";
    let text = format!("{prefix} // note\r\nfn main()->i32 {{ N }}");
    let init = json!({"id":1,"method":"initialize","params":{"rootUri":root,"capabilities":{
        "workspace":{"workspaceEdit":{"documentChanges":true}},
        "textDocument":{"codeAction":{"codeActionLiteralSupport":{"codeActionKind":{"valueSet":["quickfix"]}}}}
    }}});
    let open = json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":7,"text":text}}});
    let request = |id, line, character, only: &str, diagnostics: Value| {
        let at = json!({"line":line,"character":character});
        json!({"id":id,"method":"textDocument/codeAction","params":{
            "textDocument":{"uri":canonical},"range":{"start":at,"end":at},
            "context":{"only":[only],"diagnostics":diagnostics}
        }})
    };
    let change = |version, text: &str| {
        json!({"method":"textDocument/didChange","params":{
            "textDocument":{"uri":canonical,"version":version},"contentChanges":[{"text":text}]
        }})
    };
    let messages = session(
        &f,
        vec![
            init,
            open.clone(),
            request(2, 1, 0, "quickfix", json!([])),
            request(3, 0, 0, "quickfix", json!([])),
            request(4, 1, 0, "refactor", json!([])),
            request(
                5,
                1,
                0,
                "quickfix",
                json!([{"code":"SE002","message":"stale"}]),
            ),
            change(8, "fn main(x i32)->i32 { x }"),
            request(6, 0, 10, "quickfix", json!([])),
            change(9, "fn main(x i32)->i32 { x } fn other(y i32) {}"),
            request(7, 0, 10, "quickfix", json!([])),
            change(10, disk),
            request(8, 0, 10, "quickfix", json!([])),
            change(11, "fn swap_pair(var a:i32, var b:i32) { a, b = b a; }"),
            request(
                9,
                0,
                46,
                "quickfix",
                json!([{
                    "code":"SE002", "source":"memobits", "message":"expected ','",
                    "range":{"start":{"line":0,"character":46},"end":{"line":0,"character":47}}
                }]),
            ),
            change(
                12,
                &format!("fn main(x i32) {{}} //{}", " ".repeat(256 * 1024)),
            ),
            request(10, 0, 10, "quickfix", json!([])),
        ],
    );
    let result = |id: i32| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    assert_eq!(result(1)["capabilities"]["codeActionProvider"], true);
    for (id, version, character, punctuation) in [
        (2, 7, prefix.encode_utf16().count(), ";"),
        (6, 8, 9, ":"),
        (9, 11, 45, ","),
    ] {
        let action = &result(id)[0];
        let pos = json!({"line":0,"character":character});
        assert_eq!(action["kind"], "quickfix", "request {id}: {messages:?}");
        assert_eq!(action["diagnostics"][0]["code"], "SE002");
        assert_eq!(
            action["edit"]["documentChanges"],
            json!([{
                "textDocument":{"uri":uri,"version":version},
                "edits":[{"range":{"start":pos,"end":pos},"newText":punctuation}]
            }])
        );
    }
    for id in [3, 4, 5, 7, 8, 10] {
        assert_eq!(result(id), &json!([]));
    }
    let unsupported = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
            open,
            request(2, 1, 0, "quickfix", json!([])),
        ],
    );
    assert_eq!(
        unsupported.iter().find(|m| m["id"] == 2).unwrap()["result"],
        json!([])
    );
    assert_eq!(
        std::fs::read_to_string(f.0.join("src/main.mb")).unwrap(),
        disk
    );
}

#[test]
fn quick_fixes_wait_for_versioned_resync_after_save_or_invalid_ranges() {
    let f = Fixture::new("lsp-resync");
    let uri = path_to_uri(&f.0.join("main.mb")).unwrap();
    let text = "fn main(x i32) {} // 🌙";
    let request = |id| {
        json!({"id":id,"method":"textDocument/codeAction","params":{
            "textDocument":{"uri":uri},"range":{
                "start":{"line":0,"character":10},"end":{"line":0,"character":10}
            },"context":{"diagnostics":[]}
        }})
    };
    let change = |version, changes: Value| {
        json!({"method":"textDocument/didChange","params":{
            "textDocument":{"uri":uri,"version":version},"contentChanges":changes
        }})
    };
    let insert = |line, character| {
        let at = json!({"line":line,"character":character});
        json!({"range":{"start":at,"end":at},"text":" "})
    };
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"capabilities":{
                "workspace":{"workspaceEdit":{"documentChanges":true}},
                "textDocument":{"codeAction":{"codeActionLiteralSupport":{"codeActionKind":{"valueSet":["quickfix"]}}}}
            }}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":"fn main() {}"}}}),
            json!({"method":"textDocument/didSave","params":{"textDocument":{"uri":uri},"text":text}}),
            request(2),
            change(2, json!([insert(0, 17)])),
            request(3),
            change(3, json!([{"text":text}])),
            request(4),
            change(4, json!([insert(8, 0), insert(0, 17)])),
            request(5),
            change(5, json!([insert(0, 17)])),
            request(6),
            change(6, json!([{"text":text},insert(0,99)])),
            request(7),
            change(
                7,
                json!([{"text":text},insert(0,text.encode_utf16().count()-1)]),
            ),
            request(8),
            change(8, json!([insert(7,0),{"text":text},insert(0,17)])),
            request(9),
        ],
    );
    let result = |id: i32| &messages.iter().find(|m| m["id"] == id).unwrap()["result"];
    for id in [2, 3, 5, 6, 7, 8] {
        assert_eq!(result(id), &json!([]), "request {id}");
    }
    for (id, version) in [(4, 3), (9, 8)] {
        assert_eq!(
            result(id)[0]["edit"]["documentChanges"][0]["textDocument"]["version"],
            version
        );
    }
}

#[test]
fn outline_and_prepare_rename_follow_unsaved_versions_and_utf16() {
    let f = Fixture::new("memobits-lsp-outline");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\n",
    );
    let disk = "fn main() -> i32 { 0 }";
    f.write("src/main.mb", disk);
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let draft = "/* 🌙 */ fn answer() -> i32 { 42 }\r\nfn main() -> i32 { answer() }";
    let start = "/* 🌙 */ fn ".encode_utf16().count();
    let request = |id, method: &str, version, character| {
        json!({
            "id":id, "method":format!("textDocument/{method}"),
            "params":{"textDocument":{"uri":uri,"version":version},
                "position":{"line":0,"character":character},"newName":"updated"}
        })
    };
    let messages = session(
        &f,
        vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root,"capabilities":{"textDocument":{
                "rename":{"prepareSupport":true},"documentSymbol":{"hierarchicalDocumentSymbolSupport":true}
            }}}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":disk}}}),
            request(2, "documentSymbol", 1, 0),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":draft}]}}),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":3},"contentChanges":[{
                "range":{"start":{"line":0,"character":4},"end":{"line":0,"character":4}},"text":""
            }]}}),
            request(9, "prepareRename", 3, start),
            json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":4},"contentChanges":[{"text":draft}]}}),
            request(3, "documentSymbol", 4, 0),
            request(4, "prepareRename", 4, start + 2),
            request(5, "prepareRename", 1, start),
            request(6, "prepareRename", 4, 4),
            request(7, "rename", 1, start),
            request(8, "documentSymbol", 1, 0),
        ],
    );
    let result = |id: i32| {
        let response = messages.iter().find(|m| m["id"] == id).unwrap();
        assert!(response.get("error").is_none(), "{response:?}");
        &response["result"]
    };
    assert_eq!(
        result(1)["capabilities"]["renameProvider"]["prepareProvider"],
        true
    );
    assert_eq!(result(1)["capabilities"]["documentSymbolProvider"], true);
    assert_eq!(result(2).as_array().unwrap().len(), 1);
    assert_eq!(result(3).as_array().unwrap().len(), 2);
    let first = &result(3)[0];
    assert_eq!(first["name"], "answer");
    assert_eq!(first["kind"], 12);
    assert_eq!(
        first["range"]["start"],
        json!({"line":0,"character":start-3})
    );
    assert_eq!(
        first["range"]["end"]["character"],
        draft.lines().next().unwrap().encode_utf16().count()
    );
    assert_eq!(
        first["selectionRange"],
        json!({"start":{"line":0,"character":start},"end":{"line":0,"character":start+6}})
    );
    assert_eq!(
        result(3)[1]["selectionRange"]["start"],
        json!({"line":1,"character":3})
    );
    assert_eq!(
        result(4),
        &json!({"placeholder":"answer","range":first["selectionRange"]})
    );
    for id in 5..=9 {
        assert!(result(id).is_null(), "{id}: {:?}", result(id));
    }
    assert_eq!(
        std::fs::read_to_string(f.0.join("src/main.mb")).unwrap(),
        disk
    );
}

#[test]
fn versioned_rename_uses_each_open_draft_and_null_for_closed_files() {
    let f = Fixture::new("memobits-lsp-versioned-rename");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\n",
    );
    let main_text = "use lib::answer; fn main() -> i32 { answer() }";
    let lib_text = "pub fn answer() -> i32 { 42 }";
    f.write("src/main.mb", main_text);
    f.write("src/lib.mb", lib_text);
    let root = path_to_uri(&f.0).unwrap();
    let main = format!("{root}/src/%6dain.mb");
    let lib = format!("{root}/src/lib.mb");
    for library_open in [false, true] {
        let mut requests = vec![
            json!({"id":1,"method":"initialize","params":{"rootUri":root,"capabilities":{
                "workspace":{"workspaceEdit":{"documentChanges":true}}
            }}}),
            json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":main,"version":7,"text":main_text}}}),
        ];
        if library_open {
            requests.push(
                json!({"method":"textDocument/didOpen","params":{"textDocument":{
                    "uri":lib,"version":16,"text":format!("// unsaved\n{lib_text}")
                }}}),
            );
        }
        requests.push(json!({"id":2,"method":"textDocument/rename","params":{
            "textDocument":{"uri":main,"version":7},
            "position":{"line":0,"character":main_text.rfind("answer").unwrap()},"newName":"compute"
        }}));
        let messages = session(&f, requests);
        let edit = &messages.iter().find(|m| m["id"] == 2).unwrap()["result"];
        assert!(edit.get("changes").is_none());
        let changes = edit["documentChanges"].as_array().expect("versioned edits");
        assert_eq!(changes.len(), 2);
        let file = |uri: &str| {
            changes
                .iter()
                .find(|c| c["textDocument"]["uri"] == uri)
                .unwrap()
        };
        assert_eq!(file(&main)["textDocument"]["version"], 7);
        assert_eq!(file(&main)["edits"].as_array().unwrap().len(), 2);
        assert_eq!(
            file(&lib)["textDocument"],
            json!({"uri":lib,"version":library_open.then_some(16)})
        );
        assert_eq!(
            file(&lib)["edits"][0]["range"]["start"]["line"],
            usize::from(library_open)
        );
        assert_eq!(file(&lib)["edits"][0]["newText"], "compute");
    }
}

#[test]
fn diagnostics_follow_cli_through_incremental_edit_and_undo() {
    let f = Fixture::new("memobits-editor-parity");
    f.write(
        "project.toml",
        "[package]\nname='parity'\n[host.cli]\nentry='main::main'\n",
    );
    let good = "fn main() -> i32 { 42 }\n";
    f.write("src/main.mb", good);
    let root = path_to_uri(&f.0).unwrap();
    let uri = format!("{root}/src/main.mb");
    let cases = [
        ("fn main() -> i32 { true }\n", "TE002"),
        ("fn main() -> i32 { /* 🐸 */ true }\n", "TE002"),
        ("fn main() -> i32 { }\n", "TE002"),
        ("fn main( -> i32 { 42 }\n", "SE002"),
        ("const A: u8 = 255 + 1;\nfn main() -> i32 { 0 }\n", "LE001"),
        ("type A { x: i32 }\nfn own(a: A) {}\nfn main() -> i32 { var p := A { x: 1 }; let b := p.borrow(); own(p); b.x + 0 }\n", "BE005"),
    ];
    for (bad, code) in cases {
        // CLI sees the same source snapshot as the editor overlay.
        f.write("src/main.mb", bad);
        let cli = f.run(&["check"]);
        assert_eq!(cli.status.code(), Some(1), "{cli:?}");
        let stderr = String::from_utf8(cli.stderr).unwrap();
        let mut lines = stderr.lines();
        lines
            .find(|line| line.starts_with(&format!("error[{code}]")))
            .unwrap_or_else(|| panic!("{stderr}"));
        let location = lines.next().unwrap().trim().strip_prefix("--> ").unwrap();
        let mut parts = location.rsplitn(3, ':');
        let cli_column: usize = parts.next().unwrap().parse().unwrap();
        let cli_line: usize = parts.next().unwrap().parse().unwrap();
        assert!(parts.next().unwrap().ends_with("main.mb"), "{location}");
        let last_line = good.trim_end().encode_utf16().count();
        let messages = session(
            &f,
            vec![
                json!({"id":1,"method":"initialize","params":{"rootUri":root}}),
                json!({"method":"textDocument/didOpen","params":{"textDocument":{"uri":uri,"version":1,"text":good}}}),
                json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":2},"contentChanges":[{"text":bad}]}}),
                json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":3},"contentChanges":[{
                    "range":{"start":{"line":0,"character":0},"end":{"line":0,"character":0}},"text":""
                }]}}),
                json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":4},"contentChanges":[{"text":good}]}}),
                json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":5},"contentChanges":[{
                    "range":{"start":{"line":0,"character":0},"end":{"line":0,"character":last_line}},"text":bad.trim_end()
                }]}}),
                json!({"method":"textDocument/didChange","params":{"textDocument":{"uri":uri,"version":6},"contentChanges":[{"text":good}]}}),
            ],
        );
        let reports: Vec<_> = messages
            .iter()
            .filter(|m| {
                m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri
            })
            .map(|m| &m["params"])
            .collect();
        for version in [2, 3, 5] {
            let report = reports.iter().find(|p| p["version"] == version).unwrap();
            let diagnostic = report["diagnostics"]
                .as_array()
                .unwrap()
                .iter()
                .find(|d| d["code"] == code)
                .unwrap_or_else(|| panic!("{bad}: {report:?}"));
            let start = &diagnostic["range"]["start"];
            let line = start["line"].as_u64().unwrap() as usize;
            let character = start["character"].as_u64().unwrap() as usize;
            let source_line = bad.lines().nth(line).unwrap_or("");
            // CLI columns count Unicode scalars. LSP positions use UTF-16 units.
            let prefix: Vec<_> = source_line.encode_utf16().take(character).collect();
            assert_eq!(prefix.len(), character);
            let column = String::from_utf16(&prefix).unwrap().chars().count() + 1;
            assert_eq!(
                (cli_line, cli_column),
                (line + 1, column),
                "{stderr} {diagnostic}"
            );
        }
        for version in [4, 6] {
            assert!(
                reports
                    .iter()
                    .any(|p| p["version"] == version && p["diagnostics"] == json!([])),
                "{reports:?}"
            );
        }
    }
}
