use super::{err, Fixture};
use std::fs;

#[test]
fn nested_borrowed_string_option_results_keep_the_source_alive() {
    let f = Fixture::new("memobits-cli-nested-borrowed-result");
    f.write(
        "project.toml",
        "[package]\nname='nested-borrowed-result'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
        fn nested(text: borrow string) -> ((borrow string)?)? from text {
            Some(text.view(0, text.len()))
        }
        fn main() -> i32 {
            var text := "name";
            let nested_view := nested(text.borrow());
            let matches := match nested_view {
                Some(inner) => match inner {
                    Some(part) => if part.starts_with("name") { 42 } else { 3 },
                    None => 2,
                },
                None => 1,
            };
            text.push_str("!");
            matches
        }
        "#,
    );

    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "nested.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "nested.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn borrowed_string_option_results_inside_records_keep_the_source_alive() {
    let f = Fixture::new("memobits-cli-borrowed-result-record");
    f.write(
        "project.toml",
        "[package]\nname='borrowed-result-record'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
        type ViewResult { view: (borrow string)? }
        fn make(text: borrow string) -> ViewResult from text {
            ViewResult { view: text.view(0, 2) }
        }
        fn main() -> i32 {
            var text := "hello";
            let result := make(text.borrow());
            let answer := match result.view {
                Some(view) => if view.starts_with("he") { 42 } else { 1 },
                None => 0,
            };
            text.push_str("!");
            answer
        }
        "#,
    );

    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "record.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "record.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    f.write(
        "src/main.mb",
        r#"
        type ViewResult { view: (borrow string)? }
        fn make(text: borrow string) -> ViewResult from text {
            ViewResult { view: text.view(0, 2) }
        }
        fn main() -> i32 {
            var text := "hello";
            let result := make(text.borrow());
            text.push_str("!");
            match result.view {
                Some(view) => view.len() as i32,
                None => 0,
            }
        }
        "#,
    );
    let rejected = f.run(&["check"]);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(
        String::from_utf8_lossy(&rejected.stderr).contains("while it is borrowed"),
        "{rejected:?}"
    );

    f.write(
        "src/main.mb",
        r#"
        type ViewResult { view: (borrow string)? }
        fn make(text: borrow string) -> ViewResult {
            ViewResult { view: text.view(0, 2) }
        }
        fn main() -> i32 { 0 }
        "#,
    );
    let missing_source = f.run(&["check"]);
    assert!(!missing_source.status.success(), "{missing_source:?}");
    assert!(
        String::from_utf8_lossy(&missing_source.stderr).contains(
            "borrowed String aggregate results require an explicit `from parameter` source"
        ),
        "{missing_source:?}"
    );
}

#[test]
fn borrowed_string_options_in_custom_enum_branches_keep_the_source_alive() {
    let f = Fixture::new("memobits-cli-borrowed-result-enum");
    f.write(
        "project.toml",
        "[package]\nname='borrowed-result-enum'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"
        type ViewResult [ Snippet((borrow string)?), Missing ]
        fn make(text: borrow string, mode: u32) -> ViewResult from text {
            if mode == 0 {
                ViewResult::Snippet(text.view(0, 2))
            } else if mode == 1 {
                ViewResult::Snippet(None)
            } else {
                ViewResult::Missing
            }
        }
        fn main() -> i32 {
            var text := "hello";
            let result := make(text.borrow(), 0);
            let answer := match result {
                ViewResult::Snippet(Some(view)) => if view.starts_with("he") { 42 } else { 1 },
                ViewResult::Snippet(None) => 2,
                ViewResult::Missing => 3,
            };
            let none_result := make(text.borrow(), 1);
            let none_answer := match none_result {
                ViewResult::Snippet(Some(_)) => 4,
                ViewResult::Snippet(None) => 10,
                ViewResult::Missing => 5,
            };
            let other_result := make(text.borrow(), 2);
            let other_answer := match other_result {
                ViewResult::Snippet(Some(_)) => 6,
                ViewResult::Snippet(None) => 7,
                ViewResult::Missing => 20,
            };
            text.push_str("!");
            answer + none_answer + other_answer - 30
        }
        "#,
    );

    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "enum.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "enum.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn concat_accepts_aliased_inputs_and_keeps_outer_owners_across_nested_calls() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-aliases'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/concat_aliases.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "concat.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "concat.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn heap_strings_reject_unbound_results_and_conflicting_loans() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat'\n[host.cli]\nentry='main::main'\n",
    );
    for (body, message) in [
        (
            r#""a".concat("b").borrow();"#,
            "explicit borrow String argument to a direct internal call",
        ),
        (
            r#"var joined := "a".concat("b"); let view := joined.borrow(); joined = "c"; view.len();"#,
            "while it is borrowed",
        ),
        (
            r#"var joined := "a"; let view := joined.share(); joined = "b".concat("c"); view.len();"#,
            "while it is shared",
        ),
        (
            r#"let joined := "a".concat("b"); returns(joined).borrow();"#,
            "borrow/share conversion requires a named local",
        ),
        (
            r#"let joined := "a".concat("b"); earlier(joined, joined.len());"#,
            "BE001",
        ),
        (
            r#"let joined := "a".concat("b"); alias(joined.borrow(), joined);"#,
            "while it is borrowed",
        ),
        (
            r#"let joined := "a".concat("b"); alias(joined.borrow(), returns(joined));"#,
            "while it is borrowed",
        ),
        (
            r#"let joined := "a".concat("b"); let view := joined.borrow(); let moved := joined; view.len();"#,
            "while it is borrowed",
        ),
        (
            r#"var left := "a"; let joined := left.concat({ left = "x"; "b" });"#,
            "while it is borrowed",
        ),
    ] {
        f.write(
            "src/main.mb",
            format!(
                "fn returns(s: string) -> string {{ s }}
                 fn earlier(s: string, size: u32) {{}}
                 fn alias(view: borrow string, s: string) {{ view.len(); }}
                 fn main() {{ {body} }}"
            ),
        );
        let result = f.run(&["run"]);
        assert!(!result.status.success(), "{body}");
        let stderr = String::from_utf8(result.stderr).unwrap();
        assert!(stderr.contains(message), "{body}: {stderr}");
    }
}

#[test]
fn string_push_str_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='push-str'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/push_str.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "append.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "append.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn string_push_str_rejects_aliases_and_read_only_receivers() {
    let f = Fixture::new("memobits-cli");
    for (body, code, message) in [
        (
            r#"let text := "a"; text.push_str("b");"#,
            "TE017",
            "requires a mutable whole String",
        ),
        (
            r#"var text := "a"; let view := text.borrow(); view.push_str("b");"#,
            "TE017",
            "requires a mutable whole String",
        ),
        (
            r#"var text := "a"; text.push_str(text.borrow());"#,
            "BE005",
            "shared",
        ),
        (
            r#"var text := "a"; let view := text.borrow(); text.push_str("b"); view.len();"#,
            "BE005",
            "borrowed",
        ),
        (
            r#"var text := "a"; let view := text.share(); view.push_str("b");"#,
            "TE017",
            "direct share String parameter",
        ),
    ] {
        for method in ["push_str", "try_push_str"] {
            let body = body.replace("push_str", method);
            f.write("text.mb", format!("fn main() {{ {body} }}"));
            let diagnostic = err(f.run(&["ownership", "text.mb"]), code);
            assert!(diagnostic.contains(message), "{body}: {diagnostic}");
        }
    }
}

#[test]
fn share_string_replacement_preserves_caller_owned_storage() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='share-text'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/share_replacement.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "share.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "share.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn share_string_replacement_rejects_aliases_and_conflicting_loans() {
    let f = Fixture::new("memobits-cli");
    for (body, message) in [
        (
            "let view := text.borrow(); replace(text.share()); view.len();",
            "while it is borrowed",
        ),
        ("two(text.share(), text.share());", "already shares it"),
        (
            "let view := text.share(); replace(view);",
            "cannot reborrow Share access through an immutable reference handle local",
        ),
    ] {
        f.write(
            "text.mb",
            format!(
                r#"
            fn replace(text: share string) {{ text = text.concat("!"); }}
            fn two(left: share string, right: share string) {{ left.len(); right.len(); }}
            fn main() {{ var text := "a"; {body} }}
        "#
            ),
        );
        let result = f.run(&["ownership", "text.mb"]);
        assert!(!result.status.success(), "{body}");
        let diagnostic = String::from_utf8(result.stderr).unwrap();
        assert!(diagnostic.contains(message), "{body}: {diagnostic}");
    }
}

#[test]
fn heap_string_replacement_preserves_rhs_reads_and_handles_mixed_moves() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-replacement'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/rhs_replacement.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "replacement.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "replacement.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn multiple_heap_arguments_keep_order_and_can_return_an_owner() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-args'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/argument_order.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(5))\n");
    let build = f.run(&["build", "--core", "--output", "arguments.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "arguments.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn heap_returns_chain_through_immutable_locals_and_preserve_static_paths() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-returns'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/text.mb",
        include_str!("../fixtures/cli/strings/return_helpers.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/return_chain.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "returns.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "returns.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn discarded_heap_results_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-discard'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/discarded_results.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "discard.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "discard.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn discarded_heap_call_preserves_trap_diagnostics() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-discard-trap'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/discarded_trap.mb"),
    );
    let source = err(f.run(&["run"]), "RE007");
    assert!(source.contains("division by zero"), "{source}");
    let build = f.run(&["build", "--core", "--output", "discard-trap.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert_eq!(err(f.run(&["run", "discard-trap.wasm"]), "RE007"), source);
}

#[test]
fn immediate_heap_string_reads_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-read'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/immediate_reads.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "read.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "read.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn temporary_string_borrows_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-borrow'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/temporary_borrows.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "borrow.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "borrow.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn temporary_string_borrows_require_an_explicit_direct_argument() {
    let f = Fixture::new("memobits-cli");
    for (body, message) in [
        (
            "let view := make().borrow(); view.len();",
            "requires a named local",
        ),
        ("inspect(make());", "explicit .borrow()"),
        ("inspect({ make().borrow() });", "requires a named local"),
        (
            "let indirect := inspect; indirect(make().borrow());",
            "requires a named local",
        ),
    ] {
        f.write(
            "text.mb",
            format!(
                r#"fn make() -> string {{ let result := "é".concat("!"); result }}
                   fn inspect(value: borrow string) {{ value.len(); }}
                   fn mutate(value: share string) {{ value.len(); }}
                   fn main() {{ {body} }}"#,
            ),
        );
        let diagnostic = err(f.run(&["ownership", "text.mb"]), "TE017");
        assert!(diagnostic.contains(message), "{body}: {diagnostic}");
    }
}

#[test]
fn temporary_owned_string_arguments_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-owned-argument'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/temporary_owned_arguments.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "owned-argument.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "owned-argument.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn block_tail_calls_transfer_owned_strings_before_local_cleanup() {
    let f = Fixture::new("memobits-block-string");
    f.write("project.toml", "[package]\nname='block-string'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nfixed_heap_pages=1\n");
    f.write(
        "src/main.mb",
        r#"fn make() -> string { let result := "é".concat("!"); result }
        fn take(value: string) -> u32 { value.len() }
        fn main() -> i32 {
            loop i in 0..4096 {
                assert(take({ let previous := make(); assert(previous.len() == 3); make() }) == 3);
            }
            42
        }"#,
    );
    let result = f.run(&["run"]);
    assert_eq!(result.stdout, b"Result: i32(42)\n", "{result:?}");
}

#[test]
fn owned_heap_arguments_forward_and_leave_literal_only_calls_available() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-calls'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/text.mb",
        include_str!("../fixtures/cli/strings/argument_helpers.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/forward_arguments.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(10))\n");
    let build = f.run(&["build", "--core", "--output", "calls.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "calls.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn concat_moves_across_nested_scopes_release_once_on_either_branch() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='concat-moves'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/nested_scope_moves.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "moves.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "moves.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn concat_move_on_one_branch_invalidates_the_original_at_the_join() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "text.mb",
        include_str!("../fixtures/cli/strings/branch_join_move.mb"),
    );
    let diagnostic = err(f.run(&["ownership", "text.mb"]), "BE001");
    assert!(diagnostic.contains("on some paths"), "{diagnostic}");
}

#[test]
fn string_scope_exits_preserve_values_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='text'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/strings/scope_exits.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(7))\n");
    let build = f.run(&["build", "--core", "--output", "scope.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "scope.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn strings_execute_from_source_and_artifact_with_private_utf8_data() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='strings'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/text.mb",
        include_str!("../fixtures/cli/string_results/private_utf8_helpers.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/string_results/private_utf8_main.mb"),
    );
    let expected = b"Result: Ok(i32(42))\n";
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected);
    let build = f.run(&["build", "--core", "--output", "strings.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("strings.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let sections = wasmparser::Parser::new(0)
        .parse_all(&bytes)
        .map(Result::unwrap)
        .find_map(|payload| match payload {
            wasmparser::Payload::DataSection(data) => Some(data),
            _ => None,
        })
        .expect("literal data section");
    assert_eq!(sections.count(), 1);
    let segment = sections.into_iter().next().unwrap().unwrap();
    let wasmparser::DataKind::Active {
        memory_index: 0,
        offset_expr,
    } = segment.kind
    else {
        panic!("expected literal data in memory zero");
    };
    let wasmparser::Operator::I32Const { value: start } =
        offset_expr.get_operators_reader().read().unwrap()
    else {
        panic!("expected a static literal data address");
    };
    let mut data = segment.data;
    let mut address = start as u32;
    // The main function's empty literal precedes the reachable make function.
    for expected in ["", "é😀"] {
        let pointer = u32::from_le_bytes(data[..4].try_into().unwrap());
        let length = u32::from_le_bytes(data[4..8].try_into().unwrap());
        assert_eq!(pointer, address + 12);
        assert_eq!(length as usize, expected.len());
        assert_eq!(&data[8..12], &0u32.to_le_bytes());
        assert_eq!(&data[12..12 + expected.len()], expected.as_bytes());
        data = &data[12 + expected.len()..];
        address = pointer + length;
    }
    assert!(data.is_empty(), "unused literals should stay out of Wasm");

    let standalone = Fixture::new("memobits-cli");
    fs::write(standalone.0.join("strings.wasm"), bytes).unwrap();
    let artifact = standalone.run(&["run", "strings.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, expected);
}

#[test]
fn internal_static_string_results_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='string-result'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/string_results/static_results.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "result.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "result.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn immediately_matched_heap_string_results_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='heap-string-result'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/string_results/immediate_match.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "owned-result.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "owned-result.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn returned_heap_string_results_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='heap-string-return'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/string_results/returned_results.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "returned-result.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "returned-result.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn returned_heap_results_are_ordinary_owners() {
    // F2: a heap `string ! E` call result needs no immediate consuming match;
    // every use below passes the ownership check (binding, ignoring the
    // success owner, an in-place match, passing, forwarding, discarding).
    let f = Fixture::new("memobits-cli");
    for body in [
        "make();",
        "let result := make();",
        "let result := make(); match result { Ok(_) => {}, Err(_) => {} };",
        "let result := make(); match result { Err(_) => {}, _ => {} };",
        "let result := make(); match result.borrow() { Ok(_) => {}, Err(_) => {} };",
        "let result := make(); 1 + 1; match result { Ok(value) => { value.len(); }, Err(_) => {} };",
        "take(make());",
        "forward();",
    ] {
        let forward = if body == "forward();" {
            "fn forward() -> string ! Error { make() }"
        } else {
            ""
        };
        f.write(
            "text.mb",
            format!(
                r#"
            fn make() -> string ! Error {{
                let text := "é".concat("!");
                return Ok(text);
            }}
            fn take(result: string ! Error) {{}}
            {forward}
            fn main() {{ {body} }}
        "#
            ),
        );
        let output = f.run(&["ownership", "text.mb"]);
        assert!(
            output.status.success(),
            "{body}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn heap_string_results_are_released_on_every_path() {
    let f = Fixture::new("memobits-cli");
    for body in [
        r#"let text := "é".concat("!"); let result: string ! Error = Ok(text); match result { Ok(_) => {}, Err(_) => {} };"#,
        r#"let text := "é".concat("!"); let result: string ! Error = Ok(text); match result { Err(_) => {}, _ => {} };"#,
        r#"let text := "é".concat("!"); let result: string ! Error = Ok(text); 1 + 1; match result { Ok(text) => { text.len(); }, Err(_) => {} };"#,
        r#"let text := "é".concat("!"); let result: string ! Error = Ok(text);"#,
        r#"let result := wrap("é".concat("!"));"#,
        r#"let result: string ! Error = Ok(heap());"#,
        r#"var text := "é"; append(text.share()); let result: string ! Error = Ok(text);"#,
    ] {
        f.write(
            "text.mb",
            format!(
                r#"
            fn wrap(text: string) -> string ! Error {{ Ok(text) }}
            fn heap() -> string {{ let text := "é".concat("!"); text }}
            fn append(text: share string) {{ text.push_str("!"); }}
            fn main() {{ {body} }}
        "#
            ),
        );
        let output = f.run(&["ownership", "text.mb"]);
        assert!(
            output.status.success(),
            "{body}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn internal_string_results_match_in_place_through_a_borrow() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "text.mb",
        include_str!("../fixtures/cli/string_results/borrowed_match.mb"),
    );
    let output = f.run(&["ownership", "text.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn core_string_entry_copies_owned_utf8_on_both_engines() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='text'\n[host.cli]\nentry='main::main'\n",
    );
    for (expression, expected) in [
        (r#""""#, ""),
        (r#""é""#, "é"),
        (r#""世界".concat("!")"#, "世界!"),
    ] {
        f.write(
            "src/main.mb",
            format!("pub fn main() -> string {{ let result := {expression}; result }}"),
        );
        let build = f.run(&["build", "--core", "--output", "text.wasm"]);
        assert!(build.status.success(), "{build:?}");
        for command in [
            "wasmi",
            #[cfg(feature = "wasmtime")]
            "wasmtime",
        ] {
            let run = f.run(&["run", "--engine", command, "text.wasm"]);
            assert!(run.status.success(), "{run:?}");
            assert_eq!(
                String::from_utf8(run.stdout).unwrap(),
                format!("Result: String({expected:?})\n")
            );
        }
    }
}

#[test]
fn wasm_gates_string_exports_and_nested_storage() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='strings'\n[host.cli]\nentry='main::main'\n[exports]\ncheck='main::main'\n",
    );
    for (source, args, message) in [
        (
            r#"pub fn main() -> string ! Error { Ok("é") }"#,
            &["build", "--core"][..],
            "primitive success payload",
        ),
        (
            r#"pub fn main() -> string ! Error { Ok("é") }"#,
            &["build", "--core", "--lib"][..],
            "primitive success payload",
        ),
        (
            r#"pub fn main() -> string ! Error { let text := "é".concat("!"); Ok(text) }"#,
            &["build", "--core"][..],
            "primitive success payload",
        ),
        (
            r#"pub fn main() -> string ! Error { let text := "é".concat("!"); Ok(text) }"#,
            &["build", "--core", "--lib"][..],
            "primitive success payload",
        ),
        (
            r#"pub fn main() -> string ! Utf8Error { let input: array<u8, 1> = [65]; input.to_utf8_string(1) }"#,
            &["build", "--core"][..],
            "primitive success payload",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(args), "LE900");
        assert!(diagnostic.contains(message), "{diagnostic}");
        assert!(!f.0.join(f.app_path()).exists());
    }
    f.write("src/main.mb", "pub fn main(s: borrow string) {}\n");
    let build = f.run(&["build", "--core", "--lib", "--output", "borrowed.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("borrowed.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes).unwrap();
    assert_eq!(
        interface.exports[0].signature.parameters[0].access,
        memobits_package_abi::ParameterAccess::Borrow
    );
}

#[test]
fn string_fields_accept_owned_block_results_but_preserve_mutability() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='labels'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"type Label { text: string }
        fn main() -> i32 {
            let c := true;
            let label := Label { text: if c { "a" } else { "bb" } };
            label.text.len() as i32
        }"#,
    );
    let result = f.run(&["run"]);
    assert_eq!(result.stdout, b"Result: i32(1)\n", "{result:?}");
    let block = include_str!(
        "../fixtures/cli/remaining/wasm_gates_unsupported_string_struct_uses/case_01.mb"
    );
    f.write(
        "src/main.mb",
        format!("type Label {{ text: string }} {block}"),
    );
    let result = f.run(&["run"]);
    assert!(result.status.success(), "{result:?}");
    f.write(
        "src/main.mb",
        r#"type Label { text: string }
        fn edit(label: Label) { label.text = "changed"; } fn main() {}"#,
    );
    err(f.run(&["build", "--core"]), "TE004");
}

#[test]
fn named_heap_record_loans_preserve_access_and_lifetime() {
    let f = Fixture::new("memobits-loan-conflicts");
    f.write(
        "project.toml",
        "[package]\nname='loans'\n[host.cli]\nentry='main::main'\n",
    );
    for (body, code) in [
        (r#"let y := x.borrow(); x.text = "change"; see(y)"#, "BE005"),
        (
            "let y := x.borrow(); let z := y.borrow(); let moved := x; see(z)",
            "BE005",
        ),
        ("var y := x.share(); x.count += 1; see(y.borrow())", "BE005"),
        (
            r#"var y := x.share(); var z := y.share(); y.text = "bad"; see(z.borrow())"#,
            "BE005",
        ),
        (
            "var rows: List<Label> = [x]; var y := rows[0].share(); rows.push(make()); see(y.borrow())",
            "BE005",
        ),
        (
            "var boxed := Box(x); var y := boxed.share(); let moved := unbox(boxed); see(y.borrow())",
            "BE005",
        ),
        (
            r#"let y := x.borrow(); let f := fn() -> u32 { see(y) }; x.text = "bad"; f()"#,
            "BE005",
        ),
        (
            "let y := x.borrow(); let f: fn() -> u32 = fn() -> u32 { see(y) }; f()",
            "TE017",
        ),
        ("let y := x.share(); edit(y); x.count", "BE004"),
        ("let y := make().borrow(); see(y)", "TE017"),
    ] {
        f.write(
            "src/main.mb",
            format!(
                r#"type Label {{ text: string, count: u32 }}
                fn make() -> Label {{ Label {{ text: "hello".concat("!"), count: 36 }} }}
                fn see(label: borrow Label) -> u32 {{ label.text.len() + label.count }}
                fn edit(label: share Label) {{ label.text = "xx".concat("!"); }}
                fn main() -> u32 {{ var x := make(); {body} }}"#
            ),
        );
        let result = f.run(&["check"]);
        assert!(!result.status.success(), "{body}: {result:?}");
        assert!(
            String::from_utf8_lossy(&result.stderr).contains(code),
            "{body}: {result:?}"
        );
    }
}

/// An owned `string` local moves into a struct field whether it holds static
/// literal text or heap text: an owned parameter, a literal binding, and a call
/// result all build on source and standalone Wasm, and a mixed loop releases
/// each heap name exactly once.
#[test]
fn owned_string_locals_move_into_struct_fields() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='labels'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"type Label { text: string, size: u32 }
fn make(text: string) -> Label { Label { text: text, size: 1 } }
fn bind(text: string) -> Label { let label := Label { text: text, size: 2 }; label }
fn literal() -> string { "abc" }
fn width(label: borrow Label) -> u32 { label.text.len() + label.size }
fn main() -> i32 ! Error {
    var total: u32 = 0;
    var round: u32 = 0;
    loop if round < 200 {
        let from_literal := make("ab");
        let heap := "n{round}";
        let from_heap := bind(heap);
        let text := "xyz";
        let from_local := Label { text: text, size: 3 };
        let named := literal();
        let from_call := Label { text: named, size: 4 };
        total = total + width(from_literal.borrow()) + width(from_local.borrow())
            + width(from_call.borrow());
        if width(from_heap.borrow()) < 4 { return Err(Error { code: 1 }); }
        round = round + 1;
    }
    Ok((total / round) as i32)
}
"#,
    );
    // 3 (\"ab\" + 1) + 6 (\"xyz\" + 3) + 7 (\"abc\" + 4) per round.
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
    assert!(
        String::from_utf8_lossy(&run.stdout).contains("Result: Ok(i32(16))"),
        "{run:?}"
    );
    let build = f.run(&["build", "--core", "--output", "labels.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "labels.wasm"]);
    assert!(
        String::from_utf8_lossy(&wasm.stdout).contains("Result: Ok(i32(16))"),
        "{wasm:?}"
    );
}

#[test]
fn string_struct_call_borrow_blocks_moves_and_field_replacement() {
    let f = Fixture::new("memobits-cli");
    for later_argument in [r#"label.text = "changed"; 0"#, "let moved := label; 0"] {
        f.write(
            "text.mb",
            format!(
                r#"type Label {{ text: string }}
                fn inspect(label: borrow Label, extra: u32) -> u32 {{ label.text.len() + extra }}
                fn main() {{
                    var label := Label {{ text: "old".concat("!") }};
                    inspect(label.borrow(), {{ {later_argument} }});
                }}"#
            ),
        );
        err(f.run(&["ownership", "text.mb"]), "BE005");
    }
}

#[test]
fn string_struct_share_reads_keep_caller_ownership_and_artifact_parity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='string-struct-share'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/string_structs/shared_reads.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "share.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "share.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn string_struct_share_replaces_fields_with_caller_cleanup_and_parity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='string-struct-share-write'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/string_structs/shared_replacement.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "share-write.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "share-write.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn string_struct_share_keeps_storage_alias_and_mutation_gates() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='string-struct-share-gates'\n[host.cli]\nentry='main::main'\n",
    );
    // An immutable handle may hold an exclusive loan. Forwarding it for
    // mutation still requires a mutable handle.
    let alias = include_str!(
        "../fixtures/cli/remaining/string_struct_share_keeps_storage_alias_and_mutation_gates/case_02.mb"
    );
    f.write("src/main.mb", alias);
    let result = f.run(&["check"]);
    assert!(result.status.success(), "{result:?}");
    let forwarded = alias.replace("label.share();", "label.share(); inspect(view);");
    for (source, code, message) in [
        (
            include_str!(
                "../fixtures/cli/remaining/string_struct_share_keeps_storage_alias_and_mutation_gates/case_01.mb"
            ),
            "TE017",
            "share conversion requires a mutable local owner",
        ),
        (
            forwarded.as_str(),
            "BE004",
            "cannot reborrow Share access through an immutable reference handle local",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/string_struct_share_keeps_storage_alias_and_mutation_gates/case_03.mb"
            ),
            "BE005",
            "already shares it",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/string_struct_share_keeps_storage_alias_and_mutation_gates/case_04.mb"
            ),
            "BE005",
            "while it is shared",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/string_struct_share_keeps_storage_alias_and_mutation_gates/case_05.mb"
            ),
            "BE005",
            "while it is shared",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/string_struct_share_keeps_storage_alias_and_mutation_gates/case_06.mb"
            ),
            "BE005",
            "while it is borrowed",
        ),
    ] {
        f.write("src/main.mb", source);
        let output = f.run(&["build", "--core"]);
        assert_eq!(output.status.code(), Some(1), "{source}: {output:?}");
        let diagnostic = String::from_utf8(output.stderr).unwrap();
        assert!(diagnostic.contains(code), "{source}: {diagnostic}");
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

/// A `borrow` or `share` parameter of a heap-owning struct, or a `List` of
/// them, forwards to an internal helper whole (`inspect(label)`) or through an
/// element (`items[i].borrow()`). A share `List` parameter's `clear` releases
/// its heap elements. Source and standalone Wasm agree.
#[test]
fn heap_owning_struct_parameters_forward_to_helpers() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='labels'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"use alloc::List;
type Label { text: string, size: u32 }
type Tree { keys: List<u64>, size: u32 }
fn width(label: borrow Label) -> u32 { label.text.len() + label.size }
fn forward(label: borrow Label) -> u32 { width(label) + width(label.borrow()) }
fn touch(tree: share Tree) { tree.keys.push(1); tree.size += 1; }
fn grow(tree: share Tree) { touch(tree); touch(tree.share()); }
fn relabel(label: share Label) { label.text = "lit"; }
fn drain(items: share List<Label>) -> u32 {
    relabel(items[0].share());
    let total := width(items[0].borrow()) + width(items[1].borrow());
    items.clear();
    total
}
fn main() -> u32 {
    var total: u32 = 0;
    var round: u32 = 0;
    loop if round < 50 {
        let first := "a{round}";
        let second := "bcd".concat("!");
        var items: List<Label> = [Label { text: first, size: 1 }, Label { text: second, size: 2 }];
        total = total + forward(items[1].borrow()) + drain(items.share()) + items.len();
        var tree := Tree { keys: [], size: 0 };
        grow(tree.share());
        total = total + tree.keys.len() as u32 + tree.size;
        round = round + 1;
    }
    total / round
}
"#,
    );
    // forward: 2 * (4 + 2); drain: (3 + 1) + (4 + 2); cleared length 0; tree 2 + 2.
    let run = f.run(&["run"]);
    assert!(
        String::from_utf8_lossy(&run.stdout).contains("Result: u32(26)"),
        "{run:?}"
    );
    let build = f.run(&["build", "--core", "--output", "labels.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "labels.wasm"]);
    assert!(
        String::from_utf8_lossy(&wasm.stdout).contains("(26)"),
        "{wasm:?}"
    );
}

#[test]
fn string_struct_reference_is_exported_with_canonical_record_layout() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='labels'\n[host.cli]\nentry='main::main'\n[exports]\ninspect='main::inspect'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Label { text: string } pub fn inspect(label: share Label) -> u32 { label.text.len() }",
    );
    let build = f.run(&["build", "--core", "--lib", "--output", "labels.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("labels.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes).unwrap();
    let inspect = interface
        .exports
        .iter()
        .find(|export| export.alias == "inspect")
        .unwrap();
    assert_eq!(
        inspect.signature.parameters[0].access,
        memobits_package_abi::ParameterAccess::Share
    );
    assert!(matches!(
        inspect.signature.parameters[0].ty,
        memobits_package_abi::ValueType::Record { .. }
    ));
    assert_eq!(interface.types.len(), 1);
}

#[test]
fn string_field_replacement_rejects_conflicting_loans_and_unavailable_owners() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        (
            "let view := label.text.borrow(); label.text = replacement; inspect(view);",
            "BE005",
        ),
        (
            "let view := replacement.borrow(); label.text = replacement; inspect(view);",
            "BE005",
        ),
        (
            "label.text = replacement; inspect(replacement.borrow());",
            "BE001",
        ),
        ("let moved := label; label.text = replacement;", "BE001"),
    ] {
        f.write(
            "text.mb",
            format!(
                r#"type Label {{ text: string }}
                fn inspect(value: borrow string) {{}}
                fn main() {{
                    var label := Label {{ text: "old" }};
                    let replacement := "new".concat("!");
                    {body}
                }}"#
            ),
        );
        err(f.run(&["ownership", "text.mb"]), code);
    }
}

#[test]
fn temporary_string_field_replacement_checks_loans_during_rhs_and_write() {
    let f = Fixture::new("memobits-cli");
    for body in [
        r#"let view := label.text.borrow(); label.text = label.text.concat("!"); inspect(view);"#,
        r#"label.text = label.text.concat({ label.text = "other"; "!" });"#,
        r#"let view := label.text.borrow(); label.text = append(view); inspect(view);"#,
    ] {
        f.write(
            "text.mb",
            format!(
                r#"type Label {{ text: string }}
                fn inspect(value: borrow string) {{}}
                fn append(value: borrow string) -> string {{
                    let text := value.concat("!");
                    text
                }}
                fn main() {{
                    var label := Label {{ text: "old" }};
                    {body}
                }}"#
            ),
        );
        err(f.run(&["ownership", "text.mb"]), "BE005");
    }
}

#[test]
fn temporary_string_field_initializer_keeps_operand_loan_live() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "text.mb",
        include_str!("../fixtures/cli/string_structs/initializer_loan.mb"),
    );
    err(f.run(&["ownership", "text.mb"]), "BE005");
}

#[test]
fn string_struct_moves_invalidate_the_source_and_respect_field_loans() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        (r#"let moved := label; label.text.len();"#, "BE001"),
        (
            r#"let view := label.text.borrow(); let moved := label; inspect(view);"#,
            "BE005",
        ),
        (
            r#"label.text.byte_at({ label = Label { text: "x" }; let offset: u32 = 0; offset });"#,
            "BE005",
        ),
    ] {
        f.write(
            "text.mb",
            format!(
                r#"type Label {{ text: string }}
                fn inspect(text: borrow string) {{}}
                fn main() {{ var label := Label {{ text: "é" }}; {body} }}"#
            ),
        );
        err(f.run(&["ownership", "text.mb"]), code);
    }
}

#[test]
fn heap_string_struct_moves_respect_loans_and_invalidate_the_source() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        ("inspect(text.borrow());", "BE001"),
        (
            "let view := label.text.borrow(); let moved := label; inspect(view);",
            "BE005",
        ),
    ] {
        f.write(
            "text.mb",
            format!(
                r#"type Label {{ text: string }}
                fn inspect(text: borrow string) {{}}
                fn main() {{
                    let text := "é".concat("!");
                    let label := Label {{ text: text }};
                    {body}
                }}"#
            ),
        );
        err(f.run(&["ownership", "text.mb"]), code);
    }
}

#[test]
fn string_ownership_uses_last_borrow_use_and_rejects_moves_and_reads() {
    let f = Fixture::new("memobits-cli");
    let helpers = "fn inspect(s: borrow string) {} fn consume(s: string) {}";
    for (body, expected) in [
        (
            r#"let s := "é"; consume(s); inspect(s.borrow());"#,
            Some("BE001"),
        ),
        (
            r#"let s := "é"; let view := s.borrow(); consume(s); inspect(view);"#,
            Some("BE005"),
        ),
        (
            r#"let s := "é"; let view := s.borrow(); inspect(view); consume(s);"#,
            None,
        ),
    ] {
        f.write("text.mb", format!("{helpers} fn main() {{ {body} }}"));
        let output = f.run(&["ownership", "text.mb"]);
        if let Some(code) = expected {
            err(output, code);
        } else {
            assert!(output.status.success(), "{output:?}");
        }
    }
}

#[test]
fn string_byte_and_scalar_reads_respect_receiver_loans() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        (r#"let s := "é"; let moved := s; s.byte_at(0);"#, "BE001"),
        (
            r#"let s := "é"; let view := s.borrow(); let moved := s; view.byte_at(0);"#,
            "BE005",
        ),
        (
            r#"var s := "é"; s.byte_at({ s = "x"; let index: u32 = 0; index });"#,
            "BE005",
        ),
    ] {
        for method in ["byte_at", "scalar_at"] {
            let body = body.replace("byte_at", method);
            f.write("text.mb", format!("fn main() {{ {body} }}"));
            err(f.run(&["ownership", "text.mb"]), code);
        }
    }
}

#[test]
fn string_boundary_keeps_receiver_loans_live_until_the_read() {
    let f = Fixture::new("memobits-cli");
    for (body, expected) in [
        (
            r#"let s := "é"; let moved := s; s.is_char_boundary(0);"#,
            Some("BE001"),
        ),
        (
            r#"let s := "é"; let view := s.borrow(); let moved := s; view.is_char_boundary(0);"#,
            Some("BE005"),
        ),
        (
            r#"var s := "é"; let editor := s.share(); s.is_char_boundary(0); editor.len();"#,
            Some("BE005"),
        ),
        (
            r#"var s := "é"; s.is_char_boundary({ s = "x"; let offset: u32 = 0; offset });"#,
            Some("BE005"),
        ),
        (
            r#"let s := "é"; let view := s.borrow(); s.is_char_boundary(0); view.is_char_boundary(2); let moved := s; moved.is_char_boundary(2);"#,
            None,
        ),
    ] {
        f.write("text.mb", format!("fn main() {{ {body} }}"));
        let output = f.run(&["ownership", "text.mb"]);
        if let Some(code) = expected {
            err(output, code);
        } else {
            assert!(output.status.success(), "{output:?}");
        }
    }
}

#[test]
fn string_length_observes_move_and_loan_rules() {
    let f = Fixture::new("memobits-cli");
    for (body, expected) in [
        (r#"let s := "é"; let moved := s; s.len();"#, Some("BE001")),
        (
            r#"let s := "é"; let view := s.borrow(); let moved := s; view.len();"#,
            Some("BE005"),
        ),
        (
            r#"var s := "é"; let editor := s.share(); s.len(); editor.len();"#,
            Some("BE005"),
        ),
        (
            r#"let s := "é"; let view := s.borrow(); let n := s.len(); view.len(); let moved := s; moved.len();"#,
            None,
        ),
    ] {
        f.write("text.mb", format!("fn main() {{ {body} }}"));
        let output = f.run(&["ownership", "text.mb"]);
        if let Some(code) = expected {
            err(output, code);
        } else {
            assert!(output.status.success(), "{output:?}");
        }
    }
}

#[test]
fn strict_utf8_construction_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='utf8-construction'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/utf8/strict_construction.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "utf8.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "utf8.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn utf8_constructor_rejects_unclaimed_results() {
    let f = Fixture::new("memobits-cli");
    for body in [
        "input.to_utf8_string(1);",
        "match input.to_utf8_string(1) { Ok(_) => {}, Err(_) => {} };",
    ] {
        f.write(
            "utf8.mb",
            format!("fn main() {{ let input: array<u8, 1> = [65]; {body} }}"),
        );
        let diagnostic = err(f.run(&["ownership", "utf8.mb"]), "TE018");
        assert!(
            diagnostic.contains("must be returned directly or immediately matched"),
            "{diagnostic}"
        );
    }
}

#[test]
fn utf8_validation_checks_receiver_type_and_borrows_through_length_evaluation() {
    let f = Fixture::new("memobits-cli");
    for (source, code, message) in [
        (
            "fn main() { let values := [1, 2]; values.validate_utf8(1); }",
            "TE017",
            "requires a fixed byte array",
        ),
        (
            "fn main() { var bytes: array<u8, 2> = [1, 2]; bytes.validate_utf8({ bytes[0] = 0; 1 }); }",
            "BE005",
            "borrowed",
        ),
        (
            "type Buf { bytes: array<u8,2> } fn main() { var b := Buf { bytes: [65,66] }; b.bytes.validate_utf8({ b.bytes[0] = 0; 1 }); }",
            "BE005", "borrowed",
        ),
        (
            "type Buf { bytes: array<u8,2> } fn main() { var b := Buf { bytes: [65,66] }; let text := try b.bytes.to_utf8_string({ b.bytes[0] = 0; 1 }) else { return; }; }",
            "BE005", "borrowed",
        ),
        (
            "type Buf { bytes: array<u8,2> } fn main() { var b := Buf { bytes: [65,66] }; let v := b.bytes.view_str(0,2); b.bytes[0] = 0; assert(v.is_some()); }",
            "BE005", "borrowed",
        ),
    ] {
        f.write("utf8.mb", source);
        let diagnostic = err(f.run(&["ownership", "utf8.mb"]), code);
        assert!(diagnostic.contains(message), "{diagnostic}");
    }
}

#[test]
fn scalar_traversal_counts_scalars_separately_from_utf8_bytes_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='scalar-traversal'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/utf8/scalar_traversal.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "scalar-traversal.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "scalar-traversal.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}
