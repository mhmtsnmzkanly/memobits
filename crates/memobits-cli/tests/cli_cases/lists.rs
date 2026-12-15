use super::{err, Fixture};
use std::fs;

#[test]
fn list_replacement_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='replace-list'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/replacement.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "replace.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "replace.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn list_replacement_rejects_live_loans_and_unavailable_sources() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        (
            "let held := items.borrow(); items = []; held.len();",
            "BE005",
        ),
        (
            "let held := items.share(); items = []; held.len();",
            "BE005",
        ),
        (
            "let held := items.borrow(); items = items; held.len();",
            "BE005",
        ),
        ("let moved := items; items = items;", "BE001"),
        ("let fixed: List<u8> = []; fixed = [];", "TE004"),
    ] {
        f.write(
            "list.mb",
            format!("use alloc::List; fn main() {{ var items: List<u8> = []; {body} }}"),
        );
        err(f.run(&["ownership", "list.mb"]), code);
    }
}

#[test]
fn owned_list_returns_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-return'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/owned_returns.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "return-list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "return-list.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn discarded_list_returns_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-discard'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/discarded_returns.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "discard-list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "discard-list.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn collection_contains_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='contains'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/contains.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "contains.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "contains.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn collection_index_of_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='index-of'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/index_of.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "index-of.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "index-of.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn collection_search_checks_types_and_preserves_the_receiver_loan() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        ("let a: array<u8, 1> = [1]; a.contains(true);", "TE002"),
        ("let a: array<u8, 1> = [1]; a.contains();", "TE010"),
        ("let a: array<u8, 1> = [1]; a.contains(1, 2);", "TE010"),
        ("let a := [[1]]; a.contains([1]);", "TE017"),
        ("let a := \"text\"; a.contains(1);", "TE017"),
        ("let a: List<u32> = []; a.contains(true);", "TE002"),
        (
            "var a: List<u8> = []; a.contains({ a.push(1); 1 });",
            "BE005",
        ),
        (
            "let a: List<u8> = []; a.contains({ let moved := a; 1 });",
            "BE005",
        ),
        ("var a := [1]; a.contains({ a[0] = 2; 1 });", "BE005"),
        ("let a := [1]; a.contains({ let moved := a; 1 });", "BE005"),
    ] {
        for method in ["contains", "index_of"] {
            let body = body.replace(".contains(", &format!(".{method}("));
            f.write("search.mb", format!("fn main() {{ {body} }}"));
            err(f.run(&["ownership", "search.mb"]), code);
        }
    }
}

#[test]
fn temporary_list_reads_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-temporary-read'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/temporary_reads.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "list-read.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "list-read.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn temporary_list_borrows_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-temporary-borrow'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/temporary_borrows.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "list-borrow.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "list-borrow.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn temporary_list_borrows_require_an_explicit_direct_argument() {
    let f = Fixture::new("memobits-cli");
    for (body, code, message) in [
        (
            "let view := make().borrow(); view.len();",
            "TE017",
            "named local owner",
        ),
        ("inspect(make());", "TE017", "explicit .borrow()"),
        (
            "inspect({ make().borrow() });",
            "TE017",
            "named local owner",
        ),
        (
            "let indirect := inspect; indirect(make().borrow());",
            "TE017",
            "named local owner",
        ),
        (
            "let indirect := make; inspect(indirect().borrow());",
            "TE017",
            "named local owner",
        ),
        (
            "inspect_words(make().borrow());",
            "TE002",
            "expected borrow List<u32>",
        ),
    ] {
        f.write(
            "list.mb",
            format!(
                r#"use alloc::List; fn make() -> List<u8> {{ let items: List<u8> = []; items }}
                   fn inspect(items: borrow List<u8>) {{ items.len(); }}
                   fn inspect_words(items: borrow List<u32>) {{ items.len(); }}
                   fn mutate(items: share List<u8>) {{ items.clear(); }}
                   fn main() {{ {body} }}"#,
            ),
        );
        let diagnostic = err(f.run(&["ownership", "list.mb"]), code);
        assert!(diagnostic.contains(message), "{body}: {diagnostic}");
    }
}

#[test]
fn list_returns_keep_temporary_gates_and_export_owned_list_results() {
    let f = Fixture::new("memobits-cli");
    for (body, code, message) in [
        (
            "{ make() };",
            "TE018",
            "assigned directly to a whole List local",
        ),
        ("({ make() }).len();", "TE017", "direct internal List call"),
        ("({ make() }).get(0);", "TE017", "direct internal List call"),
        (
            "let indirect := make; indirect().get(0);",
            "TE017",
            "direct internal List call",
        ),
        ("make().borrow();", "TE017", "named local owner"),
    ] {
        f.write(
            "list.mb",
            format!(
                "use alloc::List; fn make() -> List<u8> {{ let items: List<u8> = []; items }} fn main() {{ {body} }}"
            ),
        );
        let diagnostic = err(f.run(&["ownership", "list.mb"]), code);
        assert!(diagnostic.contains(message), "{body}: {diagnostic}");
    }
    // A List call result is an ordinary owner since F2: a tail call forwards it.
    f.write(
        "list.mb",
        include_str!(
            "../fixtures/cli/remaining/list_returns_keep_temporary_and_abi_gates/case_01.mb"
        ),
    );
    assert!(f.run(&["ownership", "list.mb"]).status.success());

    f.write(
        "project.toml",
        "[package]\nname='list-return-abi'\n[host.cli]\nentry='main::main'\n[exports]\nmake='main::make'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn make() -> List<u8> { let items: List<u8> = []; items } fn main() {}",
    );
    let built = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(built.status.success(), "{built:?}");
    let wasm = std::fs::read(f.0.join("list.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&wasm).unwrap();
    assert_eq!(
        interface.exports[0].signature.result,
        Some(memobits_package_abi::ValueType::List(Box::new(
            memobits_package_abi::ValueType::U8
        )))
    );
}

#[test]
fn owned_list_arguments_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='owned-list'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/owned_arguments.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "owned.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "owned.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn owned_list_arguments_keep_move_loan_rules_and_export_metadata() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        (
            "let view := items.borrow(); take(items, 0); view.len();",
            "BE005",
        ),
        ("take(items, items.len());", "BE001"),
        ("take([], 0);", "TE017"),
        ("take({ items }, 0);", "TE017"),
        ("take({ make() }, 0);", "TE017"),
        ("let indirect := make; take(indirect(), 0);", "TE017"),
        ("take(make_words(), 0);", "TE002"),
    ] {
        f.write(
            "list.mb",
            format!("use alloc::List; fn make() -> List<u8> {{ let items: List<u8> = []; items }} fn make_words() -> List<u32> {{ let items: List<u32> = []; items }} fn take(items: List<u8>, later: u32) {{}} fn main() {{ let items: List<u8> = []; {body} }}"),
        );
        err(f.run(&["ownership", "list.mb"]), code);
    }
    f.write(
        "project.toml",
        "[package]\nname='owned-list-abi'\n[host.cli]\nentry='main::main'\n[exports]\ntake='main::take'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn take(items: List<u8>) { items.len(); } fn main() {}",
    );
    let built = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(built.status.success(), "{built:?}");
    let wasm = std::fs::read(f.0.join("list.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&wasm).unwrap();
    assert_eq!(
        interface.exports[0].signature.parameters[0].ty,
        memobits_package_abi::ValueType::List(Box::new(memobits_package_abi::ValueType::U8))
    );
}

#[test]
fn shared_list_push_updates_caller_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-share'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/shared_push.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "shared.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "shared.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn shared_list_replacement_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='share-list-replacement'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/shared_replacement.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "replace-share.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "replace-share.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn list_clear_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-clear'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/clear.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "clear.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "clear.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn list_clear_rejects_read_only_and_conflicting_receivers() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        ("let frozen: List<u8> = []; frozen.clear();", "TE017"),
        ("let handle := items.share(); handle.clear();", "TE017"),
        ("var handle := items.borrow(); handle.clear();", "TE017"),
        ("items.clear(1);", "TE010"),
        ("let moved := items; items.clear();", "BE001"),
        (
            "let held := items.borrow(); items.clear(); held.len();",
            "BE005",
        ),
        (
            "var handle := items.share(); let held := handle.borrow(); handle.clear(); held.len();",
            "BE005",
        ),
        (
            "var handle := items.share(); let moved := items; handle.clear();",
            "BE005",
        ),
    ] {
        f.write(
            "list.mb",
            format!("use alloc::List; fn main() {{ var items: List<u8> = []; {body} }}"),
        );
        err(f.run(&["ownership", "list.mb"]), code);
    }
}

#[test]
fn list_pop_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-pop'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/pop.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "pop.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "pop.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn list_pop_rejects_read_only_and_borrowed_receivers() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        ("let frozen: List<u8> = []; frozen.pop();", "TE017"),
        ("let handle := items.share(); handle.pop();", "TE017"),
        ("var handle := items.borrow(); handle.pop();", "TE017"),
        (
            "let held := items.borrow(); items.pop(); held.len();",
            "BE005",
        ),
        (
            "var handle := items.share(); let held := handle.borrow(); handle.pop(); held.len();",
            "BE005",
        ),
        ("let moved := items; items.pop();", "BE001"),
        (
            "var handle := items.share(); let moved := items; handle.pop();",
            "BE005",
        ),
        (
            "var handle := items.share(); let moved := items; handle.push(1);",
            "BE005",
        ),
    ] {
        f.write(
            "list.mb",
            format!("use alloc::List; fn main() {{ var items: List<u8> = []; {body} }}"),
        );
        err(f.run(&["ownership", "list.mb"]), code);
    }
}

#[test]
fn stored_list_share_updates_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-share-local'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/stored_share.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "stored-share.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "stored-share.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn list_shares_reject_conflicts_and_immutable_handle_replacement() {
    let f = Fixture::new("memobits-cli");
    for (source, code) in [
        (
            include_str!(
                "../fixtures/cli/remaining/list_shares_reject_conflicts_and_immutable_handle_replacement/case_01.mb"
            ),
            "BE005",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/list_shares_reject_conflicts_and_immutable_handle_replacement/case_02.mb"
            ),
            "BE005",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/list_shares_reject_conflicts_and_immutable_handle_replacement/case_03.mb"
            ),
            "BE005",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/list_shares_reject_conflicts_and_immutable_handle_replacement/case_04.mb"
            ),
            "BE005",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/list_shares_reject_conflicts_and_immutable_handle_replacement/case_05.mb"
            ),
            "BE005",
        ),
        (
            r#"use alloc::List; fn reset(view: share List<u8>) { let alias := view; alias = []; } fn main() {}"#,
            "TE004",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/list_shares_reject_conflicts_and_immutable_handle_replacement/case_06.mb"
            ),
            "BE005",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/list_shares_reject_conflicts_and_immutable_handle_replacement/case_07.mb"
            ),
            "TE017",
        ),
        (
            r#"use alloc::List; fn main() { var items: List<u8> = []; let alias := items.share(); alias.push(1); }"#,
            "TE017",
        ),
    ] {
        f.write("list.mb", source);
        err(f.run(&["ownership", "list.mb"]), code);
    }

    f.write(
        "project.toml",
        "[package]\nname='list-share-abi'\n[host.cli]\nentry='main::main'\n[exports]\nadd='main::add'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn add(items: share List<u8>) { items.push(1); } fn main() {}",
    );
    let build = f.run(&["build", "--lib", "--output", "shared-list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("shared-list.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes).unwrap();
    assert_eq!(
        interface.exports[0].signature.parameters[0].access,
        memobits_package_abi::ParameterAccess::Share
    );
}

#[test]
fn borrowed_list_reads_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-borrows'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/borrowed_reads.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "borrow.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "borrow.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn list_borrow_conflicts_and_call_boundaries_are_checked() {
    let f = Fixture::new("memobits-cli");
    for (body, code, message) in [
        (
            "let held := items.borrow(); items.push(1); held.len();",
            "BE005",
            "while it is borrowed",
        ),
        (
            "let held := items.borrow(); held.get({ items.push(1); 0 });",
            "BE005",
            "while it is borrowed",
        ),
        (
            "let held := items.borrow(); let moved := items; held.get(0);",
            "BE005",
            "while it is borrowed",
        ),
        ("inspect(items);", "TE017", "explicit .borrow()"),
        (
            "let fixed: List<u8> = []; fixed.share();",
            "TE017",
            "requires a mutable local owner",
        ),
        (
            "let view: (borrow List<u8>)? = Some(items.borrow());",
            "TE017",
            "cannot be stored in Option",
        ),
        (
            "let dangling := { var inner: List<u8> = []; inner.push(5); inner.borrow() }; dangling.len();",
            "TE017",
            "reference-valued block results",
        ),
    ] {
        f.write("list.mb", format!(
            "use alloc::List; fn inspect(view: borrow List<u8>) {{ view.len(); }} fn main() {{ var items: List<u8> = []; {body} }}"
        ));
        let diagnostic = err(f.run(&["ownership", "list.mb"]), code);
        assert!(diagnostic.contains(message), "{body}: {diagnostic}");
    }

    f.write(
        "project.toml",
        "[package]\nname='list-borrow-abi'\n[host.cli]\nentry='main::main'\n[exports]\ninspect='main::inspect'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn inspect(view: borrow List<u8>) -> u32 { view.len() } fn main() {}",
    );
    let build = f.run(&["build", "--lib", "--output", "borrowed-list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("borrowed-list.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&bytes).unwrap();
    assert_eq!(
        interface.exports[0].signature.parameters[0].access,
        memobits_package_abi::ParameterAccess::Borrow
    );
}

#[test]
fn list_get_reads_copied_values_after_growth_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-get'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/get_after_growth.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "get.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "get.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn list_get_rejects_invalid_indices_and_moves_during_evaluation() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        ("let index: i32 = 0; items.get(index);", "TE002"),
        ("items.get({ let moved := items; 0 });", "BE001"),
    ] {
        f.write(
            "list.mb",
            format!("use alloc::List; fn main() {{ let items: List<u32> = []; {body} }}"),
        );
        err(f.run(&["ownership", "list.mb"]), code);
    }
}

#[test]
fn list_push_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-push'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/push.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "lists.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "lists.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn list_push_rejects_invalid_destinations_and_elements() {
    let f = Fixture::new("memobits-cli");
    for (body, code) in [
        ("let items: List<u8> = []; items.push(1);", "TE017"),
        ("var items: List<u8> = []; items.push(true);", "TE002"),
        (
            "var items: List<u32> = []; items.push({ let moved := items; 1 });",
            "BE001",
        ),
    ] {
        f.write("list.mb", format!("fn main() {{ {body} }}"));
        err(f.run(&["ownership", "list.mb"]), code);
    }
}

#[test]
fn empty_lists_and_local_moves_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='empty-lists'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/collections/empty_and_moves.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "lists.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "lists.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);

    let bytes = fs::read(f.0.join("lists.wasm")).unwrap();
    let memory = wasmparser::Parser::new(0)
        .parse_all(&bytes)
        .find_map(|item| match item.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .unwrap()
        .unwrap();
    assert_eq!(memory.maximum, Some(memory.initial));
}

#[test]
fn empty_list_diagnostics_keep_moves_and_boundaries_checked() {
    let f = Fixture::new("memobits-cli");
    for body in ["[]", "return [];"] {
        f.write(
            "lists.mb",
            format!("use alloc::List; fn main() -> List<u32> {{ {body} }}"),
        );
        let output = f.run(&["ownership", "lists.mb"]);
        assert!(output.status.success(), "{output:?}");
    }
    for (source, code) in [
        (
            "use alloc::List; fn main() { let items: List<u8> = []; let moved := items; items.len(); }",
            "BE001",
        ),
        (
            "use alloc::List; fn main() { let items: List<borrow string> = []; }",
            "TE017",
        ),
        (
            "use alloc::List; fn main() { let items: List<u8> = [true]; }",
            "TE002",
        ),
        (
            "use alloc::List; fn main() { let items: List<u8> = []; items.share(); }",
            "TE017",
        ),
    ] {
        f.write("lists.mb", source);
        err(f.run(&["ownership", "lists.mb"]), code);
    }
}

#[test]
fn list_iteration_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-iteration'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/ownership/list_iteration_and_temporary_owners.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--output", "list-iteration.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = f.run(&["run", "list-iteration.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn list_insert_and_remove_work_for_scalars_and_owners_on_both_engines() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-insert-remove'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"use alloc::Box;
use alloc::List;

type Item {
    id: u32,
    label: string,
}

fn prepend_word(items: share List<u32>, value: u32) {
    items.insert(0, value);
}

fn take_first_text(items: share List<string>) -> string {
    items.remove(0)
}

fn main() -> i32 {
    // Empty list insert without any push() in the program pulls in the allocator.
    var nums: List<u32> = [];
    nums.insert(0, 20);
    nums.insert(0, 10);
    nums.insert(2, 40);
    nums.insert(2, 30);
    prepend_word(nums.share(), 5);
    // [5, 10, 20, 30, 40]
    let mid := nums.remove(2);
    let first := nums.remove(0);
    let last := nums.remove(2);
    // Remaining: [10, 30]
    let scalars_ok := mid == 20
        && first == 5
        && last == 40
        && nums.len() == 2
        && nums[0] == 10
        && nums[1] == 30;

    // Non-copyable heap strings: insert, remove (bound, returned, ignored).
    var words: List<string> = [];
    let s_mid := "mid".concat("!");
    let s_head := "head".concat("!");
    let s_tail := "tail".concat("!");
    words.insert(0, s_mid);
    words.insert(0, s_head);
    words.insert(2, s_tail);
    let head := take_first_text(words.share());
    // Ignored removed string must be released cleanly at scope exit.
    words.remove(0);
    let tail := words.remove(0);
    let strings_ok := head.len() == 5
        && head.starts_with("head!")
        && tail.len() == 5
        && tail.starts_with("tail!")
        && words.len() == 0;

    // Nested List<List<u8>>.
    var nested: List<List<u8>> = [];
    nested.insert(0, [3, 4]);
    nested.insert(0, [1, 2]);
    let removed_inner := nested.remove(0);
    let nested_ok := removed_inner.len() == 2
        && removed_inner[0] == 1
        && removed_inner[1] == 2
        && nested.len() == 1
        && nested[0][0] == 3;

    // List<Box<i32>>.
    var boxed_items: List<Box<i32>> = [];
    boxed_items.insert(0, Box(99));
    boxed_items.insert(0, Box(42));
    let removed_box := boxed_items.remove(0);
    let boxes_ok := unbox(removed_box) == 42
        && boxed_items.len() == 1
        && unbox(boxed_items.remove(0)) == 99
        && boxed_items.len() == 0;

    // Struct with heap-owning string field.
    var records: List<Item> = [];
    let label_two := "two".concat("!");
    let label_one := "one".concat("!");
    records.insert(0, Item { id: 2, label: label_two });
    records.insert(0, Item { id: 1, label: label_one });
    let first_rec := records.remove(0);
    let structs_ok := first_rec.id == 1
        && first_rec.label.len() == 4
        && first_rec.label.starts_with("one!")
        && records.len() == 1
        && records[0].id == 2;

    // Box<List<i32>> receiver forwarding.
    var boxed_list: Box<List<i32>> = Box([2, 3]);
    boxed_list.insert(0, 1);
    let popped_first := boxed_list.remove(1);
    let box_receiver_ok := popped_first == 2
        && boxed_list.len() == 2
        && boxed_list[0] == 1
        && boxed_list[1] == 3;

    if scalars_ok && strings_ok && nested_ok && boxes_ok && structs_ok && box_receiver_ok {
        42
    } else {
        0
    }
}
"#,
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--output", "insert-remove.wasm"]);
    assert!(build.status.success(), "{build:?}");

    let bytes = fs::read(f.0.join("insert-remove.wasm")).unwrap();
    wasmparser::Validator::new()
        .validate_all(&bytes)
        .expect("valid Wasm module");

    let wasm = f.run(&["run", "insert-remove.wasm"]);
    assert!(wasm.status.success(), "{wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);

    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["exec", "insert-remove.wasm"]);
        assert!(exec.status.success(), "{exec:?}");
        assert_eq!(exec.stdout, source.stdout);
    }
}

#[test]
fn list_insert_and_remove_bounds_traps_on_both_engines() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='list-bounds'\n[host.cli]\nentry='main::main'\n",
    );
    for (name, body) in [
        ("remove-empty", "var items: List<u32> = []; items.remove(0)"),
        (
            "remove-at-len",
            "var items: List<u32> = [1, 2]; items.remove(2)",
        ),
        (
            "insert-empty-oob",
            "var items: List<u32> = []; items.insert(1, 9); 0",
        ),
        (
            "insert-past-len",
            "var items: List<u32> = [1, 2]; items.insert(3, 9); 0",
        ),
    ] {
        f.write(
            "src/main.mb",
            format!("use alloc::List;\nfn main() -> u32 {{ {body} }}\n"),
        );
        let source = f.run(&["run"]);
        assert!(!source.status.success(), "{name}: expected trap");
        let stderr = String::from_utf8_lossy(&source.stderr);
        assert!(stderr.contains("RE007"), "{name}: {stderr}");

        let wasm_name = format!("{name}.wasm");
        let build = f.run(&["build", "--output", &wasm_name]);
        assert!(build.status.success(), "{name}: {build:?}");
        let wasm = f.run(&["run", &wasm_name]);
        assert!(!wasm.status.success(), "{name}: expected Wasmi trap");
        assert!(
            String::from_utf8_lossy(&wasm.stderr).contains("array index out of bounds"),
            "{name}: {wasm:?}"
        );

        #[cfg(feature = "wasmtime")]
        {
            let exec = f.run(&["exec", &wasm_name]);
            assert!(!exec.status.success(), "{name}: expected Wasmtime trap");
            assert!(
                String::from_utf8_lossy(&exec.stderr).contains("array index out of bounds"),
                "{name}: {exec:?}"
            );
        }
    }
}

#[test]
fn list_insert_and_remove_reject_invalid_receivers_arguments_and_loans() {
    let f = Fixture::new("memobits-cli");
    for (source, code) in [
        (
            "use alloc::List; fn main() { let items: List<u8> = [1]; items.remove(0); }",
            "TE017",
        ),
        (
            "use alloc::List; fn main() { let items: List<u8> = [1]; items.insert(0, 2); }",
            "TE017",
        ),
        (
            "use alloc::List; fn f(items: borrow List<u8>) { items.remove(0); } fn main() {}",
            "TE017",
        ),
        (
            "use alloc::List; fn f(items: borrow List<u8>) { items.insert(0, 1); } fn main() {}",
            "TE017",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; items.remove(); }",
            "TE010",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; items.remove(0, 1); }",
            "TE010",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; items.insert(0); }",
            "TE010",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; items.insert(0, 1, 2); }",
            "TE010",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; items.remove(true); }",
            "TE002",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; items.insert(true, 1); }",
            "TE002",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; items.insert(0, true); }",
            "TE002",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; let r := items.borrow(); items.remove(0); r.len(); }",
            "BE005",
        ),
        (
            "use alloc::List; fn main() { var items: List<string> = [\"a\"]; let r := items[0].borrow(); items.insert(0, \"b\"); r.len(); }",
            "BE005",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; let m := items; items.remove(0); }",
            "BE001",
        ),
        (
            "use alloc::List; fn main() { var items: List<u8> = [1]; let m := items; items.insert(0, 2); }",
            "BE001",
        ),
        (
            "use alloc::List; fn main() { var items: List<u32> = []; items.insert(0, { let m := items; 1 }); }",
            "BE001",
        ),
    ] {
        f.write("list.mb", source);
        err(f.run(&["ownership", "list.mb"]), code);
    }
}
