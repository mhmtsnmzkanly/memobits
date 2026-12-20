use super::{err, Fixture};

#[test]
fn explicit_drop_releases_owners_and_allows_reinitialization() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='explicit-drop'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/ownership/explicit_drop_and_reinitialization.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(bool(true))\n");
    let build = f.run(&["build", "--core", "--output", "drop.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "drop.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn explicit_drop_checks_availability_loans_and_operand_shape() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='explicit-drop'\n[host.cli]\nentry='main::main'\n",
    );
    for (body, code, message) in [
        (
            "drop(text); text.len();",
            "BE001",
            "unavailable after a move",
        ),
        (
            "drop(words); drop(words);",
            "BE001",
            "unavailable after a move",
        ),
        (
            "if flag { drop(text); } text.len();",
            "BE001",
            "on some paths",
        ),
        (
            "let r := text.borrow(); drop(text); r.len();",
            "BE005",
            "cannot drop",
        ),
        (
            "let r := words.share(); drop(words); r.len();",
            "BE005",
            "cannot drop",
        ),
        (
            "loop word in words { drop(words); }",
            "BE005",
            "cannot drop",
        ),
        ("drop(text.borrow());", "TE017", "whole named owned"),
        ("drop(\"literal\");", "TE017", "whole named owned"),
        ("drop(flag);", "TE017", "whole named owned"),
        ("drop();", "TE010", "expects one argument"),
    ] {
        f.write(
            "src/main.mb",
            format!(
                "use alloc::List; fn check(flag: bool) {{ let text := \"hi\".concat(\"!\"); var words: List<u32> = []; {body} }} fn main() {{ check(true); }}"
            ),
        );
        let diagnostic = err(f.run(&["build", "--core"]), code);
        assert!(diagnostic.contains(message), "{body}: {diagnostic}");
    }
}

#[test]
fn user_drop_function_takes_precedence() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='user-drop'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/ownership/user_drop_function_precedence.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: Ok(u32(42))\n");
}
