use super::{err, Fixture};

#[test]
fn inherent_extension_methods_run_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='inherent-extension'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/inherent/methods.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "inherent-extension.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "inherent-extension.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn directly_imported_public_inherent_extension_runs_from_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='inherent-module'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/geometry.mb",
        include_str!("../fixtures/cli/inherent/imported/geometry.mb"),
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/inherent/imported/main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "inherent-module.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "inherent-module.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn source_package_extension_requires_a_direct_package_module_import() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.alternate]\ntype='source'\npath='geometry'\nimport=['api::Point']\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\nimport=['api::Point']\n",
    );
    f.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\n[host.cli]\nentry='api::marker'\n\
         [exports]\nPoint='api::Point'\n",
    );
    f.write(
        "geometry/src/api.mb",
        "pub type Point { pub x: i32 }\n\
         pub extend Point { pub fn doubled(borrow self) -> i32 { self.x * 2 } }\n\
         pub fn marker() {}\n",
    );
    f.write(
        "src/main.mb",
        "use geometry;\nuse geometry::Point;\n\
         fn run() -> i32 { let point := Point { x: 21 }; point.doubled() }\n",
    );
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");

    f.write(
        "src/main.mb",
        "use geometry::Point;\n\
         fn run() -> i32 { let point := Point { x: 21 }; point.doubled() }\n",
    );
    let output = f.run(&["run"]);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("struct 'Point' has no field 'doubled'"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn inherent_extension_selection_rejects_wrong_receivers_and_ambiguity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='inherent-errors'\n[host.cli]\nentry='main::main'\n",
    );
    for (source, message) in [
        (
            include_str!(
                "../fixtures/cli/remaining/inherent_extension_selection_rejects_wrong_receivers_and_ambiguity/case_01.mb"
            ),
            "no visible inherent method 'value' for Other",
        ),
        (
            include_str!(
                "../fixtures/cli/remaining/inherent_extension_selection_rejects_wrong_receivers_and_ambiguity/case_02.mb"
            ),
            "ambiguous inherent method 'value'",
        ),
    ] {
        f.write("src/main.mb", source);
        let diagnostic = err(f.run(&["run"]), "TE007");
        assert!(diagnostic.contains(message), "{source}: {diagnostic}");
    }
}

#[test]
fn inherent_extension_visibility_uses_direct_module_edges_and_public_declarations() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='inherent-visibility'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/geometry.mb",
        "pub type Point { pub x: i32 } extend Point { pub fn doubled(borrow self) -> i32 { self.x * 2 } }",
    );
    f.write(
        "src/main.mb",
        "use geometry::Point; fn main() -> i32 { let point := Point { x: 21 }; point.doubled() }",
    );
    let diagnostic = err(f.run(&["run"]), "TE024");
    assert!(
        diagnostic.contains("struct 'Point' has no field 'doubled'"),
        "{diagnostic}"
    );

    f.write(
        "src/geometry.mb",
        "pub type Point { pub x: i32 } extend Point { fn doubled(borrow self) -> i32 { self.x * 2 } }",
    );
    f.write(
        "src/main.mb",
        "use geometry; fn main() -> i32 { let point := geometry::Point { x: 21 }; point.doubled() }",
    );
    let diagnostic = err(f.run(&["run"]), "TE007");
    assert!(
        diagnostic.contains("matching inherent extension is private or inactive"),
        "{diagnostic}"
    );

    for geometry in [
        "pub type Point { pub x: i32 } pub extend Point { fn hidden(borrow self) -> i32 { self.x } }",
        "pub type Point { pub x: i32 } extend { fn hidden(borrow self) -> i32 { self.x } }",
    ] {
        f.write("src/geometry.mb", geometry);
        f.write(
            "src/main.mb",
            "use geometry; fn main() -> i32 { let point := geometry::Point { x: 21 }; point.hidden() }",
        );
        let diagnostic = err(f.run(&["run"]), "TE007");
        assert!(
            diagnostic.contains("matching inherent extension is private or inactive"),
            "{geometry}: {diagnostic}"
        );
    }
}

#[test]
fn explicit_interface_selector_resolves_a_unique_candidate() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-selector-gate'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/unique.mb"),
    );
    let analysis = f.run(&["analyze-project"]);
    assert!(analysis.status.success(), "{analysis:?}");
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "interface.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "interface.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn explicit_interface_selection_reports_all_ambiguous_candidates() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-ambiguity'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/ambiguous.mb"),
    );
    let diagnostic = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        diagnostic.contains("ambiguous extension selection"),
        "{diagnostic}"
    );
    assert!(diagnostic.contains("main:70..128"), "{diagnostic}");
    assert!(diagnostic.contains("main:129..187"), "{diagnostic}");
    assert!(diagnostic.matches("main:").count() >= 2, "{diagnostic}");
}

#[test]
fn imported_extensions_from_two_modules_are_ambiguous() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-two-imports'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/two_imports/main.mb"),
    );
    f.write(
        "src/left.mb",
        include_str!("../fixtures/cli/interfaces/two_imports/left.mb"),
    );
    f.write(
        "src/right.mb",
        include_str!("../fixtures/cli/interfaces/two_imports/right.mb"),
    );
    let diagnostic = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        diagnostic.contains("ambiguous extension selection"),
        "{diagnostic}"
    );
    assert!(diagnostic.contains("left:"), "{diagnostic}");
    assert!(diagnostic.contains("right:"), "{diagnostic}");
}

#[test]
fn explicit_interface_selection_reports_private_imported_extension() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-private'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/private/main.mb"),
    );
    f.write(
        "src/graphics.mb",
        include_str!("../fixtures/cli/interfaces/private/graphics.mb"),
    );
    let diagnostic = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        diagnostic.contains("matching extension is private or inactive: graphics:"),
        "{diagnostic}"
    );
}

#[test]
fn explicit_interface_selection_reports_missing_implementation() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-missing'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/missing.mb"),
    );
    let diagnostic = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        diagnostic.contains("no visible extension implements 'main::Draw::draw' for Point"),
        "{diagnostic}"
    );
}

#[test]
fn symbol_import_loads_but_does_not_activate_an_extension() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-symbol-import'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/symbol_import/main.mb"),
    );
    f.write(
        "src/graphics.mb",
        include_str!("../fixtures/cli/interfaces/symbol_import/graphics.mb"),
    );
    let diagnostic = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        diagnostic.contains("no visible extension implements 'main::Draw::draw' for Point"),
        "{diagnostic}"
    );
}

#[test]
fn interface_selection_requires_a_receiver_method_call() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-receiver-required'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/interface_selection_requires_a_receiver_method_call/case_01.mb"
        ),
    );
    let diagnostic = err(f.run(&["analyze-project"]), "TE007");
    assert!(
        diagnostic.contains("interface selection requires a receiver method call"),
        "{diagnostic}"
    );
}

#[test]
fn extension_method_bodies_are_typechecked() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-body-check'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/body_typecheck.mb"),
    );
    let diagnostic = err(f.run(&["analyze-project"]), "TE");
    assert!(diagnostic.contains("expected i32"), "{diagnostic}");
}

#[test]
fn selected_extension_calls_preserve_receiver_access_modes() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-receivers'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/receiver_modes.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(126)\n");
    let build = f.run(&["build", "--core", "--output", "receivers.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "receivers.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn borrowed_extension_receiver_remains_live_through_later_arguments() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-receiver-loan'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/receiver_loan.mb"),
    );
    let diagnostic = err(f.run(&["ownership-project"]), "BE");
    assert!(
        diagnostic.contains("borrow") || diagnostic.contains("loan"),
        "{diagnostic}"
    );
}

#[test]
fn extension_receiver_loans_reject_conflicting_later_argument_access() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-later-argument-loans'\n[host.cli]\nentry='main::main'\n",
    );

    for (interface, receiver, later_access) in [
        ("BorrowCheck", "borrow", "point.x = 7; 1"),
        ("ShareCheck", "share", "point.x = 7; 1"),
    ] {
        let source = format!(
            "type Point {{ x: i32 }} interface {interface} {{ fn check({receiver} self, value: i32) -> i32; }} extend Point of {interface} {{ fn check({receiver} self, value: i32) -> i32 {{ self.x + value }} }} fn main() -> i32 {{ var point := Point {{ x: 42 }}; point.check({{ {later_access} }}) of {interface} }}"
        );
        f.write("src/main.mb", &source);
        let diagnostic = err(f.run(&["ownership-project"]), "BE");
        assert!(
            diagnostic.contains("loan")
                || diagnostic.contains("borrow")
                || diagnostic.contains("shared"),
            "{interface}: {diagnostic}"
        );
    }
}

#[test]
fn directly_imported_public_extension_runs_from_another_module() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='interface-module-edge'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/interfaces/public_import/main.mb"),
    );
    f.write(
        "src/graphics.mb",
        include_str!("../fixtures/cli/interfaces/public_import/graphics.mb"),
    );
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "graphics.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "graphics.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn cross_module_extension_accepts_lowercase_string_in_source_and_wasm() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='string-spellings'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/structs/cross_module_extension_main.mb"),
    );
    f.write(
        "src/text_ops.mb",
        include_str!("../fixtures/cli/structs/cross_module_extension_text_ops.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains("Result: i32(5)"));
    assert!(f.run(&["build", "--core"]).status.success());
    let artifact = f.run(&["run", &f.app_path()]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(source.stdout, artifact.stdout);
}
