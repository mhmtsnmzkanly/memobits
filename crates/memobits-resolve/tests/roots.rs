use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::{
    fs,
    sync::atomic::{AtomicUsize, Ordering},
};
static NEXT: AtomicUsize = AtomicUsize::new(0);
struct Fixture(std::path::PathBuf);
impl Fixture {
    fn new(math: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "mb-resolve-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(path.join("src")).unwrap();
        fs::write(
            path.join("project.toml"),
            "[package]\nname='test'\n[host.cli]\nentry='main::main'\n[exports]\nadd='math::add'\n",
        )
        .unwrap();
        fs::write(
            path.join("src/main.mb"),
            "use self::math::add; fn main() -> i32 { add(1, 2) }",
        )
        .unwrap();
        fs::write(path.join("src/math.mb"), math).unwrap();
        fs::write(path.join("src/unreachable.mb"), "not valid source").unwrap();
        Self(path)
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn library_and_application_load_different_roots() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    let project = Project::load(&f.0, None).unwrap();
    let app = resolve(&project, Target::Application);
    assert!(app.diagnostics.is_empty(), "{:?}", app.diagnostics);
    assert_eq!(
        app.modules.keys().map(String::as_str).collect::<Vec<_>>(),
        ["main", "math"]
    );
    let lib = resolve(&project, Target::Library);
    assert!(lib.diagnostics.is_empty());
    assert_eq!(
        lib.modules.keys().map(String::as_str).collect::<Vec<_>>(),
        ["math"]
    );
}

#[test]
fn compiler_owned_core_module_path_cannot_be_redeclared() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::create_dir_all(f.0.join("src/core")).unwrap();
    fs::write(f.0.join("src/core/ops.mb"), "pub interface Add {}").unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result.diagnostics.iter().any(|diagnostic| {
            diagnostic.message.contains("core::ops") && diagnostic.message.contains("reserved")
        }),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn bare_module_import_is_a_direct_extension_edge_not_a_symbol_alias() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "use math; fn main() -> i32 { math::add(1, 2) }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let resolution = resolve(&project, Target::Application);
    assert!(
        resolution.diagnostics.is_empty(),
        "{:?}",
        resolution.diagnostics
    );
    assert_eq!(
        resolution
            .module_imports
            .get("main")
            .unwrap()
            .iter()
            .map(String::as_str)
            .collect::<Vec<_>>(),
        ["math"]
    );
}

#[test]
fn symbol_import_loads_a_module_without_activating_it_as_an_extension_edge() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    let project = Project::load(&f.0, None).unwrap();
    let resolution = resolve(&project, Target::Application);
    assert!(
        resolution.diagnostics.is_empty(),
        "{:?}",
        resolution.diagnostics
    );
    assert!(!resolution.module_imports.contains_key("main"));
}

#[test]
fn list_is_a_core_type_and_legacy_alloc_imports_resolve_in_both_alloc_modes() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    for alloc_enabled in [true, false] {
        fs::write(
            f.0.join("project.toml"),
            format!(
                "[package]\nname='test'\n[host.cli]\nentry='main::main'\nallocator='{}'\n",
                if alloc_enabled { "growable" } else { "fixed" }
            ),
        )
        .unwrap();
        for source in [
            "fn main() { let values: List<u32> = []; }",
            "use alloc::List; fn main() { let values: List<u32> = []; }",
            "use alloc; fn main() { let values: alloc::List<u32> = []; }",
        ] {
            fs::write(f.0.join("src/main.mb"), source).unwrap();
            let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
            assert!(
                result.diagnostics.is_empty(),
                "alloc={alloc_enabled}, {source}: {:?}",
                result.diagnostics
            );
        }
    }

    for alloc_enabled in [true, false] {
        fs::write(
            f.0.join("project.toml"),
            format!(
                "[package]\nname='test'\n[host.cli]\nentry='main::main'\nallocator='{}'\n",
                if alloc_enabled { "growable" } else { "fixed" }
            ),
        )
        .unwrap();
        for source in [
            "fn main() { let value: Box<u32> = Box(1); }",
            "use alloc::Box; fn main() { let value: Box<u32> = Box(1); }",
        ] {
            fs::write(f.0.join("src/main.mb"), source).unwrap();
            let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
            assert!(
                result.diagnostics.is_empty(),
                "alloc={alloc_enabled}, {source}: {:?}",
                result.diagnostics
            );
        }
    }
}

#[test]
fn interface_signatures_extension_types_and_bodies_participate_in_resolution() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "type Point { x: i32 }\ninterface Draw { fn draw(borrow self) -> i32; }\nextend Point of Draw { fn draw(borrow self) -> i32 { self.x } }\nfn main() -> i32 { let point := Point { x: 42 }; point.draw() of Draw }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
}

#[test]
fn unknown_types_in_extensions_are_resolver_errors() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "interface Draw { fn draw(borrow self) -> Missing; }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code.to_string() == "NE003"),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn local_extensions_must_match_interface_method_signatures() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "type Point { x: i32 }\ninterface Draw { fn draw(borrow self, scale: i32) -> i32; }\nextend Point of Draw { fn draw(borrow self) -> u32 { 0u32 } }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("does not match interface 'main::Draw'")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn extension_conformance_resolves_qualified_and_imported_interfaces_and_parameter_access() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "use graphics; pub type Point { pub x: i32 }\npub interface Draw { fn draw(borrow self, input: borrow Point) -> i32; }\nfn main() -> i32 { 0 }",
    )
    .unwrap();
    fs::write(
        f.0.join("src/graphics.mb"),
        "use self::main::Point; use self::main::Draw; extend Point of Draw { fn draw(borrow self, input: share Point) -> i32 { self.x } }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("does not match interface 'main::Draw'")),
        "{:?}",
        result.diagnostics
    );

    fs::write(
        f.0.join("src/graphics.mb"),
        "use self::main::Point; extend Point of main::Draw { fn draw(borrow self, input: share main::Point) -> i32 { self.x } }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("does not match interface 'main::Draw'")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn extension_conformance_checks_receiver_mode_and_parameter_mutability() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    for (interface, implementation) in [
        (
            "pub interface Draw { fn draw(self) -> i32; }",
            "extend Point of Draw { fn draw(borrow self) -> i32 { self.x } }",
        ),
        (
            "pub interface Draw { fn draw(borrow self, var amount: i32) -> i32; }",
            "extend Point of Draw { fn draw(borrow self, amount: i32) -> i32 { self.x } }",
        ),
    ] {
        fs::write(
            f.0.join("src/main.mb"),
            format!("use graphics; pub type Point {{ pub x: i32 }}\n{interface}\nfn main() -> i32 {{ 0 }}"),
        )
        .unwrap();
        fs::write(
            f.0.join("src/graphics.mb"),
            format!("use self::main::Point; use self::main::Draw; {implementation}"),
        )
        .unwrap();
        let project = Project::load(&f.0, None).unwrap();
        let result = resolve(&project, Target::Application);
        assert!(
            result.diagnostics.iter().any(|diagnostic| diagnostic
                .message
                .contains("does not match interface 'main::Draw'")),
            "{:?}",
            result.diagnostics
        );
    }
}

#[test]
fn associated_type_bindings_are_required_and_substitute_method_signatures() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "type Left { value: i32 } type Right { value: i32 } type Result { value: i32 } interface Add { type Rhs; type Output; fn add(self, rhs: Rhs) -> Output; } extend Left of Add { type Rhs = Right; type Output = Result; fn add(self, rhs: Right) -> Result { Result { value: self.value + rhs.value } } } fn main() {}",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);

    fs::write(
        f.0.join("src/main.mb"),
        "type Left { value: i32 } type Right { value: i32 } type Result { value: i32 } interface Add { type Rhs; type Output; fn add(self, rhs: Rhs) -> Output; } extend Left of Add { type Rhs = Right; fn add(self, rhs: Left) -> Result { Result { value: self.value } } } fn main() {}",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("missing associated type binding 'Output'")),
        "{:?}",
        result.diagnostics
    );
    assert!(
        result.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("does not match interface 'main::Add'")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn extension_constraint_rejects_a_nominal_type_instead_of_an_interface() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "type Point { x: i32 }\ntype NotInterface { x: i32 }\nextend Point of NotInterface { fn draw(borrow self) -> i32 { self.x } }\nfn main() {}",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("is a type, not an interface")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn extension_conformance_resolves_transparent_aliases_locally_and_across_modules() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "use graphics; pub type Point { pub x: i32 } pub type Number = i32; pub interface Draw { fn draw(borrow self, amount: Number, pair: Number ! Number) -> Number ! Number; } extend Point of Draw { fn draw(borrow self, amount: i32, pair: i32 ! i32) -> i32 ! i32 { pair } } fn main() -> i32 { 0 }",
    ).unwrap();
    fs::write(
        f.0.join("src/graphics.mb"),
        "use self::main::{Point, Draw, Number}; pub type OtherNumber = Number; extend Point of Draw { fn draw(borrow self, amount: OtherNumber, pair: OtherNumber ! OtherNumber) -> Number ! OtherNumber { pair } }",
    ).unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        !result
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("does not match interface")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn extension_conformance_uses_lowercase_string_across_modules() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "use graphics; pub type Point { pub x: i32 } pub interface Text { fn echo(borrow self, input: string) -> string; } fn main() -> i32 { 0 }",
    )
    .unwrap();
    fs::write(
        f.0.join("src/graphics.mb"),
        "use self::main::{Point, Text}; extend Point of Text { fn echo(borrow self, input: string) -> string { input } }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
}

#[test]
fn extension_constraint_rejects_primitives_and_templates_as_interfaces() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    for constraint in ["i32", "List<i32>", "string"] {
        fs::write(
            f.0.join("src/main.mb"),
            format!("type Point {{ x: i32 }} extend Point of {constraint} {{ fn draw(borrow self) -> i32 {{ self.x }} }} fn main() {{}}"),
        ).unwrap();
        let project = Project::load(&f.0, None).unwrap();
        let result = resolve(&project, Target::Application);
        assert!(
            result
                .diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains("not a declared interface")),
            "constraint {constraint}: {:?}",
            result.diagnostics
        );
    }
}

#[test]
fn generic_parameters_are_scoped_types_during_name_resolution() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "pub interface Draw { fn draw(borrow self) -> i32; } pub type Box<T> { value: T } pub fn identity<T>(value: T) -> T where T: Draw { value } fn main() -> i32 { 0 }",
    ).unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        !result
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("unknown type 'T'")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn public_interface_cannot_expose_a_private_type() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "type Secret { value: i32 }\npub interface Reveal { fn reveal(borrow self) -> Secret; }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(
        result.diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("public signature exposes private type 'Secret'")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn extension_candidates_follow_direct_module_edges_and_public_visibility() {
    let f = Fixture::new(
        "pub fn add(a: i32, b: i32) -> i32 { a + b }\npub type Point { x: i32 }\npub interface Draw { fn draw(borrow self) -> i32; }\npub extend Point of Draw { fn draw(borrow self) -> i32 { 1 } }\nextend Point of Draw { fn draw(borrow self) -> i32 { 2 } }",
    );
    fs::write(
        f.0.join("src/main.mb"),
        "use math; fn main() -> i32 { math::add(1, 2) }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    let candidates = result.extension_candidates("main");
    assert_eq!(candidates.len(), 1);
    assert_eq!(candidates[0].package, "test");
    assert_eq!(candidates[0].module, "math");
    assert!(candidates[0].public);
    let local_candidates = result.extension_candidates("math");
    assert_eq!(local_candidates.len(), 2);
    assert_ne!(local_candidates[0].span, local_candidates[1].span);

    fs::write(
        f.0.join("src/main.mb"),
        "use self::math::add; fn main() -> i32 { add(1, 2) }",
    )
    .unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert!(result.extension_candidates("main").is_empty());
    fs::write(
        f.0.join("src/main.mb"),
        "use math::{add}; fn main() -> i32 { add(1, 2) }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert!(result.extension_candidates("main").is_empty());

    fs::write(
        f.0.join("src/bridge.mb"),
        "use math; pub fn via_math() -> i32 { math::add(1, 2) }",
    )
    .unwrap();
    fs::write(
        f.0.join("src/main.mb"),
        "use bridge; fn main() -> i32 { bridge::via_math() }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert!(result.modules.contains_key("math"));
    assert!(result.extension_candidates("main").is_empty());

    fs::write(
        f.0.join("project.toml"),
        "[package]\nname='test'\n[host.cli]\nentry='main::main'\n[exports]\nadd='math::add'\n[prelude]\nsum_add='math::add'\n",
    )
    .unwrap();
    fs::write(
        f.0.join("src/main.mb"),
        "fn main() -> i32 { sum_add(1, 2) }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert!(result.modules.contains_key("math"));
    assert!(result.extension_candidates("main").is_empty());
}

#[test]
fn extension_candidate_identity_includes_independent_package_name() {
    fn candidate_for(package: &str) -> (String, String, usize, usize) {
        let f = Fixture::new(
            "pub type Point { x: i32 } pub interface Draw { fn draw(borrow self) -> i32; } pub extend Point of Draw { fn draw(borrow self) -> i32 { self.x } }",
        );
        fs::write(
            f.0.join("project.toml"),
            format!("[package]\nname='{package}'\n[host.cli]\nentry='main::main'\n"),
        )
        .unwrap();
        fs::write(
            f.0.join("src/main.mb"),
            "use model; pub type Point { x: i32 } pub interface Draw { fn draw(borrow self) -> i32; } fn main() -> i32 { 0 }",
        )
        .unwrap();
        fs::write(f.0.join("src/model.mb"), "use self::main::Point; use self::main::Draw; pub extend Point of Draw { fn draw(borrow self) -> i32 { self.x } }").unwrap();
        let project = Project::load(&f.0, None).unwrap();
        let result = resolve(&project, Target::Application);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        let candidate = result.extension_candidates("main").remove(0);
        (
            candidate.package,
            candidate.module,
            candidate.span.start,
            candidate.span.end,
        )
    }

    let first = candidate_for("first-package");
    let second = candidate_for("second-package");
    assert_eq!(first.1, second.1, "fixture module paths should collide");
    assert_eq!(
        (first.2, first.3),
        (second.2, second.3),
        "fixture source spans should collide"
    );
    assert_ne!(
        first.0, second.0,
        "package identity must distinguish candidates"
    );
}

#[test]
fn missing_private_and_duplicate_definitions_are_rejected() {
    for (source, expected) in [
        ("fn add() {}", "ME007"),
        ("pub fn other() {}", "ME006"),
        ("pub fn add() {} pub fn add() {}", "ME005"),
    ] {
        let f = Fixture::new(source);
        let project = Project::load(&f.0, None).unwrap();
        for target in [Target::Application, Target::Library] {
            let result = resolve(&project, target);
            assert!(
                result
                    .diagnostics
                    .iter()
                    .any(|d| d.code.to_string() == expected),
                "{:?}",
                result.diagnostics
            );
        }
    }
}

#[test]
fn lexical_scopes_shadowing_and_parameters_are_checked() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    for (source, expected) in [
        ("fn main() { let x := x; }", Some("NE001")),
        ("fn main(x: i32, x: i32) {}", Some("NE002")),
        ("fn main() { { let x := 1; } x; }", Some("NE001")),
        ("fn main() { let x := 1; let x := x + 1; x; }", None),
    ] {
        fs::write(f.0.join("src/main.mb"), source).unwrap();
        let project = Project::load(&f.0, None).unwrap();
        let result = resolve(&project, Target::Application);
        if let Some(code) = expected {
            assert!(
                result
                    .diagnostics
                    .iter()
                    .any(|d| d.code.to_string() == code),
                "{:?}",
                result.diagnostics
            );
        } else {
            assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        }
    }
}

#[test]
fn qualified_call_discovers_module_without_use_statement() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    fs::write(
        f.0.join("src/main.mb"),
        "fn main() -> i32 { self::math::add(1, 2) }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let result = resolve(&project, Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert!(result.modules.contains_key("math"));
}

#[test]
fn local_type_annotations_and_enum_variants_are_resolved() {
    let f = Fixture::new("pub fn add() {}");
    for (source, expected) in [
        ("fn main(x: Missing) {}", Some("NE003")),
        ("type X { field: Missing } fn main() {}", Some("NE003")),
        ("fn main() { let p := Missing { x: 1 }; }", Some("NE003")),
        (
            "type P { x: i32 } fn main() { let p := P { x: unknown }; }",
            Some("NE001"),
        ),
        (
            "type P { x: i32 } fn main() { let p := P { x: 1 }; let q := p.x; }",
            None,
        ),
        (
            "type State [ Idle ] fn main() { State::Missing; }",
            Some("NE004"),
        ),
        (
            "type State [ Idle ] fn main() -> State { State::Idle }",
            None,
        ),
        ("type Alias = i32; fn main(x: Alias) -> i32 { x }", None),
    ] {
        fs::write(f.0.join("src/main.mb"), source).unwrap();
        let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        if let Some(code) = expected {
            assert!(
                result
                    .diagnostics
                    .iter()
                    .any(|d| d.code.to_string() == code),
                "{:?}",
                result.diagnostics
            );
        } else {
            assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
        }
    }
}

#[test]
fn imported_and_prelude_annotations_require_types() {
    let f = Fixture::new("pub type Number = i32; pub fn add() {}");
    for (imports, annotation, expected) in [
        ("use math::Number as N;", "N", None),
        ("use math::add as N;", "N", Some("ME008")),
        ("", "math::add", Some("ME008")),
        ("", "N", None),
    ] {
        let prelude = if imports.is_empty() && annotation == "N" {
            "[prelude]\nN='math::Number'\n"
        } else {
            ""
        };
        fs::write(
            f.0.join("project.toml"),
            format!("[package]\nname='test'\n[host.cli]\nentry='main::main'\n{prelude}"),
        )
        .unwrap();
        fs::write(
            f.0.join("src/main.mb"),
            format!("{imports} fn main(x: {annotation}) {{}}"),
        )
        .unwrap();
        let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        match expected {
            Some(code) => assert!(
                result
                    .diagnostics
                    .iter()
                    .any(|d| d.code.to_string() == code),
                "{:?}",
                result.diagnostics
            ),
            None => assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics),
        }
    }
}

#[test]
fn application_entry_cannot_be_a_type() {
    let f = Fixture::new("pub fn add() {}");
    fs::write(f.0.join("src/main.mb"), "type main = i32;").unwrap();
    let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert!(result
        .diagnostics
        .iter()
        .any(|d| d.code.to_string() == "ME009"));
}

#[test]
fn imported_enum_variants_resolve_through_aliases_and_qualified_paths() {
    let f = Fixture::new("pub type State [ Idle, Ready(i32) ]");
    for source in [
        "use math::State as S; fn main() { S::Idle; S::Ready(1); }",
        "fn main() { self::math::State::Idle; }",
        "use math::State::Idle; fn main() { Idle; }",
    ] {
        fs::write(f.0.join("src/main.mb"), source).unwrap();
        let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    }
    fs::write(
        f.0.join("src/main.mb"),
        "use math::State as S; fn main() { S::Missing; }",
    )
    .unwrap();
    let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert!(result
        .diagnostics
        .iter()
        .any(|d| d.code.to_string() == "ME006"));
}

#[test]
fn public_signatures_cannot_expose_private_local_types() {
    let f = Fixture::new("pub fn add() {}");
    for (definition, leaks) in [
        ("pub fn api(x: Hidden) {}", true),
        ("use self::main::Hidden as H; pub fn api(x: H) {}", true),
        ("pub fn api(x: self::main::Hidden) {}", true),
        ("pub fn api(x: main::Hidden) {}", true),
        ("pub type Alias = Hidden;", true),
        ("pub type Event [ Data(Hidden) ]", true),
        ("pub type Wrapper { pub value: Hidden }", true),
        ("pub type Wrapper { value: Hidden }", false),
        ("fn internal(x: Hidden) {}", false),
    ] {
        fs::write(
            f.0.join("src/main.mb"),
            format!("type Hidden = i32; {definition} fn main() {{}}"),
        )
        .unwrap();
        let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        assert_eq!(
            result
                .diagnostics
                .iter()
                .any(|d| d.code.to_string() == "ME010"),
            leaks,
            "{:?}",
            result.diagnostics
        );
    }
}

#[test]
fn prelude_alias_cannot_hide_private_type_in_public_signature() {
    let f = Fixture::new("pub fn add() {}");
    fs::write(
        f.0.join("project.toml"),
        "[package]\nname='test'\n[host.cli]\nentry='main::main'\n[prelude]\nH='self::main::Hidden'\n",
    )
    .unwrap();
    fs::write(
        f.0.join("src/main.mb"),
        "type Hidden = i32; pub fn api(x: H) {} fn main() {}",
    )
    .unwrap();
    let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert!(
        result
            .diagnostics
            .iter()
            .any(|d| d.code.to_string() == "ME010"),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn imported_outcome_alias_variants_check_names_and_visibility() {
    let f = Fixture::new(
        "use inner::Read as Inner;
         pub type Maybe = i32?;
         pub type Read = Inner;
         type Hidden = i32 ?! Error;",
    );
    fs::write(f.0.join("src/inner.mb"), "pub type Read = i32 ! Error;").unwrap();
    for (source, expected) in [
        (
            "use math::Maybe; use math::Read as R; fn main() { Maybe::Some(7); R::Ok(7); }",
            None,
        ),
        ("fn main() { math::Read::Missing(7); }", Some("ME006")),
        ("fn main() { math::Hidden::Ok; }", Some("ME007")),
    ] {
        fs::write(f.0.join("src/main.mb"), source).unwrap();
        let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        let codes: Vec<_> = result
            .diagnostics
            .iter()
            .map(|d| d.code.to_string())
            .collect();
        assert_eq!(codes, expected.into_iter().collect::<Vec<_>>(), "{source}");
    }
}

#[test]
fn public_outcome_signatures_cannot_expose_private_nested_types() {
    let f = Fixture::new(
        "type Hidden { pub value: i32 }
         pub fn make() -> (array<Hidden, 2> ?! Error)? { None }",
    );
    fs::write(f.0.join("src/main.mb"), "use math::make; fn main() {}").unwrap();
    let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert!(
        result
            .diagnostics
            .iter()
            .any(|d| d.code.to_string() == "ME010" && d.message.contains("Hidden")),
        "{:?}",
        result.diagnostics
    );
}

#[test]
fn reference_arguments_participate_in_name_and_visibility_checks() {
    let f = Fixture::new("type Hidden { pub value: i32 }");
    for (source, expected) in [
        ("fn main() { let a: (borrow Missing)? = None; }", "NE003"),
        (
            "fn main() { let a: (borrow math::Hidden)? = None; }",
            "ME007",
        ),
        (
            "type Hidden { value: i32 } pub type Maybe = (borrow Hidden)?; fn main() {}",
            "ME010",
        ),
    ] {
        fs::write(f.0.join("src/main.mb"), source).unwrap();
        let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        assert!(
            result
                .diagnostics
                .iter()
                .any(|d| d.code.to_string() == expected),
            "{source}: {:?}",
            result.diagnostics
        );
    }
}

#[test]
fn cross_module_anonymous_enum_alias_qualified_variant_lookup() {
    let f = Fixture::new(
        "pub type State = enum [Ready, Stopped];
         pub type Event = enum [Ping(i32), Idle];
         type HiddenState = enum [Secret];",
    );
    for (source, expected) in [
        (
            "use math::State; use math::Event as Ev; \
             fn main() { let a := State::Ready; let b := Ev::Ping(7); let c := math::State::Stopped; }",
            None,
        ),
        ("fn main() { math::State::Missing; }", Some("ME006")),
        (
            "use math::State; fn main() { State::Missing; }",
            Some("ME006"),
        ),
        ("fn main() { math::HiddenState::Secret; }", Some("ME007")),
    ] {
        fs::write(f.0.join("src/main.mb"), source).unwrap();
        let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        let codes: Vec<_> = result
            .diagnostics
            .iter()
            .map(|d| d.code.to_string())
            .collect();
        assert_eq!(codes, expected.into_iter().collect::<Vec<_>>(), "{source}");
    }
}

#[test]
fn pub_use_reexports_public_declarations_and_rejects_private_ones() {
    let f = Fixture::new(
        "pub fn double(x: i32) -> i32 { x + x }\n\
         pub type Pair { a: i32, b: i32 }\n\
         fn hidden() -> i32 { 0 }\n",
    );
    fs::write(
        f.0.join("src/facade.mb"),
        "pub use math::double;\n\
         pub use math::double as twice;\n\
         pub use math::Pair;\n\
         use math::double as private_alias;\n",
    )
    .unwrap();
    fs::write(
        f.0.join("src/main.mb"),
        "use facade::twice;\n\
         use facade::Pair;\n\
         fn main() -> i32 { let p := Pair { a: 1, b: 2 }; facade::double(p.a) + twice(p.b) }\n",
    )
    .unwrap();
    let result = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert!(result.diagnostics.is_empty(), "{:?}", result.diagnostics);
    assert_eq!(
        result.resolve_reexport("facade", "twice"),
        Some(("math".into(), "double".into()))
    );
    assert_eq!(result.resolve_reexport("facade", "private_alias"), None);

    fs::write(
        f.0.join("src/main.mb"),
        "use facade::private_alias;\nfn main() -> i32 { private_alias(1) }\n",
    )
    .unwrap();
    let private_use = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert_eq!(
        private_use
            .diagnostics
            .iter()
            .map(|d| d.code.to_string())
            .collect::<Vec<_>>(),
        vec!["ME006"]
    );

    fs::write(f.0.join("src/facade.mb"), "pub use math::hidden;\n").unwrap();
    fs::write(
        f.0.join("src/main.mb"),
        "use facade::hidden;\nfn main() -> i32 { hidden() }\n",
    )
    .unwrap();
    let reexport_private = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert!(reexport_private
        .diagnostics
        .iter()
        .any(|d| d.code.to_string() == "ME007"));
}

#[test]
fn named_and_default_arguments_desugar_and_reject_invalid_calls() {
    let f = Fixture::new("pub fn helper() -> i32 { 1 }\n");
    fs::write(
        f.0.join("src/main.mb"),
        "fn calc(a: i32, b: i32 = 10, c: i32 = 20) -> i32 { a + b + c }\n\
         fn main() -> i32 { calc(1) + calc(c: 2, a: 3) }\n",
    )
    .unwrap();
    let ok = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
    assert!(ok.diagnostics.is_empty(), "{:?}", ok.diagnostics);

    for (bad, expected_msg) in [
        (
            "fn f(a: i32, b: i32) -> i32 { a + b }\nfn main() -> i32 { f(a: 1, 2) }\n",
            "positional argument cannot follow a named argument",
        ),
        (
            "fn f(a: i32) -> i32 { a }\nfn main() -> i32 { f(z: 1) }\n",
            "function 'f' has no parameter 'z'",
        ),
        (
            "fn f(a: i32, b: i32 = 1) -> i32 { a + b }\nfn main() -> i32 { f(1, a: 2) }\n",
            "duplicate argument for parameter 'a'",
        ),
        (
            "fn f(a: i32, b: i32 = 1) -> i32 { a + b }\nfn main() -> i32 { f(b: 2) }\n",
            "missing required argument for parameter 'a'",
        ),
    ] {
        fs::write(f.0.join("src/main.mb"), bad).unwrap();
        let res = resolve(&Project::load(&f.0, None).unwrap(), Target::Application);
        assert!(
            res.diagnostics
                .iter()
                .any(|d| d.message.contains(expected_msg)),
            "expected {expected_msg:?} in {:?}",
            res.diagnostics
        );
    }
}

#[test]
fn references_resolve_to_declarations_and_exclude_local_bindings() {
    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    let source = r#"use self::math::add as sum;
type Point { x: i32 }
fn read(p: Point) -> i32 { p.x }
fn main() -> i32 {
    let sum := sum(1, 2);
    read(Point { x: sum }) + math::add(3, 4)
}"#;
    fs::write(f.0.join("src/main.mb"), source).unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let app = resolve(&project, Target::Application);
    assert!(app.diagnostics.is_empty(), "{:?}", app.diagnostics);
    let uses = |module, name| {
        let id = app.symbols.lookup(module, name).unwrap();
        let mut spans = app
            .symbols
            .references()
            .iter()
            .filter(|usage| usage.target == id)
            .map(|usage| &source[usage.span.start..usage.span.end])
            .collect::<Vec<_>>();
        spans.sort();
        spans
    };
    assert_eq!(uses("math", "add"), ["math::add", "sum"]);
    assert_eq!(uses("main", "Point"), ["Point", "Point { x: sum }"]);
    assert_eq!(uses("main", "read"), ["read"]);
}

#[test]
fn shadowed_imports_keep_their_definition_checks_without_creating_type_dependencies() {
    let f = Fixture::new("pub fn T() {}");
    fs::write(
        f.0.join("src/main.mb"),
        "use math::T; fn identity<T>(x: T) -> T { x } fn main() { identity(42); }",
    )
    .unwrap();
    let project = Project::load(&f.0, None).unwrap();
    let app = resolve(&project, Target::Application);
    assert!(
        app.diagnostics
            .iter()
            .any(|d| d.code.to_string() == "ME008"),
        "{:?}",
        app.diagnostics
    );
    let id = app.symbols.lookup("math", "T").unwrap();
    assert!(app
        .symbols
        .references()
        .iter()
        .all(|usage| usage.target != id));
}

#[test]
fn core_selection_respects_bindings_and_loads_only_referenced_modules() {
    let f = Fixture::new("");
    let project = Project::load(&f.0, None).unwrap();
    for (source, expected) in [
        ("type KeyMap; type ByteView; fn main() { let EqSet := 42; }", vec![]),
        ("fn identity<KeyMap>(x: KeyMap) -> KeyMap { x } fn main() {}", vec![]),
        ("interface Has { type Item; } type Row { n: u32 } extend Row of Has { type Item = ByteView<4>; } fn main() {}", vec!["Core byte I/O"]),
        ("fn main(a: IntSet) {}", vec!["Core collections"]),
        ("fn main(a: ByteView<4>) {}", vec!["Core byte I/O"]),
        ("type Key { id: u32 } extend Key of KeyIdentity { fn key_id(borrow self) -> u32 { self.id } } fn main() {}", vec!["Core key collections"]),
        ("fn main(a: IntSet, b: EqSet<i32>, c: ByteCursor<4>) {}", vec!["Core byte I/O", "Core collections", "Core key collections"]),
    ] {
        fs::write(f.0.join("src/main.mb"), source).unwrap();
        let app = resolve(&project, Target::Application);
        assert!(app.diagnostics.is_empty(), "{:?}", app.diagnostics);
        let mut selected = app.modules.keys().filter_map(|path| memobits_core::library::lookup(path).map(|m| m.label)).collect::<Vec<_>>();
        selected.sort_unstable();
        assert_eq!(selected, expected);
        let ids = app.modules.values().map(|module| module.id.0).collect::<std::collections::BTreeSet<_>>();
        assert_eq!(ids.len(), app.modules.len());
    }
}

#[test]
fn live_parse_cache_tracks_moved_overlays_including_diagnostics() {
    use memobits_project::PackageGraph;
    use memobits_resolve::{resolve_packages_with_source_overrides, ParseCache};
    use std::collections::BTreeMap;

    let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
    let path = f.0.join("src/math.mb").canonicalize().unwrap();
    let mut cache = ParseCache::default();
    let mut check = |text: &str, errors: bool, expected| {
        let compilation = PackageGraph::load(Project::load(&f.0, None).unwrap())
            .unwrap()
            .compilation();
        let overlays = BTreeMap::from([(path.clone(), text.to_owned())]);
        let target = Target::Application;
        let actual = cache.resolve(&compilation, target, &overlays);
        assert_eq!(
            !actual.diagnostics.is_empty(),
            errors,
            "{:?}",
            actual.diagnostics
        );
        assert!(actual == resolve_packages_with_source_overrides(&compilation, target, &overlays));
        assert_eq!((cache.hits(), cache.rebased()), expected);
    };
    let good = "pub fn add(a: i32, b: i32) -> i32 { a - b }";
    let broken = "// π\r\npub fn add(";
    check(good, false, (0, 0));
    fs::write(f.0.join("src/a.mb"), "").unwrap();
    check(good, false, (2, 2));
    check(broken, true, (1, 0));
    fs::remove_file(f.0.join("src/a.mb")).unwrap();
    check(broken, true, (2, 2));
    check(good, false, (1, 0));
}

#[cfg(feature = "syntax-cache")]
mod module_cache {
    use super::*;
    use memobits_project::{PackageCompilation, PackageGraph};
    use memobits_resolve::{resolve_packages_with_source_overrides, ModuleCache};
    use std::collections::BTreeMap;

    fn compilation(f: &Fixture) -> PackageCompilation {
        PackageGraph::load(Project::load(&f.0, None).unwrap())
            .unwrap()
            .compilation()
    }

    fn check(
        cache: &mut ModuleCache,
        compilation: &PackageCompilation,
        target: Target,
        expected: (usize, usize),
    ) {
        *cache = ModuleCache::from_trusted_snapshot(&cache.trusted_snapshot()).unwrap();
        let sources = BTreeMap::new();
        let actual = cache.resolve(compilation, target, &sources);
        assert!(actual.diagnostics.is_empty(), "{:?}", actual.diagnostics);
        assert!(actual == resolve_packages_with_source_overrides(compilation, target, &sources));
        assert_eq!((cache.hits(), cache.len()), expected);
    }

    #[test]
    fn reuse_precedes_test_filtering_and_rebinds_before_resolving_names() {
        let f = Fixture::new("type State = enum [Ready, Stopped];
            type Point { x: i32 }
            extend Point { fn original(borrow self) -> i32 { self.x } }
            pub fn add(a: i32, b: i32) -> i32 { let state := State::Ready; a + b }
            test fn literals() { assert(0xFF_u8 == 255u8); assert(1.5f == 1.5f32); assert('λ' == 'λ'); }");
        fs::write(f.0.join("src/unreachable.mb"), "").unwrap();
        let project = compilation(&f);
        let mut cache = ModuleCache::default();
        check(&mut cache, &project, Target::Application, (0, 2));
        check(&mut cache, &project, Target::Test, (2, 3));
        check(&mut cache, &project, Target::Library, (1, 1));
        check(&mut cache, &project, Target::Application, (1, 2));
        // A new, unreachable file sorts before both loaded modules.
        fs::write(f.0.join("src/a.mb"), "").unwrap();
        let reordered = compilation(&f);
        check(&mut cache, &reordered, Target::Application, (2, 2));
        assert_eq!(cache.rebased(), 2);
        fs::write(
            f.0.join("src/main.mb"),
            "use self::math::add; fn main() -> i32 { add(1, 3) }",
        )
        .unwrap();
        check(&mut cache, &reordered, Target::Application, (1, 2));
        // The edited main and the original math file now share an encoded
        // origin. Distinct text digests must survive the same snapshot.
        check(&mut cache, &reordered, Target::Application, (2, 2));
        assert_eq!(cache.rebased(), 1);
        fs::remove_file(f.0.join("src/a.mb")).unwrap();
        check(&mut cache, &project, Target::Application, (2, 2));
        assert_eq!(cache.rebased(), 1);
    }

    #[test]
    fn overlays_and_read_failures_never_replay_disk_trees() {
        let f = Fixture::new("pub fn add(a: i32, b: i32) -> i32 { a + b }");
        let project = compilation(&f);
        let path = f.0.join("src/math.mb").canonicalize().unwrap();
        let mut cache = ModuleCache::default();
        check(&mut cache, &project, Target::Application, (0, 2));
        let overlays = BTreeMap::from([(path.clone(), "fn other() {}".to_owned())]);
        let actual = cache.resolve(&project, Target::Application, &overlays);
        assert!(!actual.diagnostics.is_empty());
        assert!(
            actual
                == resolve_packages_with_source_overrides(&project, Target::Application, &overlays)
        );
        assert_eq!((cache.hits(), cache.len()), (1, 1));
        check(&mut cache, &project, Target::Application, (1, 2));
        fs::remove_file(path).unwrap();
        let actual = cache.resolve(&project, Target::Application, &BTreeMap::new());
        assert!(!actual.diagnostics.is_empty());
        assert!(actual == memobits_resolve::resolve_packages(&project, Target::Application));
        assert_eq!((cache.hits(), cache.len()), (1, 1));
    }

    #[test]
    fn long_binary_and_postfix_chains_in_filtered_tests_obey_the_parser_limit() {
        // Use the CLI's stack size as in the syntax nesting tests.
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(|| {
                for (base, step) in [("1", " + 1"), ("f", "()")] {
                    let source = |depth| {
                        format!(
                            "pub fn add(a: i32, b: i32) -> i32 {{ a + b }}
                    test fn deep() {{ {base}{}; }}",
                            step.repeat(depth)
                        )
                    };
                    let f = Fixture::new(&source(memobits_syntax::MAX_NESTING - 8));
                    let project = compilation(&f);
                    let mut cache = ModuleCache::default();
                    check(&mut cache, &project, Target::Application, (0, 2));
                    check(&mut cache, &project, Target::Application, (2, 2));
                    fs::write(f.0.join("src/a.mb"), "").unwrap();
                    let project = compilation(&f);
                    check(&mut cache, &project, Target::Application, (2, 2));
                    assert_eq!(cache.rebased(), 2);
                    fs::write(
                        f.0.join("src/math.mb"),
                        source(2 * memobits_syntax::MAX_NESTING),
                    )
                    .unwrap();
                    let error = cache.resolve(&project, Target::Application, &BTreeMap::new());
                    assert!(error
                        .diagnostics
                        .iter()
                        .any(|d| d.message.contains("syntax nesting is too deep")));
                    assert!(
                        error == memobits_resolve::resolve_packages(&project, Target::Application)
                    );
                    assert_eq!((cache.hits(), cache.len()), (1, 1));
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}

#[test]
fn cyclic_diamond_parses_once_and_preserves_per_caller_visibility() {
    use memobits_project::PackageGraph;
    use memobits_resolve::{resolve_packages_with_source_overrides, ParseCache};
    use std::collections::BTreeMap;

    let f = Fixture::new("use left; fn hidden() -> i32 { 20 } pub fn add() -> i32 { hidden() }");
    fs::write(
        f.0.join("src/main.mb"),
        "use left; use right; fn main() -> i32 { left::value() + right::value() }",
    )
    .unwrap();
    fs::write(
        f.0.join("src/left.mb"),
        "use math::add as sum; pub fn value() -> i32 { let sum := sum(); sum }",
    )
    .unwrap();
    let right = f.0.join("src/right.mb");
    fs::write(
        &right,
        "use math; fn sum() -> i32 { 2 } pub fn value() -> i32 { math::add() + sum() }",
    )
    .unwrap();
    let graph = PackageGraph::load(Project::load(&f.0, None).unwrap())
        .unwrap()
        .compilation();
    let mut cache = ParseCache::default();
    let target = Target::Application;
    let cold = cache.resolve(&graph, target, &BTreeMap::new());
    assert!(cold.diagnostics.is_empty(), "{:?}", cold.diagnostics);
    assert_eq!(cold.modules.len(), 4);
    assert_eq!(cache.hits(), 0);
    assert!(cold == cache.resolve(&graph, target, &BTreeMap::new()));
    assert_eq!(cache.hits(), 4);
    let uses = |module, name| {
        let id = cold.symbols.lookup(module, name).unwrap();
        cold.symbols
            .references()
            .iter()
            .filter(|r| r.target == id)
            .count()
    };
    assert_eq!(uses("math", "add"), 2);
    assert_eq!(uses("right", "sum"), 1);

    let path = right.canonicalize().unwrap();
    for (member, code) in [("hidden", "ME007"), ("absent", "ME006")] {
        let edits = BTreeMap::from([(
            path.clone(),
            format!("use math; pub fn value() -> i32 {{ math::{member}() }}"),
        )]);
        let edited = cache.resolve(&graph, target, &edits);
        assert_eq!(cache.hits(), 3);
        assert_eq!(edited.diagnostics.len(), 1, "{:?}", edited.diagnostics);
        let diagnostic = &edited.diagnostics[0];
        assert_eq!(diagnostic.code.to_string(), code);
        assert_eq!(diagnostic.span.unwrap().source, cold.modules["right"].id);
        assert!(edited == resolve_packages_with_source_overrides(&graph, target, &edits));
        assert!(edited == cache.resolve(&graph, target, &edits));
        assert_eq!(cache.hits(), 4);
    }
    assert!(cold == cache.resolve(&graph, target, &BTreeMap::new()));
}
