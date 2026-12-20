mod common;

use common::Fixture;

#[test]
fn anonymous_records_and_contextual_inline_enum_variants_run_in_source_and_wasm() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-shapes'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_anonymous_shapes/anonymous_shapes.mb"),
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(67)\n");

    let build = f.run(&["build", "--core", "--output", "d1-shapes.wasm"]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-shapes.wasm"]);
    assert!(
        wasm.status.success(),
        "Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn anonymous_record_types_require_the_exact_shape() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-shape-rejection'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn main(flag: bool) -> i32 { let left := { x: 1, y: true }; let right := { x: 2, z: true }; let value := if flag { left } else { right }; value.x }",
    );
    let output = f.run(&["analyze-project"]);
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("TE013"), "{stderr}");
    assert!(
        stderr.contains("if branches have incompatible types"),
        "{stderr}"
    );
}

#[test]
fn inline_anonymous_enum_declarations_keep_distinct_identity_in_projects() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-enum-identity'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "type First = enum [Ready, Stopped]; type Second = enum [Ready, Stopped]; fn make() -> Second { Ready } fn take_first(value: First) {} fn main() { take_first(make()); }",
    );
    let output = f.run(&["analyze-project"]);
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("TE002"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[test]
fn local_inline_enum_annotation_resolves_without_module_variant_declarations() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-local-enum'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_anonymous_shapes/local_enum.mb"),
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "d1-local-enum.wasm"]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-local-enum.wasm"]);
    assert!(
        wasm.status.success(),
        "Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn field_bearing_nominal_with_trailing_extension_runs_in_source_and_wasm() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-field-extension'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_anonymous_shapes/field_extension.mb"),
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "d1-field-extension.wasm"]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-field-extension.wasm"]);
    assert!(
        wasm.status.success(),
        "Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn payload_anonymous_enums_construct_and_extract_multi_field_payloads_in_source_and_wasm() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-anonymous-payloads'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_anonymous_shapes/anonymous_payloads.mb"),
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "d1-anonymous-payloads.wasm"]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-anonymous-payloads.wasm"]);
    assert!(
        wasm.status.success(),
        "Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn anonymous_payload_enum_identity_and_payload_types_are_checked() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-anonymous-payload-rejections'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "type First = enum [Item(i32), Empty]; type Second = enum [Item(i32), Empty]; fn make() -> Second { Item(42) } fn take_first(value: First) {} fn main() { take_first(make()); }",
    );
    let output = f.run(&["analyze-project"]);
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("TE002"), "{stderr}");
    assert!(!stderr.contains("panicked"), "{stderr}");

    f.write(
        "src/main.mb",
        "fn main() { let value: enum [Item(i32), Empty] = Item(true); }",
    );
    let output = f.run(&["analyze-project"]);
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("TE002"), "{stderr}");
    assert!(stderr.contains("expected i32, found bool"), "{stderr}");

    for (source, code, message) in [
        (
            "fn main() { let item: enum [Item(i32)] = Item; }",
            "TE028",
            "carries 1 payload value(s)",
        ),
        (
            "fn main() { let item: enum [Item(i32)] = Item(); }",
            "TE010",
            "expects 1 argument(s), found 0",
        ),
    ] {
        f.write("src/main.mb", source);
        let output = f.run(&["analyze-project"]);
        assert!(!output.status.success(), "{source}: {output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(stderr.contains(code), "{source}: {stderr}");
        assert!(stderr.contains(message), "{source}: {stderr}");
    }

    f.write(
        "src/main.mb",
        "fn main(value: i32?) { let item: enum [Borrowed((borrow i32)?)] = Borrowed(value); }",
    );
    let output = f.run(&["analyze-project"]);
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("TE017"), "{stderr}");
    assert!(
        stderr.contains("reference type arguments require embedded-loan tracking"),
        "{stderr}"
    );

    f.write(
        "src/main.mb",
        "type Choice = enum [Owned(string), Empty]; fn size(value: Choice) -> u32 { match value { Owned(text) => text.len() as u32, Empty => 0 } } fn main() -> u32 { let text := \"alpha\".concat(\"\"); let value: Choice = Owned(text); size(value) }",
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: u32(5)\n");

    let output = f.run(&["build", "--core", "--output", "owned-payload.wasm"]);
    assert!(output.status.success(), "{output:?}");
    let wasm = f.run(&["run", "owned-payload.wasm"]);
    assert!(
        wasm.status.success(),
        "Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, b"Result: i32(5)\n");
}

#[test]
fn generic_nominal_trailing_methods_specialize_for_each_receiver_type() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-generic-inherent'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_anonymous_shapes/generic_inherent.mb"),
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "d1-generic-inherent.wasm"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-generic-inherent.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn generic_nominal_method_specialization_reaches_mutual_method_calls() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-generic-mutual-methods'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_anonymous_shapes/generic_mutual_methods.mb"),
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "d1-generic-mutual-methods.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-generic-mutual-methods.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn generic_nominal_method_can_instantiate_a_generic_free_function() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-generic-method-function'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/d1_anonymous_shapes/generic_method_function.mb"),
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "d1-generic-method-function.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-generic-method-function.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn generic_nominal_method_visibility_crosses_only_public_direct_imports() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-generic-method-visibility'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/geometry.mb",
        "pub type Box<T> { pub value: T } extend { pub fn read(borrow self) -> T { self.value } }",
    );
    f.write(
        "src/main.mb",
        "use geometry; use geometry::Box; fn main() -> i32 { let value := Box<i32> { value: 42 }; value.read() }",
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&[
        "build",
        "--core",
        "--output",
        "d1-generic-method-visibility.wasm",
    ]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "d1-generic-method-visibility.wasm"]);
    assert!(
        wasm.status.success(),
        "{}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);

    f.write(
        "src/geometry.mb",
        "pub type Box<T> { pub value: T } extend { fn hidden(borrow self) -> T { self.value } }",
    );
    f.write(
        "src/main.mb",
        "use geometry; use geometry::Box; fn main() -> i32 { let value := Box<i32> { value: 42 }; value.hidden() }",
    );
    let hidden = f.run(&["run"]);
    assert!(!hidden.status.success(), "{hidden:?}");
    let stderr = String::from_utf8_lossy(&hidden.stderr);
    assert!(stderr.contains("TE007"), "{stderr}");
    assert!(
        stderr.contains("matching inherent extension is private or inactive"),
        "{stderr}"
    );
}

#[test]
fn generic_nominal_method_specialization_limit_is_reported() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-generic-method-limit'\n[host.cli]\nentry='main::main'\n",
    );
    let mut source = String::new();
    for index in 0..257 {
        source.push_str(&format!("type Marker{index} {{}}\n"));
    }
    source.push_str(
        "type Box<T> { value: i32 } extend { fn ping(borrow self) -> i32 { if self.value == 0 { 0 } else { self.ping() } } }\nfn main() {\n",
    );
    for index in 0..257 {
        source.push_str(&format!(
            "let value{index} := Box<Marker{index}> {{ value: Marker{index} {{}} }}; value{index}.ping();\n"
        ));
    }
    source.push_str("}\n");
    f.write("src/main.mb", &source);

    let output = f.run(&["analyze-project"]);
    assert!(!output.status.success(), "{output:?}");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains(
            "generic method specialization limit exceeded (maximum 256 distinct methods)"
        ),
        "{stderr}"
    );
}

#[test]
fn generic_nominal_method_visibility_rejects_symbol_transitive_and_private_extensions() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-generic-method-visibility-edges'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/geometry.mb",
        "pub type Box<T> { pub value: T } extend { pub fn read(borrow self) -> T { self.value } }",
    );
    f.write(
        "src/main.mb",
        "use geometry::Box; fn main() -> i32 { let value := Box<i32> { value: 42 }; value.read() }",
    );
    let symbol_only = f.run(&["run"]);
    assert!(!symbol_only.status.success(), "{symbol_only:?}");
    let stderr = String::from_utf8_lossy(&symbol_only.stderr);
    assert!(stderr.contains("TE024"), "{stderr}");
    assert!(
        stderr.contains("struct 'Box<i32>' has no field 'read'"),
        "{stderr}"
    );

    f.write("src/bridge.mb", "use geometry; pub fn marker() {}");
    f.write(
        "src/main.mb",
        "use bridge; use geometry::Box; fn main() -> i32 { let value := Box<i32> { value: 42 }; value.read() }",
    );
    let transitive = f.run(&["run"]);
    assert!(!transitive.status.success(), "{transitive:?}");
    let stderr = String::from_utf8_lossy(&transitive.stderr);
    assert!(stderr.contains("TE024"), "{stderr}");
    assert!(
        stderr.contains("struct 'Box<i32>' has no field 'read'"),
        "{stderr}"
    );

    f.write(
        "src/geometry.mb",
        "pub type Box<T> { pub value: T } extend Box<i32> { pub fn hidden(borrow self) -> i32 { self.value } }",
    );
    f.write(
        "src/main.mb",
        "use geometry; use geometry::Box; fn main() -> i32 { let value := Box<i32> { value: 42 }; value.hidden() }",
    );
    let private_extension = f.run(&["run"]);
    assert!(!private_extension.status.success(), "{private_extension:?}");
    let stderr = String::from_utf8_lossy(&private_extension.stderr);
    assert!(stderr.contains("TE007"), "{stderr}");
    assert!(
        stderr.contains("matching inherent extension is private or inactive"),
        "{stderr}"
    );
}

#[test]
fn cross_module_anonymous_enum_alias_qualified_variants_run_and_reject_unknown_variants() {
    let f = Fixture::new("memobits-d1-shapes");
    f.write(
        "project.toml",
        "[package]\nname='d1-cross-module-anon-enum'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/defs.mb",
        "pub type State = enum [Ready, Stopped];\npub type Event = enum [Ping(i32), Idle];\n",
    );
    f.write(
        "src/main.mb",
        r#"use defs::State;
use defs::Event as Ev;

fn score_state(s: State) -> i32 {
    match s {
        State::Ready => 20,
        State::Stopped => 2,
    }
}

fn score_event(e: Ev) -> i32 {
    match e {
        Ev::Ping(v) => v,
        Ev::Idle => 0,
    }
}

fn main() -> i32 {
    let a := State::Ready;
    let b := defs::State::Stopped;
    let c := Ev::Ping(20);
    score_state(a) + score_state(b) + score_event(c)
}
"#,
    );

    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = f.run(&["build", "--core", "--output", "cross-anon-enum.wasm"]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let wasm = f.run(&["run", "cross-anon-enum.wasm"]);
    assert!(
        wasm.status.success(),
        "Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, source.stdout);

    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["run", "--engine", "wasmtime", "cross-anon-enum.wasm"]);
        assert!(
            exec.status.success(),
            "Wasmtime run failed: {}",
            String::from_utf8_lossy(&exec.stderr)
        );
        assert_eq!(exec.stdout, source.stdout);
    }

    // Unknown variant on a cross-module anonymous enum alias must still be rejected with ME006.
    f.write(
        "src/main.mb",
        "use defs::State;\nfn main() -> i32 { let s := State::Missing; 0 }\n",
    );
    let invalid = f.run(&["check"]);
    assert!(!invalid.status.success(), "{invalid:?}");
    let stderr = String::from_utf8_lossy(&invalid.stderr);
    assert!(stderr.contains("ME006"), "{stderr}");
}
