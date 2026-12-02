use super::{err, Fixture};
use std::fs;

#[cfg(feature = "wasmtime")]
#[test]
fn scalar_application_components_validate_and_execute() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-scalar'\nentry='main::main'\n",
    );
    for (source, expected) in [
        ("fn main() -> i32 { 42 }", "Result: i32(42)\n"),
        ("fn main() -> bool { true }", "Result: i32(1)\n"),
        ("fn main() -> u8 { 255 }", "Result: i32(255)\n"),
        ("fn main() -> i8 { -128 }", "Result: i32(-128)\n"),
        ("fn main() -> u16 { 65535 }", "Result: i32(65535)\n"),
        ("fn main() -> i16 { -32768 }", "Result: i32(-32768)\n"),
        ("fn main() -> u32 { 4294967295 }", "Result: i32(-1)\n"),
        (
            "fn main() -> u64 { 18446744073709551615 }",
            "Result: i64(-1)\n",
        ),
        ("fn main() -> char { 'é' }", "Result: i32(233)\n"),
        ("fn main() -> f32 { 1.5 }", "Result: f32(1.5)\n"),
        ("fn main() -> f64 { 1.5 }", "Result: f64(1.5)\n"),
        ("fn main() -> i64 { -7 }", "Result: i64(-7)\n"),
        ("fn main() {}", "Result: Unit\n"),
    ] {
        f.write("src/main.mb", source);
        let build = f.run(&["build", "--component", "--output", "component.wasm"]);
        assert!(build.status.success(), "{source}: {build:?}");
        let bytes = fs::read(f.0.join("component.wasm")).unwrap();
        wasmparser::Validator::new().validate_all(&bytes).unwrap();
        let second_build = f.run(&["build", "--component", "--output", "component-again.wasm"]);
        assert!(second_build.status.success(), "{source}: {second_build:?}");
        assert_eq!(
            bytes,
            fs::read(f.0.join("component-again.wasm")).unwrap(),
            "{source}"
        );
        let wit_parser::decoding::DecodedWasm::Component(wit, world) =
            wit_parser::decoding::decode(&bytes).unwrap()
        else {
            panic!("expected executable component")
        };
        let world = &wit.worlds[world];
        assert!(world.imports.is_empty());
        assert_eq!(world.exports.len(), 1);
        let export = world.exports.values().next().unwrap();
        let wit_parser::WorldItem::Function(function) = export else {
            panic!("expected function export")
        };
        assert_eq!(function.name, "main");
        assert!(function.params.is_empty());
        let expected_type = match source {
            "fn main() -> i32 { 42 }" => Some(wit_parser::Type::S32),
            "fn main() -> bool { true }" => Some(wit_parser::Type::Bool),
            "fn main() -> u8 { 255 }" => Some(wit_parser::Type::U8),
            "fn main() -> i8 { -128 }" => Some(wit_parser::Type::S8),
            "fn main() -> u16 { 65535 }" => Some(wit_parser::Type::U16),
            "fn main() -> i16 { -32768 }" => Some(wit_parser::Type::S16),
            "fn main() -> u32 { 4294967295 }" => Some(wit_parser::Type::U32),
            "fn main() -> u64 { 18446744073709551615 }" => Some(wit_parser::Type::U64),
            "fn main() -> char { 'é' }" => Some(wit_parser::Type::Char),
            "fn main() -> f32 { 1.5 }" => Some(wit_parser::Type::F32),
            "fn main() -> f64 { 1.5 }" => Some(wit_parser::Type::F64),
            "fn main() -> i64 { -7 }" => Some(wit_parser::Type::S64),
            _ => None,
        };
        assert_eq!(function.result, expected_type);
        let component = f.run(&["exec", "component.wasm"]);
        assert!(component.status.success(), "{source}: {component:?}");
        assert_eq!(component.stdout, expected.as_bytes(), "{source}");
        assert!(component.stderr.is_empty());
        let core_build = f.run(&["build", "--output", "core.wasm"]);
        assert!(core_build.status.success(), "{source}: {core_build:?}");
        let core = f.run(&["run", "core.wasm"]);
        assert!(core.status.success(), "{source}: {core:?}");
        assert_eq!(core.stdout, component.stdout, "{source}");
        assert_eq!(core.stderr, component.stderr, "{source}");
    }
}

#[test]
fn component_build_rejects_unsupported_targets_without_replacing_output() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-gates'\nentry='main::main'\n",
    );
    f.write("component.wasm", "preserve this artifact");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/gates/derived_error.mb"),
    );
    let result = f.run(&["build", "--component", "--output", "component.wasm"]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("exact root Error"));
    assert!(String::from_utf8_lossy(&result.stderr)
        .replace('\\', "/")
        .contains("src/main.mb:1:"));
    assert_eq!(
        fs::read(f.0.join("component.wasm")).unwrap(),
        b"preserve this artifact"
    );
    let result = f.run(&["build", "--component", "--tests"]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("cannot be combined with --tests"));
}

#[test]
fn component_host_import_uses_wit_and_requires_the_manifest_capability() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='component-host'\nentry='main::main'\n[host]\nprofile='cli'\n[[host.imports]]\nmodule='memobits:console'\nname='write_i32'\nparams=['i32']\nresult='unit'\n");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/host/write_i32.mb"),
    );
    let output = f.run(&["build", "--component", "--output", "component.wasm"]);
    assert!(output.status.success(), "{output:?}");
    let bytes = fs::read(f.0.join("component.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component")
    };
    let world = &resolve.worlds[world];
    assert_eq!(world.imports.len(), 1);
    let wit_parser::WorldItem::Interface { id, .. } = world.imports.values().next().unwrap() else {
        panic!("expected WIT interface")
    };
    let interface = &resolve.interfaces[*id];
    let write = &interface.functions["write-i32"];
    assert_eq!(
        write.params,
        vec![("value".to_owned(), wit_parser::Type::S32)]
    );
    assert_eq!(write.result, None);
    #[cfg(feature = "wasmtime")]
    {
        let missing = f.run(&["exec", "component.wasm"]);
        assert!(!missing.status.success());
        assert!(missing.stdout.is_empty());
        assert!(String::from_utf8_lossy(&missing.stderr).contains("memobits:console/console"));
        let exec = f.run(&["exec", "component.wasm", "--project", "project.toml"]);
        assert!(exec.status.success(), "{exec:?}");
        assert!(exec.stderr.is_empty());
        assert_eq!(exec.stdout, b"Host i32: 42\nResult: i32(7)\n");
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_runner_rejects_outcome_metadata_that_disagrees_with_wit_result() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-metadata-mismatch'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/scalar/answer.mb"),
    );
    let build = f.run(&["build", "--component", "--output", "component.wasm"]);
    assert!(build.status.success(), "{build:?}");

    let bytes = fs::read(f.0.join("component.wasm")).unwrap();
    let corrupted = memobits_runtime::with_custom_section(
        &bytes,
        "memobits.component.outcome",
        b"root-option-v1",
    );
    fs::write(f.0.join("mismatched.wasm"), corrupted).unwrap();
    let run = f.run(&["exec", "mismatched.wasm"]);
    assert!(!run.status.success(), "{run:?}");
    assert!(run.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&run.stderr)
            .contains("component option metadata does not match its result"),
        "{run:?}"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn scalar_components_report_missing_exports_traps_and_fuel_exhaustion() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-failures'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/traps/assertion.mb"),
    );
    let build = f.run(&["build", "--component", "--output", "component.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let missing = f.run(&["exec", "component.wasm", "--entry", "missing"]);
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("missing function export"));
    let trap = f.run(&["exec", "component.wasm"]);
    assert!(!trap.status.success());
    assert!(
        String::from_utf8_lossy(&trap.stderr).contains("assertion failed"),
        "{trap:?}"
    );
    let build_core = f.run(&["build", "--output", "core.wasm"]);
    assert!(build_core.status.success());
    let core_trap = f.run(&["run", "core.wasm"]);
    assert_eq!(trap.status.code(), core_trap.status.code());
    assert_eq!(trap.stderr, core_trap.stderr);
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/traps/fuel_exhaustion.mb"),
    );
    let build = f.run(&["build", "--component", "--output", "loop.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let fuel = f.run(&["exec", "loop.wasm", "--fuel", "100"]);
    assert!(!fuel.status.success());
    assert!(String::from_utf8_lossy(&fuel.stderr).contains("fuel exhausted"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_checked_traps_and_stack_overflow_match_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-traps'\nentry='main::main'\n[build]\nstack_size=65536\n",
    );
    for (source, expected) in [
        (
            include_str!("../fixtures/cli/components/traps/division_by_zero.mb"),
            "division by zero",
        ),
        (
            include_str!("../fixtures/cli/components/traps/array_bounds.mb"),
            "array index out of bounds",
        ),
        (
            include_str!("../fixtures/cli/components/traps/stack_overflow.mb"),
            "stack overflow",
        ),
    ] {
        f.write("src/main.mb", source);
        for args in [
            &["build", "--output", "core.wasm"][..],
            &["build", "--component", "--output", "component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let core = f.run(&["run", "core.wasm"]);
        let component = f.run(&["exec", "component.wasm"]);
        assert!(!core.status.success(), "{source}: {core:?}");
        assert_eq!(component.status.code(), core.status.code(), "{source}");
        assert_eq!(component.stdout, core.stdout, "{source}");
        assert_eq!(component.stderr, core.stderr, "{source}: {component:?}");
        assert!(String::from_utf8_lossy(&component.stderr).contains(expected));
    }
}

#[cfg(not(feature = "wasmtime"))]
#[test]
fn component_build_remains_available_without_wasmtime_execution() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-no-engine'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/scalar/answer.mb"),
    );
    let build = f.run(&["build", "--component", "--output", "component.wasm"]);
    assert!(build.status.success(), "{build:?}");
    wasmparser::Validator::new()
        .validate_all(&fs::read(f.0.join("component.wasm")).unwrap())
        .unwrap();
    let exec = f.run(&["exec", "component.wasm"]);
    assert!(!exec.status.success());
    assert!(String::from_utf8_lossy(&exec.stderr).contains("without the wasmtime feature"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn scalar_library_component_exports_selected_functions_with_wit_names() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='component-lib'\n[export]\naddNumbers='math::add'\nthe_answer='math::answer'\n");
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/scalar_exports.mb"),
    );
    let build = f.run(&["build", "--lib", "--component", "--output", "library.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("library.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(wit, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component")
    };
    let world = &wit.worlds[world];
    assert!(world.imports.is_empty());
    assert_eq!(world.exports.len(), 2);
    let mut functions = world
        .exports
        .values()
        .map(|item| match item {
            wit_parser::WorldItem::Function(f) => (f.name.as_str(), f),
            _ => panic!("expected function"),
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let add = functions.remove("add-numbers").unwrap();
    assert_eq!(
        add.params,
        vec![
            ("left-value".to_owned(), wit_parser::Type::S32),
            ("right-value".to_owned(), wit_parser::Type::S32)
        ]
    );
    assert_eq!(add.result, Some(wit_parser::Type::S32));
    assert!(functions.contains_key("the-answer"));
    let engine = wasmtime::Engine::default();
    let compiled = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let linker = wasmtime::component::Linker::new(&engine);
    let instance = linker.instantiate(&mut store, &compiled).unwrap();
    let add = instance
        .get_typed_func::<(i32, i32), (i32,)>(&mut store, "add-numbers")
        .unwrap();
    assert_eq!(add.call(&mut store, (19, 23)).unwrap(), (42,));
    add.post_return(&mut store).unwrap();
    let exec = f.run(&["exec", "library.wasm", "--entry", "the-answer"]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Result: i32(42)\n");
    assert!(exec.stderr.is_empty());
    let rejected = f.run(&["exec", "library.wasm", "--entry", "add-numbers"]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("takes parameters"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_outcomes_preserve_export_names_arguments_and_values() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    let manifest = "[package]\nname='library-outcomes'\nentry='main::main'\n";
    let exports = "[export]\nmaybeValue='main::maybe'\ncheckedValue='main::checked'\noptionalValue='main::optional'\nthe_scalar='main::scalar'\n";
    let functions = include_str!("../fixtures/cli/components/library/outcome_exports.mb");
    let cases = [
        (
            "some",
            "i64?",
            "maybe(4294967297, true)",
            "Some(i64(4294967297))",
        ),
        ("none", "i64?", "maybe(0, false)", "None"),
        ("success", "i32 ! Error", "checked(false)", "Ok(i32(42))"),
        (
            "failure",
            "i32 ! Error",
            "checked(true)",
            "Err(Error, code=4294967295)",
        ),
        (
            "present",
            "f64 ?! Error",
            "optional(1, 2.5)",
            "Ok(Some(f64(2.5)))",
        ),
        ("absent", "f64 ?! Error", "optional(0, 0.0)", "Ok(None)"),
        (
            "failed",
            "f64 ?! Error",
            "optional(2, 0.0)",
            "Err(Error, code=7)",
        ),
    ];
    let mut manifest = format!("{manifest}{exports}");
    let mut library = functions.to_owned();
    for (name, ty, call, expected) in cases {
        manifest.push_str(&format!("{name}='main::{name}'\n"));
        library.push_str(&format!("pub fn {name}() -> {ty} {{ {call} }}\n"));
        f.write("project.toml", &manifest);
        f.write(
            "src/main.mb",
            &format!("{library}fn main() -> {ty} {{ {call} }}"),
        );
        let source = f.run(&["run"]);
        assert!(source.status.success(), "{name}: {source:?}");
        assert_eq!(
            source.stdout,
            format!("Result: {expected}\n").as_bytes(),
            "{name}"
        );
    }
    f.write("project.toml", &format!("{manifest}main='main::some'\n"));
    f.write("src/main.mb", &format!("{library}fn main() {{}}"));
    for args in [
        &["build", "--lib", "--output", "core.wasm"][..],
        &[
            "build",
            "--lib",
            "--component",
            "--output",
            "component.wasm",
        ][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let repeated_build = f.run(&[
        "build",
        "--lib",
        "--component",
        "--output",
        "component-again.wasm",
    ]);
    assert!(repeated_build.status.success(), "{repeated_build:?}");
    assert_eq!(
        fs::read(f.0.join("component.wasm")).unwrap(),
        fs::read(f.0.join("component-again.wasm")).unwrap()
    );
    for (name, _, _, expected) in cases.into_iter().chain([
        ("main", "", "", "Some(i64(4294967297))"),
        ("the_scalar", "", "", "i32(19)"),
    ]) {
        let component_name = name.replace('_', "-");
        for (command, artifact, entry) in [
            ("run", "core.wasm", name),
            ("exec", "core.wasm", name),
            ("exec", "component.wasm", component_name.as_str()),
        ] {
            let output = f.run(&[command, artifact, "--entry", entry]);
            assert!(
                output.status.success(),
                "{command} {artifact} {entry}: {output:?}"
            );
            assert_eq!(output.stdout, format!("Result: {expected}\n").as_bytes());
        }
    }
    let engine = wasmtime::Engine::default();
    let core = wasmtime::Module::new(&engine, fs::read(f.0.join("core.wasm")).unwrap()).unwrap();
    let mut core_store = wasmtime::Store::new(&engine, ());
    let core = wasmtime::Instance::new(&mut core_store, &core, &[]).unwrap();
    let memory = core
        .get_memory(&mut core_store, memobits_entry_abi::MEMORY_EXPORT)
        .unwrap();
    let core_maybe = core
        .get_typed_func::<(i64, i32), (i32, i32)>(&mut core_store, "maybeValue")
        .unwrap();
    let core_optional = core
        .get_typed_func::<(i32, f64), (i32, i32)>(&mut core_store, "optionalValue")
        .unwrap();
    let (maybe_address, maybe_size) = core_maybe.call(&mut core_store, (4294967297, 1)).unwrap();
    let maybe_start = maybe_address as usize;
    let maybe_end = maybe_start + maybe_size as usize;
    let saved = memory.data(&core_store)[maybe_start..maybe_end].to_vec();
    let (optional_address, optional_size) = core_optional.call(&mut core_store, (1, 2.5)).unwrap();
    let optional_start = optional_address as usize;
    let optional_end = optional_start + optional_size as usize;
    let alignment = memobits_entry_abi::RESULT_ALIGNMENT as usize;
    assert_eq!(maybe_start % alignment, 0);
    assert_eq!(optional_start % alignment, 0);
    let first_alias = core
        .get_typed_func::<(), (i32, i32)>(&mut core_store, "some")
        .unwrap();
    let second_alias = core
        .get_typed_func::<(), (i32, i32)>(&mut core_store, "main")
        .unwrap();
    let (first_address, first_size) = first_alias.call(&mut core_store, ()).unwrap();
    let (second_address, second_size) = second_alias.call(&mut core_store, ()).unwrap();
    assert_eq!(first_size, second_size);
    assert_ne!(first_address, second_address);
    assert!(maybe_end <= optional_start || optional_end <= maybe_start);
    assert_eq!(memory.data(&core_store)[maybe_start..maybe_end], saved);
    assert_eq!(
        core_maybe.call(&mut core_store, (0, 0)).unwrap(),
        (maybe_address, maybe_size)
    );
    assert_ne!(memory.data(&core_store)[maybe_start..maybe_end], saved);

    let bytes = fs::read(f.0.join("component.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(wit, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component");
    };
    let maybe = wit.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(f) if f.name == "maybe-value" => Some(f),
            _ => None,
        })
        .unwrap();
    assert_eq!(
        maybe.params,
        [
            ("input-value".into(), wit_parser::Type::S64),
            ("present".into(), wit_parser::Type::Bool),
        ]
    );
    let Some(wit_parser::Type::Id(option)) = maybe.result else {
        panic!("expected option");
    };
    assert!(matches!(
        wit.types[option].kind,
        wit_parser::TypeDefKind::Option(wit_parser::Type::S64)
    ));
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let maybe = instance
        .get_typed_func::<(i64, bool), (Option<i64>,)>(&mut store, "maybe-value")
        .unwrap();
    let optional = instance.get_func(&mut store, "optional-value").unwrap();
    for (state, present) in [(1, true), (0, false), (2, true), (1, true)] {
        let value = 4294967297 + i64::from(state);
        assert_eq!(
            maybe.call(&mut store, (value, present)).unwrap(),
            (present.then_some(value),)
        );
        maybe.post_return(&mut store).unwrap();
        let mut results = [Val::Bool(false)];
        optional
            .call(
                &mut store,
                &[Val::S32(state), Val::Float64(2.5)],
                &mut results,
            )
            .unwrap();
        match (state, &results[0]) {
            (0, Val::Result(Ok(Some(value)))) => assert!(matches!(**value, Val::Option(None))),
            (1, Val::Result(Ok(Some(value)))) => {
                assert!(
                    matches!(&**value, Val::Option(Some(value)) if matches!(**value, Val::Float64(2.5)))
                );
            }
            (2, Val::Result(Err(Some(value)))) => {
                assert!(
                    matches!(&**value, Val::Record(fields) if matches!(fields.as_slice(), [(name, Val::U32(7))] if name == "code"))
                );
            }
            _ => panic!("unexpected result for {state}: {results:?}"),
        }
        optional.post_return(&mut store).unwrap();
    }
    for (command, artifact, entry) in [
        ("run", "core.wasm", "maybeValue"),
        ("exec", "core.wasm", "maybeValue"),
        ("exec", "component.wasm", "maybe-value"),
    ] {
        let rejected = f.run(&[command, artifact, "--entry", entry]);
        assert!(!rejected.status.success());
        let diagnostic = String::from_utf8_lossy(&rejected.stderr);
        assert!(
            diagnostic.contains("this runner accepts no arguments"),
            "{diagnostic}"
        );
    }
    let duplicate = memobits_runtime::with_custom_section(
        &bytes,
        "memobits.component.outcome",
        b"library-v1\0maybe-value\0root-option-v1",
    );
    fs::write(f.0.join("duplicate-component.wasm"), duplicate).unwrap();
    let output = f.run(&["exec", "duplicate-component.wasm", "--entry", "some"]);
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("duplicate component outcome metadata")
    );

    let bytes = fs::read(f.0.join("core.wasm")).unwrap();
    let duplicate =
        memobits_runtime::with_custom_section(&bytes, memobits_entry_abi::LIBRARY_SECTION, b"");
    fs::write(f.0.join("duplicate-core.wasm"), duplicate).unwrap();
    for command in ["run", "exec"] {
        let output = f.run(&[command, "duplicate-core.wasm", "--entry", "some"]);
        assert!(!output.status.success());
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("duplicate library export metadata")
        );
    }
}

#[test]
fn library_outcomes_reject_unsupported_signatures_without_replacing_output() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='library-outcomes'\n[export]\nwork='main::work'\n",
    );
    for (source, expected) in [
        (
            include_str!("../fixtures/cli/components/library/gates_nested_option.mb"),
            "nested",
        ),
        (
            include_str!("../fixtures/cli/components/library/gates_array_payload.mb"),
            "primitive payload",
        ),
        (
            include_str!("../fixtures/cli/components/library/gates_unit_payload.mb"),
            "primitive success payload",
        ),
        (
            include_str!("../fixtures/cli/components/library/gates_derived_error.mb"),
            "exact root Error",
        ),
        (
            include_str!("../fixtures/cli/components/library/gates_option_parameter.mb"),
            "owned scalar parameters",
        ),
    ] {
        f.write("src/main.mb", source);
        for args in [
            &["build", "--lib", "--output", "library.wasm"][..],
            &["build", "--lib", "--component", "--output", "library.wasm"][..],
        ] {
            f.write("library.wasm", "existing artifact");
            let diagnostic = err(f.run(args), "LE900");
            assert!(diagnostic.contains(expected), "{source}: {diagnostic}");
            assert!(
                diagnostic.replace('\\', "/").contains("src/main.mb")
                    || diagnostic.contains("main:"),
                "{source}: {diagnostic}"
            );
            assert_eq!(
                fs::read(f.0.join("library.wasm")).unwrap(),
                b"existing artifact"
            );
        }
    }
    let parameters = (0..17)
        .map(|index| format!("value{index}: i32"))
        .collect::<Vec<_>>()
        .join(", ");
    f.write(
        "src/main.mb",
        &format!("pub fn work({parameters}) -> i32? {{ Some(value0) }}"),
    );
    let core = f.run(&["build", "--lib", "--output", "core.wasm"]);
    assert!(core.status.success(), "{core:?}");
    let diagnostic = err(
        f.run(&["build", "--lib", "--component", "--output", "library.wasm"]),
        "PE006",
    );
    assert!(
        diagnostic.contains("at most 16 scalar parameters"),
        "{diagnostic}"
    );
    assert_eq!(
        fs::read(f.0.join("library.wasm")).unwrap(),
        b"existing artifact"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_accepts_the_canonical_limit_of_16_scalar_parameters() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    let suffixes = [
        "zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
        "eleven", "twelve", "thirteen", "fourteen", "fifteen",
    ];
    let parameters = suffixes
        .iter()
        .map(|suffix| format!("value_{suffix}: i32"))
        .collect::<Vec<_>>()
        .join(", ");
    let sum = suffixes
        .iter()
        .map(|suffix| format!("value_{suffix}"))
        .collect::<Vec<_>>()
        .join(" + ");
    f.write(
        "project.toml",
        "[package]\nname='component-arity-boundary'\n[export]\nsumValues='math::sum_values'\n",
    );
    f.write(
        "src/math.mb",
        &format!("pub fn sum_values({parameters}) -> i32 {{ {sum} }}"),
    );

    for args in [
        &["build", "--lib", "--output", "library.wasm"][..],
        &[
            "build",
            "--lib",
            "--component",
            "--output",
            "component.wasm",
        ][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }

    let bytes = fs::read(f.0.join("component.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component");
    };
    let function = resolve.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "sum-values" => {
                Some(function)
            }
            _ => None,
        })
        .unwrap();
    assert_eq!(function.params.len(), 16);
    assert!(function
        .params
        .iter()
        .zip(suffixes.iter())
        .all(|((name, ty), suffix)| {
            name == &format!("value-{suffix}") && *ty == wit_parser::Type::S32
        }));
    assert_eq!(function.result, Some(wit_parser::Type::S32));

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let sum = instance.get_func(&mut store, "sum-values").unwrap();
    let params = (1..=16).map(Val::S32).collect::<Vec<_>>();
    let mut results = [Val::S32(0)];
    sum.call(&mut store, &params, &mut results).unwrap();
    assert!(matches!(results, [Val::S32(136)]));
    sum.post_return(&mut store).unwrap();
}

#[test]
fn library_component_rejects_normalized_name_collisions_without_overwrite() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='component-collision'\n[export]\nvalueOne='math::first'\nvalue_one='math::second'\n");
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/normalized_export_collision.mb"),
    );
    f.write("library.wasm", "preserve");
    let output = f.run(&["build", "--lib", "--component", "--output", "library.wasm"]);
    assert!(!output.status.success(), "{output:?}");
    let message = String::from_utf8_lossy(&output.stderr);
    assert!(
        message.contains("valueOne")
            && message.contains("value_one")
            && message.contains("value-one"),
        "{message}"
    );
    assert_eq!(fs::read(f.0.join("library.wasm")).unwrap(), b"preserve");
}

#[test]
fn component_names_reject_nonletter_kebab_segments_with_source_spans() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/nonletter_kebab_segment.mb"),
    );

    for (alias, expected_name, expected_file) in [
        ("bad_0", "bad_0", "src/math.mb:"),
        ("answer", "value_0", "src/math.mb:"),
    ] {
        f.write(
            "project.toml",
            &format!(
                "[package]\nname='component-invalid-name'\n[export]\n{alias}='math::answer'\n"
            ),
        );
        f.write("library.wasm", "previous artifact");
        let output = f.run(&["build", "--lib", "--component", "--output", "library.wasm"]);
        assert!(!output.status.success(), "{output:?}");
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        assert!(
            diagnostic.contains("invalid component identifier"),
            "{diagnostic}"
        );
        assert!(diagnostic.contains(expected_name), "{diagnostic}");
        assert!(
            diagnostic.replace('\\', "/").contains(expected_file),
            "{diagnostic}"
        );
        assert_eq!(
            fs::read(f.0.join("library.wasm")).unwrap(),
            b"previous artifact"
        );
    }
}

#[test]
fn component_parameter_names_reject_normalized_collisions_without_overwrite() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-parameter-collision'\n[export]\nsum='math::sum'\n",
    );
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/parameter_name_collision.mb"),
    );
    f.write("library.wasm", "previous artifact");

    let output = f.run(&["build", "--lib", "--component", "--output", "library.wasm"]);
    assert!(!output.status.success(), "{output:?}");
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(
        diagnostic.contains("value_one") && diagnostic.contains("valueOne"),
        "{diagnostic}"
    );
    assert!(diagnostic.contains("value-one"), "{diagnostic}");
    assert!(
        diagnostic.replace('\\', "/").contains("src/math.mb:"),
        "{diagnostic}"
    );
    assert_eq!(
        fs::read(f.0.join("library.wasm")).unwrap(),
        b"previous artifact"
    );
}

#[test]
fn outcome_types_export_collision_does_not_replace_component_output() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-types-collision'\n[export]\ntypes='math::scalar'\nchecked='math::checked'\n",
    );
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/outcome_interface_collision.mb"),
    );
    f.write("library.wasm", "previous artifact");

    let output = f.run(&["build", "--lib", "--component", "--output", "library.wasm"]);
    assert!(!output.status.success(), "{output:?}");
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    assert!(
        diagnostic.contains("collides with the required outcome types interface"),
        "{diagnostic}"
    );
    assert_eq!(
        fs::read(f.0.join("library.wasm")).unwrap(),
        b"previous artifact"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_host_then_trap_preserves_core_output_and_diagnostic() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='component-host-trap'\nentry='main::main'\n[host]\nprofile='cli'\n[[host.imports]]\nmodule='memobits:console'\nname='write_i32'\nparams=['i32']\nresult='unit'\n");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/host/write_then_trap.mb"),
    );
    for args in [
        &["build", "--output", "core.wasm"][..],
        &["build", "--component", "--output", "component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{build:?}");
    }
    let core = f.run(&["run", "core.wasm", "--project", "project.toml"]);
    let component = f.run(&["exec", "component.wasm", "--project", "project.toml"]);
    assert!(!core.status.success());
    assert_eq!(component.status.code(), core.status.code());
    assert_eq!(component.stdout, b"Host i32: 42\n");
    assert_eq!(component.stdout, core.stdout);
    assert_eq!(component.stderr, core.stderr);
    assert!(String::from_utf8_lossy(&component.stderr).contains("assertion failed"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_standalone_options_match_source_and_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-option'\nentry='main::main'\n",
    );
    for (source, expected, wit) in [
        (
            include_str!("../fixtures/cli/components/option/bool_some.mb"),
            "Result: Some(bool(true))\n",
            wit_parser::Type::Bool,
        ),
        (
            include_str!("../fixtures/cli/components/option/i8_some.mb"),
            "Result: Some(i8(-128))\n",
            wit_parser::Type::S8,
        ),
        (
            include_str!("../fixtures/cli/components/option/u16_some.mb"),
            "Result: Some(u16(65535))\n",
            wit_parser::Type::U16,
        ),
        (
            include_str!("../fixtures/cli/components/option/i32_some.mb"),
            "Result: Some(i32(42))\n",
            wit_parser::Type::S32,
        ),
        (
            include_str!("../fixtures/cli/components/option/i64_some.mb"),
            "Result: Some(i64(-9223372036854775808))\n",
            wit_parser::Type::S64,
        ),
        (
            include_str!("../fixtures/cli/components/option/u64_some.mb"),
            "Result: Some(u64(18446744073709551615))\n",
            wit_parser::Type::U64,
        ),
        (
            include_str!("../fixtures/cli/components/option/f32_some.mb"),
            "Result: Some(f32(1.5))\n",
            wit_parser::Type::F32,
        ),
        (
            include_str!("../fixtures/cli/components/option/f64_some.mb"),
            "Result: Some(f64(2.5))\n",
            wit_parser::Type::F64,
        ),
        (
            include_str!("../fixtures/cli/components/option/char_some.mb"),
            "Result: Some(char('🦀'))\n",
            wit_parser::Type::Char,
        ),
        (
            include_str!("../fixtures/cli/components/option/bool_none.mb"),
            "Result: None\n",
            wit_parser::Type::Bool,
        ),
        (
            include_str!("../fixtures/cli/components/option/i64_none.mb"),
            "Result: None\n",
            wit_parser::Type::S64,
        ),
    ] {
        f.write("src/main.mb", source);
        let source_run = f.run(&["run"]);
        for args in [
            &["build", "--output", "core.wasm"][..],
            &["build", "--component", "--output", "component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
            if args.contains(&"--component") {
                assert!(String::from_utf8_lossy(&build.stdout).contains("1 export(s)"));
            }
        }
        let bytes = fs::read(f.0.join("component.wasm")).unwrap();
        let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
            wit_parser::decoding::decode(&bytes).unwrap()
        else {
            panic!("expected component")
        };
        let main = resolve.worlds[world]
            .exports
            .values()
            .find_map(|item| match item {
                wit_parser::WorldItem::Function(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .unwrap();
        let Some(wit_parser::Type::Id(id)) = main.result else {
            panic!("expected option")
        };
        assert!(matches!(resolve.types[id].kind, wit_parser::TypeDefKind::Option(ty) if ty == wit));
        let core = f.run(&["run", "core.wasm"]);
        let core_exec = f.run(&["exec", "core.wasm"]);
        let component = f.run(&["exec", "component.wasm"]);
        for output in [&source_run, &core, &core_exec, &component] {
            assert_eq!(output.status.code(), Some(0), "{source}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{source}");
            assert!(output.stderr.is_empty(), "{source}: {output:?}");
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_nested_i32_options_match_source_core_and_component() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-nested-option'\nentry='main::main'\n",
    );
    for (source, expected) in [
        (
            include_str!("../fixtures/cli/components/nested_option/none.mb"),
            "Result: None\n",
        ),
        (
            include_str!("../fixtures/cli/components/nested_option/some_none.mb"),
            "Result: Some(None)\n",
        ),
        (
            include_str!("../fixtures/cli/components/nested_option/some_some.mb"),
            "Result: Some(Some(i32(42)))\n",
        ),
    ] {
        f.write("src/main.mb", source);
        let source_run = f.run(&["run"]);
        for args in [
            &["build", "--output", "nested-core.wasm"][..],
            &["build", "--component", "--output", "nested-component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let bytes = fs::read(f.0.join("nested-component.wasm")).unwrap();
        let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
            wit_parser::decoding::decode(&bytes).unwrap()
        else {
            panic!("expected component")
        };
        let main = resolve.worlds[world]
            .exports
            .values()
            .find_map(|item| match item {
                wit_parser::WorldItem::Function(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .unwrap();
        let Some(wit_parser::Type::Id(outer_id)) = main.result else {
            panic!("expected outer option result")
        };
        let wit_parser::TypeDefKind::Option(wit_parser::Type::Id(inner_id)) =
            resolve.types[outer_id].kind
        else {
            panic!("expected nested WIT option")
        };
        assert!(matches!(
            resolve.types[inner_id].kind,
            wit_parser::TypeDefKind::Option(wit_parser::Type::S32)
        ));

        let core = f.run(&["run", "nested-core.wasm"]);
        let core_exec = f.run(&["exec", "nested-core.wasm"]);
        let component = f.run(&["exec", "nested-component.wasm"]);
        for output in [&source_run, &core, &core_exec, &component] {
            assert_eq!(output.status.code(), Some(0), "{source}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{source}: {output:?}");
            assert!(output.stderr.is_empty(), "{source}: {output:?}");
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_root_outcomes_match_source_and_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-outcome'\nentry='main::main'\n",
    );
    for (source, expected) in [
        (
            include_str!("../fixtures/cli/components/outcome/i32_ok.mb"),
            "Result: Ok(i32(42))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/i32_err.mb"),
            "Result: Err(Error, code=9)\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/i8_ok.mb"),
            "Result: Ok(i8(-128))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/i16_ok.mb"),
            "Result: Ok(i16(-32768))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/u8_ok.mb"),
            "Result: Ok(u8(255))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/u16_ok.mb"),
            "Result: Ok(u16(65535))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/u32_ok.mb"),
            "Result: Ok(u32(4294967295))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/max_error_code.mb"),
            "Result: Err(Error, code=4294967295)\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/i64_err.mb"),
            "Result: Err(Error, code=123)\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/f64_err.mb"),
            "Result: Err(Error, code=321)\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/i64_ok.mb"),
            "Result: Ok(i64(-9223372036854775808))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/u64_ok.mb"),
            "Result: Ok(u64(18446744073709551615))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/bool_ok.mb"),
            "Result: Ok(bool(true))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/f32_ok.mb"),
            "Result: Ok(f32(1.5))\n",
        ),
        (
            include_str!("../fixtures/cli/components/outcome/f64_ok.mb"),
            "Result: Ok(f64(2.5))\n",
        ),
    ] {
        f.write("src/main.mb", source);
        let source_run = f.run(&["run"]);
        assert!(source_run.status.success(), "{source}: {source_run:?}");
        for args in [
            &["build", "--output", "outcome-core.wasm"][..],
            &["build", "--component", "--output", "outcome.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let bytes = fs::read(f.0.join("outcome.wasm")).unwrap();
        let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
            wit_parser::decoding::decode(&bytes).unwrap()
        else {
            panic!("expected component")
        };
        let world = &resolve.worlds[world];
        let main = world
            .exports
            .values()
            .find_map(|item| match item {
                wit_parser::WorldItem::Function(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .unwrap();
        let Some(wit_parser::Type::Id(result_id)) = main.result else {
            panic!("expected WIT result type")
        };
        let wit_parser::TypeDefKind::Result(result) = &resolve.types[result_id].kind else {
            panic!("expected WIT result")
        };
        let Some(wit_parser::Type::Id(error_id)) = result.err else {
            panic!("expected named Error record")
        };
        let wit_parser::TypeDefKind::Record(error) = &resolve.types[error_id].kind else {
            panic!("expected Error record")
        };
        assert_eq!(error.fields.len(), 1);
        assert_eq!(error.fields[0].name, "code");
        assert_eq!(error.fields[0].ty, wit_parser::Type::U32);
        let expected_ok = if source.contains("-> i8 !") {
            wit_parser::Type::S8
        } else if source.contains("-> i16 !") {
            wit_parser::Type::S16
        } else if source.contains("-> i32 !") {
            wit_parser::Type::S32
        } else if source.contains("-> i64 !") {
            wit_parser::Type::S64
        } else if source.contains("-> u8 !") {
            wit_parser::Type::U8
        } else if source.contains("-> u16 !") {
            wit_parser::Type::U16
        } else if source.contains("-> u32 !") {
            wit_parser::Type::U32
        } else if source.contains("-> u64 !") {
            wit_parser::Type::U64
        } else if source.contains("-> bool !") {
            wit_parser::Type::Bool
        } else if source.contains("-> f32 !") {
            wit_parser::Type::F32
        } else {
            wit_parser::Type::F64
        };
        assert_eq!(result.ok, Some(expected_ok));
        let exec = f.run(&["exec", "outcome.wasm"]);
        let core = f.run(&["run", "outcome-core.wasm"]);
        for output in [&source_run, &core, &exec] {
            assert!(output.status.success(), "{source}: {output:?}");
            assert_eq!(output.status.code(), Some(0), "{source}");
            assert_eq!(output.stdout, expected.as_bytes(), "{source}");
            assert!(output.stderr.is_empty(), "{source}: {output:?}");
        }
        assert_eq!(core.status.code(), source_run.status.code(), "{source}");
        assert_eq!(exec.status.code(), source_run.status.code(), "{source}");
        assert_eq!(core.stdout, source_run.stdout, "{source}");
        assert_eq!(exec.stdout, source_run.stdout, "{source}");
        assert_eq!(core.stderr, source_run.stderr, "{source}");
        assert_eq!(exec.stderr, source_run.stderr, "{source}");
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_optional_root_outcomes_match_source_and_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-optional-outcome'\nentry='main::main'\n",
    );
    for (source, expected) in [
        (
            include_str!("../fixtures/cli/components/optional_outcome/i32_some.mb"),
            "Result: Ok(Some(i32(42)))\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/i32_none.mb"),
            "Result: Ok(None)\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/i32_err.mb"),
            "Result: Err(Error, code=9)\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/bool_some.mb"),
            "Result: Ok(Some(bool(true)))\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/u8_some.mb"),
            "Result: Ok(Some(u8(255)))\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/i64_some.mb"),
            "Result: Ok(Some(i64(-9223372036854775808)))\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/u64_some.mb"),
            "Result: Ok(Some(u64(18446744073709551615)))\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/f64_some.mb"),
            "Result: Ok(Some(f64(2.5)))\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/f64_none.mb"),
            "Result: Ok(None)\n",
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/max_error_code.mb"),
            "Result: Err(Error, code=4294967295)\n",
        ),
    ] {
        f.write("src/main.mb", source);
        let source_run = f.run(&["run"]);
        assert!(source_run.status.success(), "{source}: {source_run:?}");
        for args in [
            &["build", "--output", "core.wasm"][..],
            &["build", "--component", "--output", "optional.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let bytes = fs::read(f.0.join("optional.wasm")).unwrap();
        let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
            wit_parser::decoding::decode(&bytes).unwrap()
        else {
            panic!("expected component")
        };
        let main = resolve.worlds[world]
            .exports
            .values()
            .find_map(|item| match item {
                wit_parser::WorldItem::Function(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .unwrap();
        let Some(wit_parser::Type::Id(result_id)) = main.result else {
            panic!("expected result")
        };
        let wit_parser::TypeDefKind::Result(result) = &resolve.types[result_id].kind else {
            panic!("expected result")
        };
        let Some(wit_parser::Type::Id(option_id)) = result.ok else {
            panic!("expected option")
        };
        assert!(matches!(
            resolve.types[option_id].kind,
            wit_parser::TypeDefKind::Option(_)
        ));
        let core = f.run(&["run", "core.wasm"]);
        let component = f.run(&["exec", "optional.wasm"]);
        assert!(core.status.success(), "{source}: {core:?}");
        assert!(component.status.success(), "{source}: {component:?}");
        assert!(source_run.stderr.is_empty());
        assert_eq!(component.stderr, core.stderr);
        assert_eq!(component.stdout, expected.as_bytes(), "{source}");
        assert_eq!(component.stdout, source_run.stdout, "{source}");
        assert_eq!(component.stdout, core.stdout, "{source}");
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_char_outcomes_match_source_and_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-char-outcome'\nentry='main::main'\n",
    );
    for (source, expected, optional) in [
        (
            include_str!("../fixtures/cli/components/outcome/char_ok_accented.mb"),
            "Result: Ok(char('é'))\n",
            false,
        ),
        (
            include_str!("../fixtures/cli/components/outcome/char_ok_astral.mb"),
            "Result: Ok(char('🦀'))\n",
            false,
        ),
        (
            include_str!("../fixtures/cli/components/outcome/char_err.mb"),
            "Result: Err(Error, code=7)\n",
            false,
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/char_some.mb"),
            "Result: Ok(Some(char('🦀')))\n",
            true,
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/char_none.mb"),
            "Result: Ok(None)\n",
            true,
        ),
        (
            include_str!("../fixtures/cli/components/optional_outcome/char_err.mb"),
            "Result: Err(Error, code=9)\n",
            true,
        ),
    ] {
        f.write("src/main.mb", source);
        let source_run = f.run(&["run"]);
        assert!(source_run.status.success(), "{source}: {source_run:?}");
        for args in [
            &["build", "--output", "core.wasm"][..],
            &["build", "--component", "--output", "component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let bytes = fs::read(f.0.join("component.wasm")).unwrap();
        let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
            wit_parser::decoding::decode(&bytes).unwrap()
        else {
            panic!("expected component")
        };
        let main = resolve.worlds[world]
            .exports
            .values()
            .find_map(|item| match item {
                wit_parser::WorldItem::Function(f) if f.name == "main" => Some(f),
                _ => None,
            })
            .unwrap();
        let Some(wit_parser::Type::Id(result_id)) = main.result else {
            panic!("expected result")
        };
        let wit_parser::TypeDefKind::Result(result) = &resolve.types[result_id].kind else {
            panic!("expected result")
        };
        let success = if optional {
            let Some(wit_parser::Type::Id(option_id)) = result.ok else {
                panic!("expected option")
            };
            let wit_parser::TypeDefKind::Option(success) = resolve.types[option_id].kind else {
                panic!("expected option")
            };
            success
        } else {
            result.ok.unwrap()
        };
        assert_eq!(success, wit_parser::Type::Char);
        let core = f.run(&["run", "core.wasm"]);
        let component = f.run(&["exec", "component.wasm"]);
        assert!(core.status.success(), "{source}: {core:?}");
        assert!(component.status.success(), "{source}: {component:?}");
        assert!(source_run.stderr.is_empty());
        assert_eq!(component.stderr, core.stderr);
        assert_eq!(component.stdout, expected.as_bytes(), "{source}");
        assert_eq!(component.stdout, source_run.stdout, "{source}");
        assert_eq!(component.stdout, core.stdout, "{source}");
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_root_outcome_checked_traps_match_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-outcome-trap'\nentry='main::main'\n",
    );
    for (source, message) in [
        (
            include_str!("../fixtures/cli/components/traps/outcome_assertion.mb"),
            "assertion failed",
        ),
        (
            include_str!("../fixtures/cli/components/traps/outcome_division_by_zero.mb"),
            "division by zero",
        ),
        (
            include_str!("../fixtures/cli/components/traps/outcome_array_bounds.mb"),
            "array index out of bounds",
        ),
    ] {
        f.write("src/main.mb", source);
        for args in [
            &["build", "--output", "core.wasm"][..],
            &["build", "--component", "--output", "component.wasm"][..],
        ] {
            let out = f.run(args);
            assert!(out.status.success(), "{source}: {out:?}");
        }
        let core = f.run(&["run", "core.wasm"]);
        let component = f.run(&["exec", "component.wasm"]);
        assert!(!core.status.success());
        assert_eq!(component.stderr, core.stderr, "{source}");
        assert!(String::from_utf8_lossy(&component.stderr).contains(message));
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_root_outcome_reuses_instance_and_rejects_duplicate_metadata() {
    use wasmtime::component::Val;
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-outcome-reuse'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/outcome/i32_err.mb"),
    );
    let build = f.run(&["build", "--component", "--output", "outcome.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("outcome.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let linker = wasmtime::component::Linker::new(&engine);
    let instance = linker.instantiate(&mut store, &component).unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..1024 {
        let mut values = [Val::Bool(false)];
        main.call(&mut store, &[], &mut values).unwrap();
        let Val::Result(Err(Some(error))) = &values[0] else {
            panic!("expected Err: {:?}", values)
        };
        let Val::Record(fields) = error.as_ref() else {
            panic!("expected error record")
        };
        assert!(matches!(fields.as_slice(), [(name, Val::U32(9))] if name == "code"));
        main.post_return(&mut store).unwrap();
    }
    let duplicate = memobits_runtime::with_custom_section(
        &bytes,
        "memobits.component.outcome",
        b"root-error-v1",
    );
    fs::write(f.0.join("duplicate.wasm"), duplicate).unwrap();
    let output = f.run(&["exec", "duplicate.wasm"]);
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("duplicate component outcome metadata")
    );
}

#[test]
fn component_standalone_option_rejects_unsupported_types_without_replacing_output() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-option-gates'\nentry='main::main'\n",
    );
    for source in [
        include_str!("../fixtures/cli/components/gates/nominal_option.mb"),
        include_str!("../fixtures/cli/components/gates/nominal_option_outcome.mb"),
        include_str!("../fixtures/cli/components/gates/nested_i64_option.mb"),
        include_str!("../fixtures/cli/components/gates/triple_nested_option.mb"),
        include_str!("../fixtures/cli/components/gates/array_option.mb"),
    ] {
        f.write("src/main.mb", source);
        f.write("component.wasm", "preserve this artifact");
        let result = f.run(&["build", "--component", "--output", "component.wasm"]);
        assert!(!result.status.success(), "{source}: {result:?}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(stderr.contains("LE900"), "{source}: {stderr}");
        assert!(
            stderr.replace('\\', "/").contains("src/main.mb:1:"),
            "{source}: {stderr}"
        );
        assert_eq!(
            fs::read(f.0.join("component.wasm")).unwrap(),
            b"preserve this artifact"
        );
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_standalone_option_reuses_result_cell_on_one_instance() {
    use wasmtime::component::Val;
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-option-reuse'\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/option/i32_some.mb"),
    );
    let build = f.run(&["build", "--component", "--output", "option.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("option.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let linker = wasmtime::component::Linker::new(&engine);
    let instance = linker.instantiate(&mut store, &component).unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..1024 {
        let mut values = [Val::Bool(false)];
        main.call(&mut store, &[], &mut values).unwrap();
        assert!(
            matches!(&values[0], Val::Option(Some(value)) if matches!(value.as_ref(), Val::S32(42))),
            "{values:?}"
        );
        main.post_return(&mut store).unwrap();
    }
}
