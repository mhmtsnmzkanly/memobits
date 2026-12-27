use super::{err, Fixture};
use std::fs;

#[cfg(feature = "wasmtime")]
#[test]
fn scalar_application_components_validate_and_execute() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-scalar'\n[host.cli]\nentry='main::main'\n",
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
        let build = f.run(&["build", "--output", "component.wasm"]);
        assert!(build.status.success(), "{source}: {build:?}");
        let bytes = fs::read(f.0.join("component.wasm")).unwrap();
        wasmparser::Validator::new().validate_all(&bytes).unwrap();
        let second_build = f.run(&["build", "--output", "component-again.wasm"]);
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
        let component = f.run(&["run", "component.wasm"]);
        assert!(component.status.success(), "{source}: {component:?}");
        assert_eq!(component.stdout, expected.as_bytes(), "{source}");
        assert!(component.stderr.is_empty());
        let core_build = f.run(&["build", "--core", "--output", "core.wasm"]);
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
        "[package]\nname='component-gates'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("component.wasm", "preserve this artifact");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/gates/derived_error.mb"),
    );
    let result = f.run(&["build", "--output", "component.wasm"]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr)
        .contains("Error types and all their fields must be public"));
    assert!(String::from_utf8_lossy(&result.stderr)
        .replace('\\', "/")
        .contains("src/main.mb:1:"));
    assert_eq!(
        fs::read(f.0.join("component.wasm")).unwrap(),
        b"preserve this artifact"
    );
    let result = f.run(&["build", "--core", "--tests"]);
    assert!(!result.status.success());
    assert!(String::from_utf8_lossy(&result.stderr).contains("cannot be combined with --tests"));
}

#[test]
fn component_host_import_uses_wit_and_requires_the_manifest_capability() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='component-host'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/host/write_i32.mb"),
    );
    let output = f.run(&["build", "--output", "component.wasm"]);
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
        let missing = f.run(&["run", "component.wasm"]);
        assert!(!missing.status.success());
        assert!(missing.stdout.is_empty());
        assert!(String::from_utf8_lossy(&missing.stderr).contains("--allow console"));
        let exec = f.run(&[
            "run",
            "--engine",
            "wasmtime",
            "component.wasm",
            "--allow",
            "console",
        ]);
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
        "[package]\nname='component-metadata-mismatch'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/scalar/answer.mb"),
    );
    let build = f.run(&["build", "--output", "component.wasm"]);
    assert!(build.status.success(), "{build:?}");

    let bytes = fs::read(f.0.join("component.wasm")).unwrap();
    let corrupted = memobits_runtime::with_custom_section(
        &bytes,
        "memobits.component.outcome",
        b"root-option-v1",
    );
    fs::write(f.0.join("mismatched.wasm"), corrupted).unwrap();
    let run = f.run(&["run", "--engine", "wasmtime", "mismatched.wasm"]);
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
        "[package]\nname='component-failures'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/traps/assertion.mb"),
    );
    let build = f.run(&["build", "--output", "component.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let missing = f.run(&[
        "run",
        "--engine",
        "wasmtime",
        "component.wasm",
        "--entry",
        "missing",
    ]);
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("missing function export"));
    let trap = f.run(&["run", "component.wasm"]);
    assert!(!trap.status.success());
    assert!(
        String::from_utf8_lossy(&trap.stderr).contains("assertion failed"),
        "{trap:?}"
    );
    let build_core = f.run(&["build", "--core", "--output", "core.wasm"]);
    assert!(build_core.status.success());
    let core_trap = f.run(&["run", "core.wasm"]);
    assert_eq!(trap.status.code(), core_trap.status.code());
    assert_eq!(trap.stderr, core_trap.stderr);
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/traps/fuel_exhaustion.mb"),
    );
    let build = f.run(&["build", "--output", "loop.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let fuel = f.run(&["run", "--engine", "wasmtime", "loop.wasm", "--fuel", "100"]);
    assert!(!fuel.status.success());
    assert!(String::from_utf8_lossy(&fuel.stderr).contains("fuel exhausted"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_checked_traps_and_stack_overflow_match_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-traps'\n[host.cli]\nentry='main::main'\nstack_size=65536\n",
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
            &["build", "--core", "--output", "core.wasm"][..],
            &["build", "--output", "component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let core = f.run(&["run", "core.wasm"]);
        let component = f.run(&["run", "component.wasm"]);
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
        "[package]\nname='component-no-engine'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/scalar/answer.mb"),
    );
    let build = f.run(&["build", "--output", "component.wasm"]);
    assert!(build.status.success(), "{build:?}");
    wasmparser::Validator::new()
        .validate_all(&fs::read(f.0.join("component.wasm")).unwrap())
        .unwrap();
    let exec = f.run(&["run", "component.wasm"]);
    assert!(!exec.status.success());
    assert!(String::from_utf8_lossy(&exec.stderr).contains("without the wasmtime feature"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn scalar_library_component_exports_selected_functions_with_wit_names() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='component-lib'\n[exports]\naddNumbers='math::add'\nthe_answer='math::answer'\n");
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/scalar_exports.mb"),
    );
    let build = f.run(&["build", "--lib", "--output", "library.wasm"]);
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
    let exec = f.run(&[
        "run",
        "--engine",
        "wasmtime",
        "library.wasm",
        "--entry",
        "the-answer",
    ]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Result: i32(42)\n");
    assert!(exec.stderr.is_empty());
    let rejected = f.run(&[
        "run",
        "--engine",
        "wasmtime",
        "library.wasm",
        "--entry",
        "add-numbers",
    ]);
    assert!(!rejected.status.success());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("takes parameters"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_string_component_uses_canonical_abi_and_cleans_results_after_repeated_calls() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-strings'\n[exports]\nroundTrip='text::round_trip'\nwelcome='text::welcome'\nlengthPlus='text::length_plus'\n",
    );
    f.write(
        "src/text.mb",
        "pub fn round_trip(input_value: string) -> string { input_value } pub fn welcome() -> string { \"hello, 世界 👋\" } pub fn length_plus(input_value: string, extra_bytes: u32) -> u32 { input_value.len() + extra_bytes }",
    );
    let build = f.run(&["build", "--lib", "--output", "strings.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("strings.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(wit, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component")
    };
    let world = &wit.worlds[world];
    let round_trip = world
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "round-trip" => {
                Some(function)
            }
            _ => None,
        })
        .expect("round-trip export");
    assert_eq!(
        round_trip.params,
        [("input-value".to_owned(), wit_parser::Type::String)]
    );
    assert_eq!(round_trip.result, Some(wit_parser::Type::String));

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let round_trip = instance
        .get_typed_func::<(String,), (String,)>(&mut store, "round-trip")
        .unwrap();
    let welcome = instance
        .get_typed_func::<(), (String,)>(&mut store, "welcome")
        .unwrap();
    let length_plus = instance
        .get_typed_func::<(String, u32), (u32,)>(&mut store, "length-plus")
        .unwrap();
    for value in [
        String::new(),
        "café".to_owned(),
        "hello, 世界 👋".to_owned(),
    ] {
        assert_eq!(
            round_trip.call(&mut store, (value.clone(),)).unwrap(),
            (value,)
        );
        round_trip.post_return(&mut store).unwrap();
        assert_eq!(
            welcome.call(&mut store, ()).unwrap(),
            ("hello, 世界 👋".to_owned(),)
        );
        welcome.post_return(&mut store).unwrap();
        assert_eq!(
            length_plus.call(&mut store, ("é".to_owned(), 2)).unwrap(),
            (4,)
        );
        length_plus.post_return(&mut store).unwrap();
    }
    let limits = wasmtime::StoreLimitsBuilder::new()
        .memory_size(17 * 65_536)
        .build();
    let mut limited_store = wasmtime::Store::new(&engine, limits);
    limited_store.limiter(|limits| limits);
    let limited_instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut limited_store, &component)
        .unwrap();
    let limited_round_trip = limited_instance
        .get_typed_func::<(String,), (String,)>(&mut limited_store, "round-trip")
        .unwrap();
    assert!(limited_round_trip
        .call(&mut limited_store, ("x".repeat(1024 * 1024),))
        .is_err());
    let exec = f.run(&[
        "run",
        "--engine",
        "wasmtime",
        "strings.wasm",
        "--entry",
        "welcome",
    ]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(
        exec.stdout,
        "Result: String(\"hello, 世界 👋\")\n".as_bytes()
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_copies_borrowed_string_results_into_owned_wit_options() {
    let f = Fixture::new("memobits-cli-borrowed-wit-string");
    f.write(
        "project.toml",
        "[package]\nname='borrowed-wit-string'\n[exports]\nprefix='text::prefix'\n",
    );
    f.write(
        "src/text.mb",
        "pub fn prefix(text: borrow string, end: u32) -> (borrow string)? from text { text.view(0, end) }",
    );
    let build = f.run(&["build", "--lib", "--output", "borrowed.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("borrowed.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let prefix = instance
        .get_typed_func::<(String, u32), (Option<String>,)>(&mut store, "prefix")
        .unwrap();
    for _ in 0..100 {
        assert_eq!(
            prefix
                .call(&mut store, ("hello, 世界".to_owned(), 2))
                .unwrap(),
            (Some("he".to_owned()),)
        );
        prefix.post_return(&mut store).unwrap();
        assert_eq!(
            prefix.call(&mut store, ("éclair".to_owned(), 2)).unwrap(),
            (Some("é".to_owned()),)
        );
        prefix.post_return(&mut store).unwrap();
        assert_eq!(
            prefix.call(&mut store, ("éclair".to_owned(), 1)).unwrap(),
            (None,)
        );
        prefix.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_copies_nested_borrowed_string_results_into_wit_option_chains() {
    let f = Fixture::new("memobits-cli-nested-borrowed-wit-string");
    f.write(
        "project.toml",
        "[package]\nname='nested-borrowed-wit-string'\n[exports]\nprefix='text::nested'\n",
    );
    f.write(
        "src/text.mb",
        "pub fn nested(text: borrow string, end: u32, include: bool) -> ((borrow string)?)? from text { if include { Some(text.view(0, end)) } else { None } }",
    );
    let build = f.run(&["build", "--lib", "--output", "nested.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("nested.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let nested = instance
        .get_typed_func::<(String, u32, bool), (Option<Option<String>>,)>(&mut store, "prefix")
        .unwrap();
    for _ in 0..128 {
        assert_eq!(
            nested
                .call(&mut store, ("hello, 世界".to_owned(), 2, true))
                .unwrap(),
            (Some(Some("he".to_owned())),)
        );
        nested.post_return(&mut store).unwrap();
        assert_eq!(
            nested
                .call(&mut store, ("hello".to_owned(), 0, true))
                .unwrap(),
            (Some(Some(String::new())),)
        );
        nested.post_return(&mut store).unwrap();
        assert_eq!(
            nested
                .call(&mut store, ("hello".to_owned(), 99, true))
                .unwrap(),
            (Some(None),)
        );
        nested.post_return(&mut store).unwrap();
        assert_eq!(
            nested
                .call(&mut store, ("hello".to_owned(), 0, false))
                .unwrap(),
            (None,)
        );
        nested.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn application_string_component_exec_returns_utf8() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-string-app'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "pub fn main() -> string { \"hello, 世界 👋\" }",
    );
    let build = f.run(&["build", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let run = f.run(&["run", "--engine", "wasmtime", "app.wasm"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(
        run.stdout,
        "Result: String(\"hello, 世界 👋\")\n".as_bytes()
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn csv_example_scans_host_supplied_text_through_wit_string() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='csv-host-input'\n[host.cli]\nentry='main::main'\n[exports]\ncountFields='main::count_fields_for_host'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../../../../examples/apps/csv/src/main.mb"),
    );
    let build = f.run(&["build", "--lib", "--output", "csv.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("csv.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let count = instance
        .get_typed_func::<(String,), (i32,)>(&mut store, "count-fields")
        .unwrap();
    for (input, expected) in [
        ("name,city\r\nAda,\"York, NY\"\r\n", 4),
        ("é,東京\n", 2),
        ("a,", 2),
        ("\"unterminated", -1),
    ] {
        let actual = count
            .call(&mut store, (input.to_owned(),))
            .unwrap_or_else(|error| panic!("CSV input {input:?} trapped: {error}"));
        assert_eq!(actual, (expected,));
        count.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_owned_primitive_lists() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-list'\n[host.cli]\nentry='main::main'\nallocator='growable'\n[exports]\nroundTrip='main::round_trip'\nwideValues='main::wide_values'\nshortValues='main::short_values'\nflags='main::flags'\nsumValues='main::sum_values'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn round_trip(values: List<u32>) -> List<u32> { values } pub fn wide_values(values: List<i64>) -> List<i64> { values } pub fn short_values(values: List<i16>) -> List<i16> { values } pub fn flags(values: List<bool>) -> List<bool> { values } pub fn sum_values(values: List<i32>, bias: i32) -> i32 { var total := bias; loop value in values { total += value; } total } fn main() -> List<u32> { var values: List<u32> = []; values.push(7); values.push(8); values }",
    );
    let build = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("list.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();

    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component")
    };
    let world = &resolve.worlds[world];
    let function = world
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "round-trip" => {
                Some(function)
            }
            _ => None,
        })
        .expect("round-trip export");
    assert_eq!(function.params.len(), 1);
    assert!(matches!(function.params[0].1, wit_parser::Type::Id(_)));
    assert!(matches!(function.result, Some(wit_parser::Type::Id(_))));

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let round_trip = instance
        .get_typed_func::<(Vec<u32>,), (Vec<u32>,)>(&mut store, "round-trip")
        .unwrap();
    let wide_values = instance
        .get_typed_func::<(Vec<i64>,), (Vec<i64>,)>(&mut store, "wide-values")
        .unwrap();
    let short_values = instance
        .get_typed_func::<(Vec<i16>,), (Vec<i16>,)>(&mut store, "short-values")
        .unwrap();
    let flags = instance
        .get_typed_func::<(Vec<bool>,), (Vec<bool>,)>(&mut store, "flags")
        .unwrap();
    let sum_values = instance
        .get_typed_func::<(Vec<i32>, i32), (i32,)>(&mut store, "sum-values")
        .unwrap();
    for _ in 0..100 {
        for values in [Vec::new(), vec![0, 1, u32::MAX], vec![42; 100]] {
            let returned = round_trip.call(&mut store, (values.clone(),)).unwrap();
            assert_eq!(returned, (values,));
            round_trip.post_return(&mut store).unwrap();
        }
        let values = vec![i64::MIN, -1, 0, i64::MAX];
        assert_eq!(
            wide_values.call(&mut store, (values.clone(),)).unwrap(),
            (values,)
        );
        wide_values.post_return(&mut store).unwrap();
        let values = vec![i16::MIN, -1, 0, i16::MAX];
        assert_eq!(
            short_values.call(&mut store, (values.clone(),)).unwrap(),
            (values,)
        );
        short_values.post_return(&mut store).unwrap();
        let values = vec![true, false, true];
        assert_eq!(
            flags.call(&mut store, (values.clone(),)).unwrap(),
            (values,)
        );
        flags.post_return(&mut store).unwrap();
        assert_eq!(
            sum_values.call(&mut store, (vec![1, 2, 3], 4)).unwrap(),
            (10,)
        );
        sum_values.post_return(&mut store).unwrap();
    }

    let app_build = f.run(&["build", "--output", "app-list.wasm"]);
    assert!(app_build.status.success(), "{app_build:?}");
    let app_bytes = fs::read(f.0.join("app-list.wasm")).unwrap();
    let app_component = wasmtime::component::Component::new(&engine, &app_bytes).unwrap();
    let app_instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &app_component)
        .unwrap();
    let main = app_instance
        .get_typed_func::<(), (Vec<u32>,)>(&mut store, "main")
        .unwrap();
    assert_eq!(main.call(&mut store, ()).unwrap(), (vec![7, 8],));
    main.post_return(&mut store).unwrap();
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_fixed_arrays_with_their_length() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-fixed-array'\n[host.cli]\nallocator='growable'\n[exports]\nroundTrip='main::round_trip'\nroundTripNested='main::round_trip_nested'\nroundTripStrings='main::round_trip_strings'\nroundTripLists='main::round_trip_lists'\nroundTripPoints='main::round_trip_points'\nroundTripStates='main::round_trip_states'\nroundTripSignals='main::round_trip_signals'\nroundTripNotices='main::round_trip_notices'\nroundTripListNotices='main::round_trip_list_notices'\nroundTripNestedNotices='main::round_trip_nested_notices'\nroundTripPackets='main::round_trip_packets'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub type Point { pub label: string, pub x: i32, pub y: i64 } pub type Payload { pub label: string, pub count: u32, pub values: List<u32> } pub type Packet [Empty, Data(Payload)] pub type State [Idle, Busy, Done] pub type Signal [Off, On(i8), Wide(u32)] pub type Notice [None, Text(string)] pub type ListNotice [Empty, Values(List<u32>)] pub type NestedNotice [Empty, Rows(List<List<string>>)] pub fn round_trip(values: array<i32, 3>) -> array<i32, 3> { values } pub fn round_trip_nested(values: array<array<u16, 2>, 2>) -> array<array<u16, 2>, 2> { values } pub fn round_trip_strings(values: array<string, 2>) -> array<string, 2> { values } pub fn round_trip_lists(values: array<List<u32>, 2>) -> array<List<u32>, 2> { values } pub fn round_trip_points(values: array<Point, 2>) -> array<Point, 2> { values } pub fn round_trip_states(values: array<State, 3>) -> array<State, 3> { values } pub fn round_trip_signals(values: array<Signal, 3>) -> array<Signal, 3> { values } pub fn round_trip_notices(values: array<Notice, 3>) -> array<Notice, 3> { values } pub fn round_trip_list_notices(values: array<ListNotice, 2>) -> array<ListNotice, 2> { values } pub fn round_trip_nested_notices(values: array<NestedNotice, 2>) -> array<NestedNotice, 2> { values } pub fn round_trip_packets(values: array<Packet, 2>) -> array<Packet, 2> { values }",
    );
    let build = f.run(&["build", "--lib", "--output", "array.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("array.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component")
    };
    let world = &resolve.worlds[world];
    let function = world
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "round-trip" => {
                Some(function)
            }
            _ => None,
        })
        .expect("fixed-array export");
    let wit_parser::Type::Id(array_type) = function.params[0].1 else {
        panic!("expected tuple WIT type for fixed array")
    };
    assert!(matches!(
        &resolve.types[array_type].kind,
        wit_parser::TypeDefKind::Tuple(tuple) if tuple.types.len() == 3
    ));
    let Some(wit_parser::Type::Id(result_type)) = function.result else {
        panic!("expected tuple WIT result for fixed array")
    };
    assert!(matches!(
        &resolve.types[result_type].kind,
        wit_parser::TypeDefKind::Tuple(tuple) if tuple.types.len() == 3
    ));
    let nested_function = world
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "round-trip-nested" => {
                Some(function)
            }
            _ => None,
        })
        .expect("nested fixed-array export");
    let wit_parser::Type::Id(outer_type) = nested_function.params[0].1 else {
        panic!("expected outer tuple WIT type for nested fixed array")
    };
    let wit_parser::TypeDefKind::Tuple(outer_tuple) = &resolve.types[outer_type].kind else {
        panic!("expected an outer tuple WIT type")
    };
    assert_eq!(outer_tuple.types.len(), 2);
    assert!(outer_tuple.types.iter().all(|ty| matches!(
        ty,
        wit_parser::Type::Id(id)
            if matches!(&resolve.types[*id].kind, wit_parser::TypeDefKind::Tuple(tuple) if tuple.types.len() == 2)
    )));

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let round_trip = instance.get_func(&mut store, "round-trip").unwrap();
    let round_trip_nested = instance.get_func(&mut store, "round-trip-nested").unwrap();
    for values in [[i32::MIN, 0, i32::MAX], [7, -9, 42]]
        .into_iter()
        .cycle()
        .take(40)
    {
        let input = Val::Tuple(values.into_iter().map(Val::S32).collect());
        let mut output = [Val::Bool(false)];
        round_trip
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        assert!(matches!(&output[0], Val::Tuple(items)
            if items.len() == 3
                && items.iter().zip(values).all(|(item, expected)| matches!(item, Val::S32(actual) if *actual == expected))));
        round_trip.post_return(&mut store).unwrap();
    }
    let input = Val::Tuple(vec![
        Val::Tuple(vec![Val::U16(1), Val::U16(2)]),
        Val::Tuple(vec![Val::U16(u16::MAX), Val::U16(0)]),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_nested
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        assert!(matches!(&output[0], Val::Tuple(rows)
            if matches!(rows.as_slice(), [Val::Tuple(first), Val::Tuple(second)]
                if matches!(first.as_slice(), [Val::U16(1), Val::U16(2)])
                    && matches!(second.as_slice(), [Val::U16(u16::MAX), Val::U16(0)]))));
        round_trip_nested.post_return(&mut store).unwrap();
    }
    let round_trip_strings = instance.get_func(&mut store, "round-trip-strings").unwrap();
    for values in [
        [String::new(), "Zoë 東京 🌍".to_owned()],
        ["repeat 🧪".to_owned(), "".to_owned()],
    ]
    .into_iter()
    .cycle()
    .take(40)
    {
        let input = Val::Tuple(values.iter().cloned().map(Val::String).collect());
        let mut output = [Val::Bool(false)];
        round_trip_strings
            .call(&mut store, &[input], &mut output)
            .unwrap();
        assert!(matches!(&output[0], Val::Tuple(items)
            if matches!(items.as_slice(), [Val::String(first), Val::String(second)]
                if first == &values[0] && second == &values[1])));
        round_trip_strings.post_return(&mut store).unwrap();
    }
    let round_trip_lists = instance.get_func(&mut store, "round-trip-lists").unwrap();
    let input = Val::Tuple(vec![
        Val::List(vec![Val::U32(1), Val::U32(u32::MAX)]),
        Val::List(Vec::new()),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_lists
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        assert!(matches!(&output[0], Val::Tuple(items)
            if matches!(items.as_slice(), [Val::List(first), Val::List(second)]
                if matches!(first.as_slice(), [Val::U32(1), Val::U32(u32::MAX)]) && second.is_empty())));
        round_trip_lists.post_return(&mut store).unwrap();
    }
    let round_trip_points = instance.get_func(&mut store, "round-trip-points").unwrap();
    let input = Val::Tuple(vec![
        Val::Record(vec![
            ("label".into(), Val::String("first 🌍".into())),
            ("x".into(), Val::S32(-7)),
            ("y".into(), Val::S64(i64::MIN)),
        ]),
        Val::Record(vec![
            ("label".into(), Val::String("second".into())),
            ("x".into(), Val::S32(42)),
            ("y".into(), Val::S64(i64::MAX)),
        ]),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_points
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        assert!(matches!(&output[0], Val::Tuple(points)
            if matches!(points.as_slice(), [Val::Record(first), Val::Record(second)]
                if matches!(first.as_slice(), [(l1, Val::String(label1)), (x1, Val::S32(-7)), (y1, Val::S64(i64::MIN))] if l1 == "label" && label1 == "first 🌍" && x1 == "x" && y1 == "y")
                    && matches!(second.as_slice(), [(l2, Val::String(label2)), (x2, Val::S32(42)), (y2, Val::S64(i64::MAX))] if l2 == "label" && label2 == "second" && x2 == "x" && y2 == "y"))));
        round_trip_points.post_return(&mut store).unwrap();
    }
    let round_trip_states = instance.get_func(&mut store, "round-trip-states").unwrap();
    let input = Val::Tuple(vec![
        Val::Enum("idle".into()),
        Val::Enum("busy".into()),
        Val::Enum("done".into()),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_states
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        assert!(
            matches!(&output[0], Val::Tuple(states)
            if matches!(states.as_slice(), [Val::Enum(idle), Val::Enum(busy), Val::Enum(done)]
                if idle == "idle" && busy == "busy" && done == "done")),
            "{output:?}"
        );
        round_trip_states.post_return(&mut store).unwrap();
    }
    let round_trip_signals = instance.get_func(&mut store, "round-trip-signals").unwrap();
    let input = Val::Tuple(vec![
        Val::Variant("off".into(), None),
        Val::Variant("on".into(), Some(Box::new(Val::S8(-123)))),
        Val::Variant("wide".into(), Some(Box::new(Val::U32(u32::MAX)))),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_signals
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        assert!(matches!(&output[0], Val::Tuple(items)
            if matches!(items.as_slice(), [Val::Variant(off, None), Val::Variant(on, Some(small)), Val::Variant(wide, Some(large))]
                if off == "off" && on == "on" && wide == "wide"
                    && matches!(small.as_ref(), Val::S8(-123))
                    && matches!(large.as_ref(), Val::U32(u32::MAX)))));
        round_trip_signals.post_return(&mut store).unwrap();
    }
    let round_trip_notices = instance.get_func(&mut store, "round-trip-notices").unwrap();
    let input = Val::Tuple(vec![
        Val::Variant("none".into(), None),
        Val::Variant(
            "text".into(),
            Some(Box::new(Val::String("hello 🌍".into()))),
        ),
        Val::Variant("text".into(), Some(Box::new(Val::String(String::new())))),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_notices
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        assert!(
            matches!(&output[0], Val::Tuple(items)
            if matches!(items.as_slice(), [Val::Variant(none, None), Val::Variant(text, Some(first)), Val::Variant(empty, Some(last))]
                if none == "none" && text == "text" && empty == "text"
                    && matches!(first.as_ref(), Val::String(value) if value == "hello 🌍")
                    && matches!(last.as_ref(), Val::String(value) if value.is_empty()))),
            "{output:?}"
        );
        round_trip_notices.post_return(&mut store).unwrap();
    }
    let round_trip_list_notices = instance
        .get_func(&mut store, "round-trip-list-notices")
        .unwrap();
    let input = Val::Tuple(vec![
        Val::Variant("empty".into(), None),
        Val::Variant(
            "values".into(),
            Some(Box::new(Val::List(vec![Val::U32(1), Val::U32(u32::MAX)]))),
        ),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_list_notices
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        let Val::Tuple(items) = &output[0] else {
            panic!("expected tuple output: {output:?}");
        };
        assert_eq!(items.len(), 2, "{output:?}");
        let Val::Variant(empty, None) = &items[0] else {
            panic!("expected empty variant: {output:?}");
        };
        assert_eq!(empty, "empty");
        let Val::Variant(values, Some(list)) = &items[1] else {
            panic!("expected values variant: {output:?}");
        };
        assert_eq!(values, "values");
        let Val::List(values) = list.as_ref() else {
            panic!("expected List payload: {output:?}");
        };
        assert!(matches!(
            values.as_slice(),
            [Val::U32(1), Val::U32(u32::MAX)]
        ));
        round_trip_list_notices.post_return(&mut store).unwrap();
    }
    let round_trip_nested_notices = instance
        .get_func(&mut store, "round-trip-nested-notices")
        .unwrap();
    let input = Val::Tuple(vec![
        Val::Variant("empty".into(), None),
        Val::Variant(
            "rows".into(),
            Some(Box::new(Val::List(vec![
                Val::List(vec![
                    Val::String("hello 🌍".into()),
                    Val::String(String::new()),
                ]),
                Val::List(Vec::new()),
            ]))),
        ),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_nested_notices
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        let Val::Tuple(items) = &output[0] else {
            panic!("expected tuple output: {output:?}");
        };
        assert_eq!(items.len(), 2, "{output:?}");
        let Val::Variant(empty, None) = &items[0] else {
            panic!("expected empty variant: {output:?}");
        };
        assert_eq!(empty, "empty");
        let Val::Variant(rows, Some(value)) = &items[1] else {
            panic!("expected rows variant: {output:?}");
        };
        assert_eq!(rows, "rows");
        let Val::List(outer) = value.as_ref() else {
            panic!("expected outer List payload: {output:?}");
        };
        let [Val::List(first), Val::List(second)] = outer.as_slice() else {
            panic!("expected two inner Lists: {output:?}");
        };
        assert!(
            matches!(first.as_slice(), [Val::String(text), Val::String(blank)] if text == "hello 🌍" && blank.is_empty())
        );
        assert!(second.is_empty());
        round_trip_nested_notices.post_return(&mut store).unwrap();
    }
    let round_trip_packets = instance.get_func(&mut store, "round-trip-packets").unwrap();
    let input = Val::Tuple(vec![
        Val::Variant("empty".into(), None),
        Val::Variant(
            "data".into(),
            Some(Box::new(Val::Record(vec![
                ("label".into(), Val::String("payload 🌍".into())),
                ("count".into(), Val::U32(u32::MAX)),
                ("values".into(), Val::List(vec![Val::U32(5), Val::U32(8)])),
            ]))),
        ),
    ]);
    for _ in 0..40 {
        let mut output = [Val::Bool(false)];
        round_trip_packets
            .call(&mut store, std::slice::from_ref(&input), &mut output)
            .unwrap();
        let Val::Tuple(items) = &output[0] else {
            panic!("expected tuple output: {output:?}");
        };
        assert_eq!(items.len(), 2, "{output:?}");
        assert!(matches!(&items[0], Val::Variant(name, None) if name == "empty"));
        let Val::Variant(name, Some(payload)) = &items[1] else {
            panic!("expected data variant: {output:?}");
        };
        assert_eq!(name, "data");
        let Val::Record(fields) = payload.as_ref() else {
            panic!("expected record payload: {output:?}");
        };
        assert!(
            matches!(fields.as_slice(), [
            (label, Val::String(text)),
            (count, Val::U32(u32::MAX)),
            (values, Val::List(items))
        ] if label == "label" && text == "payload 🌍" && count == "count" && values == "values"
            && matches!(items.as_slice(), [Val::U32(5), Val::U32(8)])),
            "{output:?}"
        );
        round_trip_packets.post_return(&mut store).unwrap();
    }

    f.write(
        "project.toml",
        "[package]\nname='component-array-app'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn main() -> array<i32, 3> { [-2147483648, 0, 2147483647] }",
    );
    let app_build = f.run(&["build", "--output", "array-app.wasm"]);
    assert!(app_build.status.success(), "{app_build:?}");
    let app_bytes = fs::read(f.0.join("array-app.wasm")).unwrap();
    let app_component = wasmtime::component::Component::new(&engine, &app_bytes).unwrap();
    let app_instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &app_component)
        .unwrap();
    let main = app_instance.get_func(&mut store, "main").unwrap();
    let mut output = [Val::Bool(false)];
    main.call(&mut store, &[], &mut output).unwrap();
    assert!(matches!(&output[0], Val::Tuple(items)
        if matches!(items.as_slice(), [Val::S32(-2147483648), Val::S32(0), Val::S32(2147483647)])));
    main.post_return(&mut store).unwrap();
}

#[test]
fn component_fixed_arrays_reject_zero_length_arrays() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-owned-array'\n[exports]\nroundTrip='main::round_trip'\n",
    );
    f.write(
        "src/main.mb",
        "pub fn round_trip(values: array<u32, 0>) -> i32 { 0 }",
    );
    let build = f.run(&["build", "--lib", "--output", "array.wasm"]);
    assert!(!build.status.success(), "{build:?}");
    assert!(String::from_utf8_lossy(&build.stderr).contains(
        "Component fixed arrays currently support non-empty primitive, String, supported List, unit, primitive-, String-, supported List- or supported record-payload enum, supported record, and nested fixed array elements"
    ));
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_three_nested_string_lists_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-list-string-depth-three'\n[exports]\nroundTrip='main::round_trip'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn round_trip(values: List<List<List<string>>>) -> List<List<List<string>>> { values }",
    );
    let build = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("list.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let round_trip = instance.get_func(&mut store, "round-trip").unwrap();
    let cases = [
        Vec::new(),
        vec![Vec::new()],
        vec![vec![Vec::new(), vec![String::new(), "é東京 🌍".into()]]],
        vec![
            vec![vec!["alpha".into(), "".into()], Vec::new()],
            vec![vec!["βeta".into()]],
        ],
    ];
    for (case_index, values) in cases.into_iter().cycle().take(100).enumerate() {
        let input = Val::List(
            values
                .iter()
                .map(|middle| {
                    Val::List(
                        middle
                            .iter()
                            .map(|inner| {
                                Val::List(inner.iter().cloned().map(Val::String).collect())
                            })
                            .collect(),
                    )
                })
                .collect(),
        );
        let expected = input.clone();
        let mut output = [Val::Bool(false)];
        round_trip
            .call(&mut store, &[input], &mut output)
            .unwrap_or_else(|error| panic!("case {case_index}: {error:?}"));
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        round_trip.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_four_nested_lists_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-list-depth-four'\n[exports]\nroundPrimitive='main::round_primitive'\nroundString='main::round_string'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn round_primitive(values: List<List<List<List<u32>>>>) -> List<List<List<List<u32>>>> { values } pub fn round_string(values: List<List<List<List<string>>>>) -> List<List<List<List<string>>>> { values }",
    );
    let build = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("list.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let primitive = instance.get_func(&mut store, "round-primitive").unwrap();
    let string = instance.get_func(&mut store, "round-string").unwrap();
    let primitive_cases = [
        Vec::new(),
        vec![Vec::new()],
        vec![vec![Vec::new()]],
        vec![vec![vec![Vec::new(), vec![0, 1, u32::MAX]]]],
        vec![vec![vec![vec![10, 20], vec![]], vec![vec![30]]]],
        vec![vec![(0..17)
            .map(|outer| {
                (0..outer)
                    .map(|inner| outer * 100 + inner)
                    .collect::<Vec<u32>>()
            })
            .collect::<Vec<Vec<u32>>>()]],
    ];
    for (case_index, values) in primitive_cases.into_iter().cycle().take(40).enumerate() {
        let input = Val::List(
            values
                .iter()
                .map(|outer| {
                    Val::List(
                        outer
                            .iter()
                            .map(|middle| {
                                Val::List(
                                    middle
                                        .iter()
                                        .map(|inner| {
                                            Val::List(inner.iter().copied().map(Val::U32).collect())
                                        })
                                        .collect(),
                                )
                            })
                            .collect(),
                    )
                })
                .collect(),
        );
        let expected = input.clone();
        let mut output = [Val::Bool(false)];
        primitive
            .call(&mut store, &[input], &mut output)
            .unwrap_or_else(|error| panic!("primitive case {case_index}: {error:?}"));
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        primitive.post_return(&mut store).unwrap();
    }
    let string_cases = [
        Vec::new(),
        vec![Vec::new()],
        vec![vec![Vec::new()]],
        vec![vec![vec![
            Vec::new(),
            vec![String::new(), "é世界 🌍".into()],
        ]]],
        vec![vec![vec![vec!["one".into(), "".into()], Vec::new()]]],
    ];
    for (case_index, values) in string_cases.into_iter().cycle().take(40).enumerate() {
        let input = Val::List(
            values
                .iter()
                .map(|outer| {
                    Val::List(
                        outer
                            .iter()
                            .map(|middle| {
                                Val::List(
                                    middle
                                        .iter()
                                        .map(|inner| {
                                            Val::List(
                                                inner.iter().cloned().map(Val::String).collect(),
                                            )
                                        })
                                        .collect(),
                                )
                            })
                            .collect(),
                    )
                })
                .collect(),
        );
        let expected = input.clone();
        let mut output = [Val::Bool(false)];
        string
            .call(&mut store, &[input], &mut output)
            .unwrap_or_else(|error| panic!("string case {case_index}: {error:?}"));
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        string.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_sixteen_nested_primitive_lists_with_cleanup() {
    use wasmtime::component::Val;

    fn nested(depth: usize, leaf: Val) -> Val {
        if depth == 1 {
            Val::List(vec![leaf])
        } else {
            Val::List(vec![nested(depth - 1, leaf)])
        }
    }

    let f = Fixture::new("memobits-cli");
    let ty = format!("{}u32{}", "List<".repeat(16), ">".repeat(16));
    let string_ty = format!("{}string{}", "List<".repeat(16), ">".repeat(16));
    f.write(
        "project.toml",
        "[package]\nname='component-list-depth-sixteen'\n[exports]\nroundTrip='main::round_trip'\nroundString='main::round_string'\n",
    );
    f.write(
        "src/main.mb",
        format!("use alloc::List; pub fn round_trip(values: {ty}) -> {ty} {{ values }} pub fn round_string(values: {string_ty}) -> {string_ty} {{ values }}"),
    );
    let build = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("list.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let round_trip = instance.get_func(&mut store, "round-trip").unwrap();
    let round_string = instance.get_func(&mut store, "round-string").unwrap();
    for value in [0, 42, u32::MAX] {
        let input = nested(16, Val::U32(value));
        let expected = input.clone();
        let mut output = [Val::Bool(false)];
        round_trip.call(&mut store, &[input], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        round_trip.post_return(&mut store).unwrap();
    }
    for value in [String::new(), "deep UTF-8 🌍".to_owned()] {
        let input = nested(16, Val::String(value));
        let expected = input.clone();
        let mut output = [Val::Bool(false)];
        round_string
            .call(&mut store, &[input], &mut output)
            .unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        round_string.post_return(&mut store).unwrap();
    }
}

#[test]
fn component_list_adapter_rejects_nesting_beyond_sixteen_levels_without_replacing_output() {
    let f = Fixture::new("memobits-cli");
    let ty = format!("{}u32{}", "List<".repeat(17), ">".repeat(17));
    f.write(
        "project.toml",
        "[package]\nname='component-list-depth-seventeen'\n[exports]\nroundTrip='main::round_trip'\n",
    );
    f.write(
        "src/main.mb",
        format!("use alloc::List; pub fn round_trip(values: {ty}) -> {ty} {{ values }}"),
    );
    f.write("list.wasm", b"preserve existing output");
    let build = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(!build.status.success(), "{build:?}");
    assert_eq!(
        fs::read(f.0.join("list.wasm")).unwrap(),
        b"preserve existing output"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_three_nested_primitive_lists_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-list-depth-three'\n[exports]\nroundTrip='main::round_trip'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn round_trip(values: List<List<List<u32>>>) -> List<List<List<u32>>> { values }",
    );
    let build = f.run(&["build", "--lib", "--output", "list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("list.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let round_trip = instance.get_func(&mut store, "round-trip").unwrap();
    let cases = [
        Vec::new(),
        vec![Vec::new()],
        vec![vec![Vec::new(), vec![0, 1, u32::MAX]]],
        vec![vec![vec![10, 20], vec![], vec![30]], vec![vec![40, 50, 60]]],
    ];
    for (case_index, values) in cases.into_iter().cycle().take(100).enumerate() {
        let input = Val::List(
            values
                .iter()
                .map(|middle| {
                    Val::List(
                        middle
                            .iter()
                            .map(|inner| Val::List(inner.iter().copied().map(Val::U32).collect()))
                            .collect(),
                    )
                })
                .collect(),
        );
        let expected = input.clone();
        let mut output = [Val::Bool(false)];
        round_trip
            .call(&mut store, &[input], &mut output)
            .unwrap_or_else(|error| panic!("case {case_index}: {error:?}"));
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        round_trip.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_owned_string_lists_with_post_return_cleanup() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-string-list'\n[exports]\nechoValues='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn echo(values: List<string>) -> List<string> { values }",
    );
    let build = f.run(&["build", "--lib", "--output", "string-list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("string-list.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance
        .get_typed_func::<(Vec<String>,), (Vec<String>,)>(&mut store, "echo-values")
        .unwrap();
    for values in [
        Vec::new(),
        vec![String::new(), "hello".into(), "世界 🌍".into()],
        vec!["repeated".into(); 32],
    ] {
        for _ in 0..100 {
            assert_eq!(
                echo.call(&mut store, (values.clone(),)).unwrap(),
                (values.clone(),)
            );
            echo.post_return(&mut store).unwrap();
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_nested_primitive_lists_with_cleanup() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-nested-list'\n[host.cli]\nentry='main::main'\n[exports]\nechoRows='main::echo'\nechoWide='main::echo_wide'\nechoFlags='main::echo_flags'\nechoNames='main::echo_names'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub fn echo(rows: List<List<u32>>) -> List<List<u32>> { rows } pub fn echo_wide(rows: List<List<i64>>) -> List<List<i64>> { rows } pub fn echo_flags(rows: List<List<bool>>) -> List<List<bool>> { rows } pub fn echo_names(rows: List<List<string>>) -> List<List<string>> { rows } pub fn main() -> List<List<string>> { var rows: List<List<string>> = []; var row: List<string> = []; row.push(\"app 🌍\"); rows.push(row); rows }",
    );
    let build = f.run(&["build", "--lib", "--output", "nested-list.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("nested-list.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance
        .get_typed_func::<(Vec<Vec<u32>>,), (Vec<Vec<u32>>,)>(&mut store, "echo-rows")
        .unwrap();
    let echo_wide = instance
        .get_typed_func::<(Vec<Vec<i64>>,), (Vec<Vec<i64>>,)>(&mut store, "echo-wide")
        .unwrap();
    let echo_flags = instance
        .get_typed_func::<(Vec<Vec<bool>>,), (Vec<Vec<bool>>,)>(&mut store, "echo-flags")
        .unwrap();
    let echo_names = instance
        .get_typed_func::<(Vec<Vec<String>>,), (Vec<Vec<String>>,)>(&mut store, "echo-names")
        .unwrap();
    for rows in [
        Vec::new(),
        vec![Vec::new()],
        vec![vec![1, 2, u32::MAX], Vec::new(), vec![9; 50]],
    ] {
        for _ in 0..100 {
            assert_eq!(
                echo.call(&mut store, (rows.clone(),)).unwrap(),
                (rows.clone(),)
            );
            echo.post_return(&mut store).unwrap();
        }
    }
    let wide_rows = vec![vec![i64::MIN, -1, i64::MAX], Vec::new(), vec![7; 24]];
    for _ in 0..100 {
        assert_eq!(
            echo_wide.call(&mut store, (wide_rows.clone(),)).unwrap(),
            (wide_rows.clone(),)
        );
        echo_wide.post_return(&mut store).unwrap();
    }
    let flag_rows = vec![vec![true, false, true], Vec::new(), vec![false; 9]];
    for _ in 0..100 {
        assert_eq!(
            echo_flags.call(&mut store, (flag_rows.clone(),)).unwrap(),
            (flag_rows.clone(),)
        );
        echo_flags.post_return(&mut store).unwrap();
    }
    let name_rows = vec![
        vec!["".into(), "nested".into(), "世界 🌍".into()],
        Vec::new(),
        vec!["repeat".into(); 12],
    ];
    for _ in 0..100 {
        assert_eq!(
            echo_names.call(&mut store, (name_rows.clone(),)).unwrap(),
            (name_rows.clone(),)
        );
        echo_names.post_return(&mut store).unwrap();
    }

    let app_build = f.run(&["build", "--output", "nested-app.wasm"]);
    assert!(app_build.status.success(), "{app_build:?}");
    let app_bytes = fs::read(f.0.join("nested-app.wasm")).unwrap();
    let app_component = wasmtime::component::Component::new(&engine, &app_bytes).unwrap();
    let app_instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &app_component)
        .unwrap();
    let main = app_instance
        .get_typed_func::<(), (Vec<Vec<String>>,)>(&mut store, "main")
        .unwrap();
    assert_eq!(
        main.call(&mut store, ()).unwrap(),
        (vec![vec![String::from("app 🌍")]],)
    );
    main.post_return(&mut store).unwrap();
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_public_primitive_records_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-records'\n[exports]\necho='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Point { pub x: i32, pub y: i64 } pub fn echo(value: Point) -> Point { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "records.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("records.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(wit, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component")
    };
    let function = wit.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "echo" => Some(function),
            _ => None,
        })
        .expect("echo function export");
    assert_eq!(function.params.len(), 1);
    assert!(matches!(function.params[0].1, wit_parser::Type::Id(_)));
    assert!(matches!(function.result, Some(wit_parser::Type::Id(_))));

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    for index in 0..100 {
        let x = index - 50;
        let y = i64::from(index) * 1_000_000_007;
        let input = Val::Record(vec![("x".into(), Val::S32(x)), ("y".into(), Val::S64(y))]);
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[input], &mut output).unwrap();
        assert!(
            matches!(&output[0], Val::Record(fields)
            if matches!(fields.as_slice(), [(xn, Val::S32(xv)), (yn, Val::S64(yv))]
                if xn == "x" && *xv == x && yn == "y" && *yv == y)),
            "{output:?}"
        );
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_copies_borrowed_string_fields_in_record_results() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli-borrowed-wit-record");
    f.write(
        "project.toml",
        "[package]\nname='borrowed-wit-record'\n[exports]\nview='text::view'\n",
    );
    f.write(
        "src/text.mb",
        r#"
        pub type ViewRecord {
            pub view: ((borrow string)?)?,
            pub code: u32,
        }
        pub fn view(text: borrow string, end: u32, include: bool) -> ViewRecord from text {
            ViewRecord {
                view: if include { Some(text.view(0, end)) } else { None },
                code: text.len(),
            }
        }
        "#,
    );
    let build = f.run(&["build", "--lib", "--output", "view.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("view.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let view = instance.get_func(&mut store, "view").unwrap();
    for _ in 0..128 {
        let mut output = [Val::Bool(false)];
        view.call(
            &mut store,
            &[
                Val::String("hello, 世界".into()),
                Val::U32(2),
                Val::Bool(true),
            ],
            &mut output,
        )
        .unwrap();
        assert!(
            matches!(
                &output[0],
                Val::Record(fields)
                    if matches!(fields.as_slice(),
                    [(name, Val::Option(Some(value))), (code, Val::U32(13))]
                        if name == "view" && matches!(value.as_ref(), Val::Option(Some(value)) if matches!(value.as_ref(), Val::String(text) if text == "he")) && code == "code")
            ),
            "{output:?}"
        );
        view.post_return(&mut store).unwrap();

        let mut output = [Val::Bool(false)];
        view.call(
            &mut store,
            &[Val::String("hello".into()), Val::U32(0), Val::Bool(true)],
            &mut output,
        )
        .unwrap();
        assert!(
            matches!(
                &output[0],
                Val::Record(fields)
                    if matches!(fields.as_slice(),
                    [(name, Val::Option(Some(value))), (code, Val::U32(5))]
                        if name == "view" && matches!(value.as_ref(), Val::Option(Some(value)) if matches!(value.as_ref(), Val::String(text) if text.is_empty())) && code == "code")
            ),
            "{output:?}"
        );
        view.post_return(&mut store).unwrap();

        let mut output = [Val::Bool(false)];
        view.call(
            &mut store,
            &[Val::String("hello".into()), Val::U32(99), Val::Bool(true)],
            &mut output,
        )
        .unwrap();
        assert!(
            matches!(
                &output[0],
                Val::Record(fields)
                    if matches!(fields.as_slice(),
                    [(name, Val::Option(Some(value))), (code, Val::U32(5))]
                        if name == "view" && matches!(value.as_ref(), Val::Option(None)) && code == "code")
            ),
            "{output:?}"
        );
        view.post_return(&mut store).unwrap();

        let mut output = [Val::Bool(false)];
        view.call(
            &mut store,
            &[Val::String("hello".into()), Val::U32(2), Val::Bool(false)],
            &mut output,
        )
        .unwrap();
        assert!(
            matches!(
                &output[0],
                Val::Record(fields)
                    if matches!(fields.as_slice(),
                    [(name, Val::Option(None)), (code, Val::U32(5))]
                        if name == "view" && code == "code")
            ),
            "{output:?}"
        );
        view.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_copies_multiple_borrowed_strings_in_array_results() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli-borrowed-wit-array");
    f.write(
        "project.toml",
        "[package]\nname='borrowed-wit-array'\n[host.cli]\nentry='text::main'\n[exports]\nview='text::view'\n",
    );
    f.write(
        "src/text.mb",
        r#"
        pub fn view(text: borrow string, end: u32) -> array<(borrow string)?, 3> from text {
            [text.view(0, end), text.view(end, text.len()), text.view(99, 100)]
        }
        fn main() -> i32 {
            let text := "hello";
            let views := view(text.borrow(), 2);
            42
        }
        "#,
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let core_build = f.run(&["build", "--core", "--output", "core.wasm"]);
    assert!(core_build.status.success(), "{core_build:?}");
    let core_run = f.run(&["run", "core.wasm"]);
    assert!(core_run.status.success(), "{core_run:?}");
    assert_eq!(core_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--lib", "--output", "view.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("view.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let view = instance.get_func(&mut store, "view").unwrap();
    for (end, expected_first, expected_second) in [
        (2, Some("he"), Some("llo")),
        (0, Some(""), Some("hello")),
        (99, None, None),
    ] {
        let mut output = [Val::Bool(false)];
        view.call(
            &mut store,
            &[Val::String("hello".into()), Val::U32(end)],
            &mut output,
        )
        .unwrap();
        assert!(
            matches!(
                &output[0],
                Val::Tuple(values)
                    if matches!(values.as_slice(), [first, second, Val::Option(None)]
                        if matches!(first, Val::Option(Some(first)) if matches!(first.as_ref(), Val::String(text) if Some(text.as_str()) == expected_first))
                            && matches!(second, Val::Option(Some(second)) if matches!(second.as_ref(), Val::String(text) if Some(text.as_str()) == expected_second)))
                        || matches!(values.as_slice(), [Val::Option(None), Val::Option(None), Val::Option(None)] if expected_first.is_none() && expected_second.is_none())
            ),
            "{output:?}"
        );
        view.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_public_string_records_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-string-records'\n[exports]\necho='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Person { pub name: string, pub alias: string, pub score: i64 } pub fn echo(value: Person) -> Person { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "records.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("records.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    for (name, score) in [(String::new(), 0), ("Zoë 東京 🌍".into(), i64::MAX)] {
        for _ in 0..100 {
            let input = Val::Record(vec![
                ("name".into(), Val::String(name.clone())),
                ("alias".into(), Val::String(format!("{name} alias"))),
                ("score".into(), Val::S64(score)),
            ]);
            let expected = input.clone();
            let mut output = [Val::Bool(false)];
            echo.call(&mut store, &[input], &mut output).unwrap();
            assert!(
                matches!(&output[0], value if *value == expected),
                "{output:?}"
            );
            echo.post_return(&mut store).unwrap();
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_primitive_list_record_fields_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-record-lists'\n[exports]\necho='main::echo'\nfirst='main::first'\nlistLen='main::list_len'\nlistLen2='main::list_len2'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub type Scores { pub values: List<i64>, pub backup: List<u32> } pub fn echo(value: Scores) -> Scores { value } pub fn first(value: Scores) -> i64 { match value.values.get(0) { Some(first) => first, None => 0 } } pub fn list_len(value: Scores) -> u32 { value.values.len() } pub fn list_len2(value: Scores) -> u32 { value.backup.len() }",
    );
    let build = f.run(&["build", "--lib", "--output", "lists.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("lists.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let first = instance.get_func(&mut store, "first").unwrap();
    let list_len = instance.get_func(&mut store, "list-len").unwrap();
    let list_len2 = instance.get_func(&mut store, "list-len2").unwrap();
    let cases = [
        (Vec::new(), Vec::new()),
        (vec![i64::MIN, -1, 0, 1, i64::MAX], vec![2, 4, 8]),
        ((0..37).map(i64::from).collect(), (0..23).collect()),
    ];
    for (values, backup) in cases.into_iter().cycle().take(100) {
        let list = values.iter().copied().map(Val::S64).collect::<Vec<_>>();
        let backup_list = backup.iter().copied().map(Val::U32).collect::<Vec<_>>();
        let input = Val::Record(vec![
            ("values".into(), Val::List(list)),
            ("backup".into(), Val::List(backup_list)),
        ]);
        let expected = input.clone();
        let mut len_output = [Val::Bool(false)];
        list_len
            .call(&mut store, std::slice::from_ref(&input), &mut len_output)
            .unwrap();
        assert!(
            matches!(len_output[0], Val::U32(len) if len == values.len() as u32),
            "{len_output:?}, expected {}",
            values.len()
        );
        list_len.post_return(&mut store).unwrap();
        let mut len_output2 = [Val::Bool(false)];
        list_len2
            .call(&mut store, std::slice::from_ref(&input), &mut len_output2)
            .unwrap();
        assert!(
            matches!(len_output2[0], Val::U32(len) if len == backup.len() as u32),
            "{len_output2:?}, expected {}",
            backup.len()
        );
        list_len2.post_return(&mut store).unwrap();
        if let Some(expected_first) = values.first() {
            let mut first_output = [Val::Bool(false)];
            first
                .call(&mut store, std::slice::from_ref(&input), &mut first_output)
                .unwrap();
            assert!(
                matches!(first_output[0], Val::S64(value) if value == *expected_first),
                "{first_output:?} expected {expected_first}"
            );
            first.post_return(&mut store).unwrap();
        }
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[input], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_mixed_string_and_list_record_fields_with_cleanup() {
    use wasmtime::component::Val;
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-record-mixed-owners'\n[exports]\necho='main::echo'\nlistLen='main::list_len'\nnameLen='main::name_len'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub type Mixed { pub values: List<i64>, pub name: string } pub fn echo(value: Mixed) -> Mixed { value } pub fn list_len(value: Mixed) -> u32 { value.values.len() } pub fn name_len(value: Mixed) -> u32 { value.name.len() }",
    );
    let build = f.run(&["build", "--lib", "--output", "mixed.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("mixed.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let name_len = instance.get_func(&mut store, "name-len").unwrap();
    let list_len = instance.get_func(&mut store, "list-len").unwrap();
    for (len, name) in [
        (0, String::new()),
        (5, "Ada 東京".into()),
        (37, "many".into()),
    ]
    .into_iter()
    .cycle()
    .take(100)
    {
        let input = Val::Record(vec![
            (
                "values".into(),
                Val::List((0..len).map(|n| Val::S64(i64::from(n))).collect()),
            ),
            ("name".into(), Val::String(name.clone())),
        ]);
        let mut result = [Val::Bool(false)];
        list_len
            .call(&mut store, std::slice::from_ref(&input), &mut result)
            .unwrap();
        assert!(
            matches!(result[0], Val::U32(value) if value == len),
            "{result:?}, expected {len}"
        );
        list_len.post_return(&mut store).unwrap();
        let mut result = [Val::Bool(false)];
        name_len
            .call(&mut store, std::slice::from_ref(&input), &mut result)
            .unwrap();
        assert!(
            matches!(result[0], Val::U32(value) if value == name.len() as u32),
            "{result:?}"
        );
        name_len.post_return(&mut store).unwrap();
        let expected = input.clone();
        let mut result = [Val::Bool(false)];
        echo.call(&mut store, &[input], &mut result).unwrap();
        assert!(
            matches!(&result[0], value if *value == expected),
            "{result:?}"
        );
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_string_lists_in_public_records_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-record-string-lists'\n[exports]\necho='main::echo'\nlistLen='main::list_len'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub type Labels { pub names: List<string>, pub id: u32 } pub fn echo(value: Labels) -> Labels { value } pub fn list_len(value: Labels) -> u32 { value.names.len() }",
    );
    let build = f.run(&["build", "--lib", "--output", "labels.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("labels.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let list_len = instance.get_func(&mut store, "list-len").unwrap();
    let cases = [
        Vec::new(),
        vec![String::new(), "Ada 東京".into(), "🌍".into()],
        (0..41).map(|index| format!("{index}: текст 🌱")).collect(),
    ];
    for (index, names) in cases.into_iter().cycle().take(100).enumerate() {
        let input = Val::Record(vec![
            (
                "names".into(),
                Val::List(names.iter().cloned().map(Val::String).collect()),
            ),
            ("id".into(), Val::U32(index as u32)),
        ]);
        let mut length = [Val::Bool(false)];
        list_len
            .call(&mut store, std::slice::from_ref(&input), &mut length)
            .unwrap();
        assert!(
            matches!(length[0], Val::U32(value) if value == names.len() as u32),
            "{length:?}, expected {}",
            names.len()
        );
        list_len.post_return(&mut store).unwrap();
        let expected = input.clone();
        let mut result = [Val::Bool(false)];
        echo.call(&mut store, &[input], &mut result).unwrap();
        assert!(
            matches!(&result[0], value if *value == expected),
            "{result:?}"
        );
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_accepts_nested_primitive_list_record_inputs() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-record-nested-list-input'\n[exports]\ncount='main::count'\necho='main::echo'\n",
    );
    let mut deep_type = "u32".to_owned();
    for _ in 0..16 {
        deep_type = format!("List<{deep_type}>");
    }
    f.write(
        "src/main.mb",
        format!(
            "use alloc::List; pub type Rows {{ pub values: List<List<u32>>, pub labels: List<List<string>>, pub deep: {deep_type}, pub id: u32 }} pub fn count(value: Rows) -> u32 {{ value.values.len() }} pub fn echo(value: Rows) -> Rows {{ value }}"
        ),
    );
    let build = f.run(&["build", "--lib", "--output", "rows.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("rows.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let count = instance.get_func(&mut store, "count").unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let cases = [
        Vec::new(),
        vec![Vec::new(), vec![1, 2, 3]],
        (0..17)
            .map(|row| (0..row).map(|column| (row * 100 + column) as u32).collect())
            .collect(),
    ];
    for (id, rows) in cases.into_iter().cycle().take(100).enumerate() {
        let labels = rows
            .iter()
            .enumerate()
            .map(|(row, values)| {
                (0..values.len())
                    .map(|column| format!("{row}:{column} 🌱"))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let mut deep_value = Val::List(vec![Val::U32(id as u32)]);
        for _ in 1..16 {
            deep_value = Val::List(vec![deep_value]);
        }
        let input = Val::Record(vec![
            (
                "values".into(),
                Val::List(
                    rows.iter()
                        .map(|row| Val::List(row.iter().copied().map(Val::U32).collect()))
                        .collect(),
                ),
            ),
            (
                "labels".into(),
                Val::List(
                    labels
                        .iter()
                        .map(|row| Val::List(row.iter().cloned().map(Val::String).collect()))
                        .collect(),
                ),
            ),
            ("deep".into(), deep_value.clone()),
            ("id".into(), Val::U32(id as u32)),
        ]);
        let mut output = [Val::Bool(false)];
        count
            .call(&mut store, &[input], &mut output)
            .unwrap_or_else(|error| panic!("call {id} failed: {error}"));
        assert!(matches!(output[0], Val::U32(length) if length == rows.len() as u32));
        count
            .post_return(&mut store)
            .unwrap_or_else(|error| panic!("post-return {id} failed: {error}"));
        let input = Val::Record(vec![
            (
                "values".into(),
                Val::List(
                    rows.iter()
                        .map(|row| Val::List(row.iter().copied().map(Val::U32).collect()))
                        .collect(),
                ),
            ),
            (
                "labels".into(),
                Val::List(
                    labels
                        .iter()
                        .map(|row| Val::List(row.iter().cloned().map(Val::String).collect()))
                        .collect(),
                ),
            ),
            ("deep".into(), deep_value),
            ("id".into(), Val::U32(id as u32)),
        ]);
        let expected = input.clone();
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[input], &mut output)
            .unwrap_or_else(|error| panic!("echo {id} failed: {error}"));
        assert!(
            matches!(&output[0], value if *value == expected),
            "{output:?}"
        );
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_nested_records_with_owned_fields() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-nested-records'\n[exports]\necho='main::echo'\nscore='main::score'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub type Meta { pub labels: List<List<string>>, pub score: i64 } pub type User { pub meta: Meta, pub id: u32 } pub type Directory { pub owner: User, pub generation: u32 } pub fn echo(value: Directory) -> Directory { value } pub fn score(value: Directory) -> i64 { value.owner.meta.score }",
    );
    let build = f.run(&["build", "--lib", "--output", "users.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("users.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let score = instance.get_func(&mut store, "score").unwrap();
    for index in 0..100u32 {
        let labels = if index % 2 == 0 {
            vec![
                Vec::new(),
                vec![String::new(), format!("Ada 東京 {index}"), "🌍".into()],
            ]
        } else {
            Vec::new()
        };
        let owner = Val::Record(vec![
            (
                "meta".into(),
                Val::Record(vec![
                    (
                        "labels".into(),
                        Val::List(
                            labels
                                .iter()
                                .map(|row| {
                                    Val::List(row.iter().cloned().map(Val::String).collect())
                                })
                                .collect(),
                        ),
                    ),
                    ("score".into(), Val::S64(index as i64 - 50)),
                ]),
            ),
            ("id".into(), Val::U32(index)),
        ]);
        let input = Val::Record(vec![
            ("owner".into(), owner),
            ("generation".into(), Val::U32(index)),
        ]);
        let mut score_result = [Val::Bool(false)];
        score
            .call(&mut store, std::slice::from_ref(&input), &mut score_result)
            .unwrap();
        assert!(matches!(score_result[0], Val::S64(value) if value == index as i64 - 50));
        score.post_return(&mut store).unwrap();
        let expected = input.clone();
        let mut result = [Val::Bool(false)];
        echo.call(&mut store, &[input], &mut result).unwrap();
        assert!(
            matches!(&result[0], value if *value == expected),
            "{result:?}"
        );
        echo.post_return(&mut store).unwrap();
    }
}

#[test]
fn component_records_reject_private_fields_without_replacing_output() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-private-record'\n[exports]\necho='main::echo'\n",
    );
    f.write("records.wasm", b"preserve existing output");
    for (source, expected) in [
        (
            "pub type Point { pub x: i32, y: i64 } pub fn echo(value: Point) -> Point { value }",
            "all their fields must be public",
        ),
        (
            "type Point { pub x: u32 } pub type Labels { pub point: Point } pub fn echo(value: Labels) -> Labels { value }",
            "public signature exposes private type 'Point'",
        ),
        (
            "pub type Point { pub foo_bar: i32, pub fooBar: i64 } pub fn echo(value: Point) -> Point { value }",
            "duplicate Component name",
        ),
    ] {
        f.write("src/main.mb", source);
        let build = f.run(&["build", "--lib", "--output", "records.wasm"]);
        assert!(!build.status.success(), "{build:?}");
        assert!(
            String::from_utf8_lossy(&build.stderr).contains(expected),
            "{build:?}"
        );
        assert_eq!(
            fs::read(f.0.join("records.wasm")).unwrap(),
            b"preserve existing output"
        );
    }
}

#[test]
fn component_record_lists_reject_nesting_beyond_sixteen_without_replacing_output() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-record-list-depth'\n[exports]\necho='main::echo'\n",
    );
    f.write("records.wasm", b"preserve existing output");
    let mut nested = "u32".to_owned();
    for _ in 0..17 {
        nested = format!("List<{nested}>");
    }
    f.write(
        "src/main.mb",
        format!(
            "use alloc::List; pub type Values {{ pub items: {nested} }} pub fn echo(value: Values) -> Values {{ value }}"
        ),
    );
    let build = f.run(&["build", "--lib", "--output", "records.wasm"]);
    assert!(!build.status.success(), "{build:?}");
    assert!(
        String::from_utf8_lossy(&build.stderr)
            .contains("Component record List fields support at most 16 nesting levels"),
        "{build:?}"
    );
    assert_eq!(
        fs::read(f.0.join("records.wasm")).unwrap(),
        b"preserve existing output"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_public_unit_enums() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enums'\n[exports]\necho='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Color [ Red, Green, Blue ] pub fn echo(value: Color) -> Color { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "enums.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("enums.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(wit, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component")
    };
    let function = wit.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "echo" => Some(function),
            _ => None,
        })
        .expect("echo function export");
    assert!(matches!(function.params[0].1, wit_parser::Type::Id(_)));
    assert!(matches!(function.result, Some(wit_parser::Type::Id(_))));

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    for case in ["red", "green", "blue"].into_iter().cycle().take(100) {
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[Val::Enum(case.into())], &mut output)
            .unwrap();
        assert!(
            matches!(&output[0], Val::Enum(value) if value == case),
            "{output:?}"
        );
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_primitive_enum_payloads() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enum-payloads'\n[exports]\necho='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Token [ Empty, Small(u8), Large(u32) ] pub fn echo(value: Token) -> Token { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "payloads.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("payloads.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let cases = [
        Val::Variant("empty".into(), None),
        Val::Variant("small".into(), Some(Box::new(Val::U8(233)))),
        Val::Variant("large".into(), Some(Box::new(Val::U32(0xfeed_beef)))),
    ];
    for value in cases.into_iter().cycle().take(100) {
        let expected = value.clone();
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[value], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_string_enum_payloads_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enum-strings'\n[exports]\necho='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Label [ Empty, Name(string) ] pub fn echo(value: Label) -> Label { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "strings.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("strings.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let cases = [
        Val::Variant("empty".into(), None),
        Val::Variant("name".into(), Some(Box::new(Val::String(String::new())))),
        Val::Variant(
            "name".into(),
            Some(Box::new(Val::String("Zoë 東京 🌍".into()))),
        ),
    ];
    for value in cases.into_iter().cycle().take(100) {
        let expected = value.clone();
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[value], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_returns_borrowed_options_in_custom_enum_branches() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli-borrowed-enum-component");
    f.write(
        "project.toml",
        "[package]\nname='borrowed-enum-component'\n[exports]\nmake='text::make'\n",
    );
    f.write(
        "src/text.mb",
        r#"
        pub type ViewResult [ Snippet((borrow string)?), Missing ]
        pub fn make(text: borrow string, mode: u32) -> ViewResult from text {
            if mode == 0 {
                ViewResult::Snippet(text.view(0, 2))
            } else if mode == 1 {
                ViewResult::Snippet(None)
            } else if mode == 2 {
                ViewResult::Missing
            } else {
                ViewResult::Snippet(text.view(0, 0))
            }
        }
        "#,
    );
    let build = f.run(&["build", "--lib", "--output", "enum.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("enum.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let make = instance.get_func(&mut store, "make").unwrap();
    for (mode, expected) in [
        (
            0,
            Val::Variant(
                "snippet".into(),
                Some(Box::new(Val::Option(Some(Box::new(Val::String(
                    "he".into(),
                )))))),
            ),
        ),
        (
            1,
            Val::Variant("snippet".into(), Some(Box::new(Val::Option(None)))),
        ),
        (2, Val::Variant("missing".into(), None)),
        (
            3,
            Val::Variant(
                "snippet".into(),
                Some(Box::new(Val::Option(Some(Box::new(Val::String(
                    String::new(),
                )))))),
            ),
        ),
    ]
    .into_iter()
    .cycle()
    .take(100)
    {
        let mut output = [Val::Bool(false)];
        make.call(
            &mut store,
            &[Val::String("hello".into()), Val::U32(mode)],
            &mut output,
        )
        .unwrap();
        assert_eq!(output[0], expected);
        make.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_owned_list_enum_payloads_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enum-lists'\n[exports]\necho='main::echo'\nrows='main::echo_rows'\nnames='main::echo_names'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub type Values [ Empty, Items(List<u32>) ] pub type Rows [ Empty, Items(List<List<u16>>) ] pub type Names [ Empty, Items(List<List<string>>) ] pub fn echo(value: Values) -> Values { value } pub fn echo_rows(value: Rows) -> Rows { value } pub fn echo_names(value: Names) -> Names { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "lists.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("lists.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let cases = [
        Val::Variant("empty".into(), None),
        Val::Variant("items".into(), Some(Box::new(Val::List(vec![])))),
        Val::Variant(
            "items".into(),
            Some(Box::new(Val::List(
                (0..4096).map(|n| Val::U32(n ^ 0xfeed_beef)).collect(),
            ))),
        ),
    ];
    for value in cases.into_iter().cycle().take(100) {
        let expected = value.clone();
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[value], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo.post_return(&mut store).unwrap();
    }
    let echo_rows = instance.get_func(&mut store, "rows").unwrap();
    let rows = [
        Val::Variant("empty".into(), None),
        Val::Variant(
            "items".into(),
            Some(Box::new(Val::List(vec![
                Val::List(vec![]),
                Val::List(vec![Val::U16(7), Val::U16(65530)]),
            ]))),
        ),
    ];
    for value in rows.into_iter().cycle().take(100) {
        let expected = value.clone();
        let mut output = [Val::Bool(false)];
        echo_rows.call(&mut store, &[value], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo_rows.post_return(&mut store).unwrap();
    }
    let echo_names = instance.get_func(&mut store, "names").unwrap();
    let names = [
        Val::Variant("empty".into(), None),
        Val::Variant(
            "items".into(),
            Some(Box::new(Val::List(vec![
                Val::List(vec![]),
                Val::List(vec![
                    Val::String(String::new()),
                    Val::String("Zoë 東京 🌍".into()),
                ]),
            ]))),
        ),
    ];
    for value in names.into_iter().cycle().take(100) {
        let expected = value.clone();
        let mut output = [Val::Bool(false)];
        echo_names.call(&mut store, &[value], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo_names.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_primitive_record_enum_payloads() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enum-records'\n[exports]\necho='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Point { pub x: u32, pub y: i64 } pub type Item [ Empty, At(Point) ] pub fn echo(value: Item) -> Item { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "records.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("records.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let cases = [
        Val::Variant("empty".into(), None),
        Val::Variant(
            "at".into(),
            Some(Box::new(Val::Record(vec![
                ("x".into(), Val::U32(0xfedc_ba98)),
                ("y".into(), Val::S64(i64::MIN + 42)),
            ]))),
        ),
    ];
    for value in cases.into_iter().cycle().take(100) {
        let expected = value.clone();
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[value], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_round_trips_owned_record_enum_payloads_with_cleanup() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enum-owned-records'\n[exports]\necho='main::echo'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; pub type Meta { pub label: string } pub type Point { pub meta: Meta, pub values: List<u32> } pub type Item [ Empty, At(Point) ] pub fn echo(value: Item) -> Item { value }",
    );
    let build = f.run(&["build", "--lib", "--output", "records.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bytes = fs::read(f.0.join("records.wasm")).unwrap();
    wasmparser::Validator::new().validate_all(&bytes).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let echo = instance.get_func(&mut store, "echo").unwrap();
    let cases = [
        Val::Variant("empty".into(), None),
        Val::Variant(
            "at".into(),
            Some(Box::new(Val::Record(vec![
                (
                    "meta".into(),
                    Val::Record(vec![("label".into(), Val::String(String::new()))]),
                ),
                ("values".into(), Val::List(vec![])),
            ]))),
        ),
        Val::Variant(
            "at".into(),
            Some(Box::new(Val::Record(vec![
                (
                    "meta".into(),
                    Val::Record(vec![("label".into(), Val::String("Zoë 東京 🌍".into()))]),
                ),
                (
                    "values".into(),
                    Val::List((0..2048).map(|n| Val::U32(n ^ 0xfeed_beef)).collect()),
                ),
            ]))),
        ),
    ];
    for value in cases.into_iter().cycle().take(100) {
        let expected = value.clone();
        let mut output = [Val::Bool(false)];
        echo.call(&mut store, &[value], &mut output).unwrap();
        assert!(matches!(&output[0], got if *got == expected), "{output:?}");
        echo.post_return(&mut store).unwrap();
    }
}

#[test]
fn component_enum_exports_reject_payload_cases_without_replacing_output() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enum-payload'\n[exports]\necho='main::echo'\n",
    );
    f.write("enums.wasm", b"preserve existing output");
    for (source, expected) in [
        (
            "pub type Color [ Red, Rgb(string), Number(u32) ] pub fn echo(value: Color) -> Color { value }",
            "one primitive, String, supported List, or record payload per case",
        ),
        (
            "pub type Color [ Rgb(u8, u8) ] pub fn echo(value: Color) -> Color { value }",
            "one primitive, String, supported List, or record payload per case",
        ),
        (
            "pub type Color [ Foo_Bar, FooBar ] pub fn echo(value: Color) -> Color { value }",
            "duplicate Component name",
        ),
    ] {
        f.write("src/main.mb", source);
        let build = f.run(&["build", "--lib", "--output", "enums.wasm"]);
        assert!(!build.status.success(), "{build:?}");
        assert!(
            String::from_utf8_lossy(&build.stderr).contains(expected),
            "{build:?}"
        );
        assert_eq!(
            fs::read(f.0.join("enums.wasm")).unwrap(),
            b"preserve existing output"
        );
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_outcomes_preserve_export_names_arguments_and_values() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    let manifest = "[package]\nname='library-outcomes'\n[host.cli]\nentry='main::main'\n";
    let exports = "[exports]\nmaybeValue='main::maybe'\ncheckedValue='main::checked'\noptionalValue='main::optional'\nunitOutcome='main::unitOutcome'\nthe_scalar='main::scalar'\n";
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
        ("unit", "() ! Error", "unitOutcome()", "Ok(unit)"),
        (
            "failed",
            "f64 ?! Error",
            "optional(2, 0.0)",
            "Err(Error, code=7)",
        ),
    ];
    let mut manifest = format!("{manifest}{exports}");
    let mut library = functions.to_owned();
    library.push_str("pub fn unitOutcome() -> () ! Error { Ok(()) }\n");
    for (name, ty, call, expected) in cases {
        manifest.push_str(&format!("{name}='main::{name}'\n"));
        library.push_str(&format!("pub fn {name}() -> {ty} {{ {call} }}\n"));
        f.write("project.toml", &manifest);
        f.write(
            "src/main.mb",
            format!("{library}fn main() -> {ty} {{ {call} }}"),
        );
        let source = f.run(&["run"]);
        assert!(source.status.success(), "{name}: {source:?}");
        assert_eq!(
            source.stdout,
            format!("Result: {expected}\n").as_bytes(),
            "{name}"
        );
    }
    f.write("project.toml", format!("{manifest}main='main::some'\n"));
    f.write("src/main.mb", format!("{library}fn main() {{}}"));
    for args in [
        &["build", "--core", "--lib", "--output", "core.wasm"][..],
        &["build", "--lib", "--output", "component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let repeated_build = f.run(&["build", "--lib", "--output", "component-again.wasm"]);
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
            ("wasmi", "core.wasm", name),
            ("wasmtime", "core.wasm", name),
            ("wasmtime", "component.wasm", component_name.as_str()),
        ] {
            let output = f.run(&["run", "--engine", command, artifact, "--entry", entry]);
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
    let unit_outcome = wit.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(f) if f.name == "unit" => Some(f),
            _ => None,
        })
        .unwrap();
    let Some(wit_parser::Type::Id(unit_result)) = unit_outcome.result else {
        panic!("expected result type");
    };
    assert!(matches!(
        wit.types[unit_result].kind,
        wit_parser::TypeDefKind::Result(ref result)
            if result.ok.is_none() && result.err.is_some()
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
    let unit = instance.get_func(&mut store, "unit").unwrap();
    let mut unit_result = [Val::Bool(false)];
    unit.call(&mut store, &[], &mut unit_result).unwrap();
    assert!(matches!(unit_result[0], Val::Result(Ok(None))));
    unit.post_return(&mut store).unwrap();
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
        ("wasmi", "core.wasm", "maybeValue"),
        ("wasmtime", "core.wasm", "maybeValue"),
        ("wasmtime", "component.wasm", "maybe-value"),
    ] {
        let rejected = f.run(&["run", "--engine", command, artifact, "--entry", entry]);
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
    let output = f.run(&[
        "run",
        "--engine",
        "wasmtime",
        "duplicate-component.wasm",
        "--entry",
        "some",
    ]);
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("duplicate component outcome metadata")
    );

    let bytes = fs::read(f.0.join("core.wasm")).unwrap();
    let duplicate =
        memobits_runtime::with_custom_section(&bytes, memobits_entry_abi::LIBRARY_SECTION, b"");
    fs::write(f.0.join("duplicate-core.wasm"), duplicate).unwrap();
    for command in ["wasmi", "wasmtime"] {
        let output = f.run(&[
            "run",
            "--engine",
            command,
            "duplicate-core.wasm",
            "--entry",
            "some",
        ]);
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
        "[package]\nname='library-outcomes'\n[host.cli]\nallocator='growable'\n[exports]\nwork='main::work'\n",
    );
    let mut deep_list_type = "u32".to_owned();
    for _ in 0..17 {
        deep_list_type = format!("List<{deep_list_type}>");
    }
    let deep_list_source = format!(
        "use alloc::List; pub type Derived: Error {{ pub labels: {deep_list_type} }} pub fn work() -> i32 ! Derived {{ let labels: {deep_list_type} = []; Err(Derived {{ code: 4, labels: labels }}) }}"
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
            deep_list_source.as_str(),
            "supports primitive, String, or nested record fields only",
        ),
        (
            include_str!("../fixtures/cli/components/library/gates_option_parameter.mb"),
            "owned scalar parameters",
        ),
    ] {
        f.write("src/main.mb", source);
        for args in [
            &["build", "--core", "--lib", "--output", "library.wasm"][..],
            &["build", "--lib", "--output", "library.wasm"][..],
        ] {
            f.write("library.wasm", "existing artifact");
            let diagnostic = err(f.run(args), "LE900");
            assert!(diagnostic.contains(expected), "{source}: {diagnostic}");
            assert!(
                diagnostic.replace('\\', "/").contains("src/main.mb")
                    || diagnostic.contains("main:")
                    || expected == "supports primitive, String, or nested record fields only",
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
        format!("pub fn work({parameters}) -> i32? {{ Some(value0) }}"),
    );
    let core = f.run(&["build", "--core", "--lib", "--output", "core.wasm"]);
    assert!(core.status.success(), "{core:?}");
    let diagnostic = err(
        f.run(&["build", "--lib", "--output", "library.wasm"]),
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
        "[package]\nname='component-arity-boundary'\n[exports]\nsumValues='math::sum_values'\n",
    );
    f.write(
        "src/math.mb",
        format!("pub fn sum_values({parameters}) -> i32 {{ {sum} }}"),
    );

    for args in [
        &["build", "--core", "--lib", "--output", "library.wasm"][..],
        &["build", "--lib", "--output", "component.wasm"][..],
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
    f.write("project.toml", "[package]\nname='component-collision'\n[exports]\nvalueOne='math::first'\nvalue_one='math::second'\n");
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/normalized_export_collision.mb"),
    );
    f.write("library.wasm", "preserve");
    let output = f.run(&["build", "--lib", "--output", "library.wasm"]);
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
            format!(
                "[package]\nname='component-invalid-name'\n[exports]\n{alias}='math::answer'\n"
            ),
        );
        f.write("library.wasm", "previous artifact");
        let output = f.run(&["build", "--lib", "--output", "library.wasm"]);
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
        "[package]\nname='component-parameter-collision'\n[exports]\nsum='math::sum'\n",
    );
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/parameter_name_collision.mb"),
    );
    f.write("library.wasm", "previous artifact");

    let output = f.run(&["build", "--lib", "--output", "library.wasm"]);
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
        "[package]\nname='component-types-collision'\n[exports]\ntypes='math::scalar'\nchecked='math::checked'\n",
    );
    f.write(
        "src/math.mb",
        include_str!("../fixtures/cli/components/library/outcome_interface_collision.mb"),
    );
    f.write("library.wasm", "previous artifact");

    let output = f.run(&["build", "--lib", "--output", "library.wasm"]);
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
    f.write("project.toml", "[package]\nname='component-host-trap'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n");
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/host/write_then_trap.mb"),
    );
    for args in [
        &["build", "--core", "--output", "core.wasm"][..],
        &["build", "--output", "component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{build:?}");
    }
    let core = f.run(&["run", "core.wasm", "--allow", "console"]);
    let component = f.run(&[
        "run",
        "--engine",
        "wasmtime",
        "component.wasm",
        "--allow",
        "console",
    ]);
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
        "[package]\nname='component-option'\n[host.cli]\nentry='main::main'\n",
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
            &["build", "--core", "--output", "core.wasm"][..],
            &["build", "--output", "component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
            if !args.contains(&"--core") {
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
        let core_exec = f.run(&["run", "--engine", "wasmtime", "core.wasm"]);
        let component = f.run(&["run", "component.wasm"]);
        for output in [&source_run, &core, &core_exec, &component] {
            assert_eq!(output.status.code(), Some(0), "{source}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{source}");
            assert!(output.stderr.is_empty(), "{source}: {output:?}");
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_nested_scalar_options_match_source_core_and_component() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-nested-option'\n[host.cli]\nentry='main::main'\n",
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
            &["build", "--core", "--output", "nested-core.wasm"][..],
            &["build", "--output", "nested-component.wasm"][..],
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
        let core_exec = f.run(&["run", "--engine", "wasmtime", "nested-core.wasm"]);
        let component = f.run(&["run", "--engine", "wasmtime", "nested-component.wasm"]);
        for output in [&source_run, &core, &core_exec, &component] {
            assert_eq!(output.status.code(), Some(0), "{source}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{source}: {output:?}");
            assert!(output.stderr.is_empty(), "{source}: {output:?}");
        }
    }
    for (kind, value, expected_value) in [
        ("i64", "4294967297", "i64(4294967297)"),
        ("u8", "255", "u8(255)"),
        ("f64", "2.5", "f64(2.5)"),
    ] {
        let source = format!("fn main() -> ({kind}?)? {{ Some(Some({value})) }}");
        let expected = format!("Result: Some(Some({expected_value}))\n");
        f.write("src/main.mb", &source);
        for args in [
            &["build", "--core", "--output", "nested-core.wasm"][..],
            &["build", "--output", "nested-component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let component = f.run(&["run", "--engine", "wasmtime", "nested-component.wasm"]);
        let core = f.run(&["run", "--engine", "wasmtime", "nested-core.wasm"]);
        for output in [&component, &core] {
            assert_eq!(output.status.code(), Some(0), "{source}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{source}: {output:?}");
            assert!(output.stderr.is_empty(), "{source}: {output:?}");
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_three_level_scalar_options_match_all_execution_modes() {
    use wit_parser::{Type, TypeDefKind};

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-deep-option'\n[host.cli]\nentry='main::main'\n",
    );
    for (source, expected) in [
        ("fn main() -> ((i64?)?)? { None }", "Result: None\n"),
        (
            "fn inner() -> (i64?)? { None } fn main() -> ((i64?)?)? { Some(inner()) }",
            "Result: Some(None)\n",
        ),
        (
            "fn inner() -> (i64?)? { Some(None) } fn main() -> ((i64?)?)? { Some(inner()) }",
            "Result: Some(Some(None))\n",
        ),
        (
            "fn inner() -> (i64?)? { Some(Some(42)) } fn main() -> ((i64?)?)? { Some(inner()) }",
            "Result: Some(Some(Some(i64(42))))\n",
        ),
    ] {
        f.write("src/main.mb", source);
        let source_run = f.run(&["run"]);
        for args in [
            &["build", "--core", "--output", "deep-core.wasm"][..],
            &["build", "--output", "deep-component.wasm"][..],
        ] {
            let build = f.run(args);
            assert!(build.status.success(), "{source}: {build:?}");
        }
        let bytes = fs::read(f.0.join("deep-component.wasm")).unwrap();
        let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
            wit_parser::decoding::decode(&bytes).unwrap()
        else {
            panic!("expected component");
        };
        let main = resolve.worlds[world]
            .exports
            .values()
            .find_map(|item| match item {
                wit_parser::WorldItem::Function(function) if function.name == "main" => {
                    Some(function)
                }
                _ => None,
            })
            .unwrap();
        let Some(Type::Id(mut option)) = main.result else {
            panic!("expected nested option result");
        };
        let mut levels = 0;
        loop {
            match &resolve.types[option].kind {
                TypeDefKind::Option(Type::Id(inner)) => {
                    levels += 1;
                    option = *inner;
                }
                TypeDefKind::Option(Type::S64) => {
                    levels += 1;
                    break;
                }
                kind => panic!("expected three WIT option levels, got {kind:?}"),
            }
        }
        assert_eq!(levels, 3);

        for (mode, output) in [
            ("source", &source_run),
            ("run-core", &f.run(&["run", "deep-core.wasm"])),
            (
                "exec-core",
                &f.run(&["run", "--engine", "wasmtime", "deep-core.wasm"]),
            ),
            (
                "component",
                &f.run(&["run", "--engine", "wasmtime", "deep-component.wasm"]),
            ),
        ] {
            assert_eq!(output.status.code(), Some(0), "{mode} {source}: {output:?}");
            assert_eq!(
                output.stdout,
                expected.as_bytes(),
                "{mode} {source}: {output:?}"
            );
            assert!(output.stderr.is_empty(), "{mode} {source}: {output:?}");
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_nested_scalar_options_support_thirty_two_levels_and_reject_thirty_three() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-option-depth'\n[host.cli]\nentry='main::main'\n",
    );
    let nested_type = |depth: usize| (0..depth).fold("i64".to_owned(), |ty, _| format!("({ty})?"));

    let full_some = (0..32).fold("42".to_owned(), |value, _| format!("Some({value})"));
    let inner_none = (0..31).fold("None".to_owned(), |value, _| format!("Some({value})"));
    let expected_full_some = format!("Result: {}i64(42){}\n", "Some(".repeat(32), ")".repeat(32));
    let expected_inner_none = format!("Result: {}None{}\n", "Some(".repeat(31), ")".repeat(31));
    for (value, expected) in [
        ("None".to_owned(), "Result: None\n".to_owned()),
        (inner_none, expected_inner_none),
        (full_some, expected_full_some),
    ] {
        let accepted = format!("fn main() -> {} {{ {value} }}", nested_type(32));
        f.write("src/main.mb", &accepted);
        for arguments in [
            &["build", "--core", "--output", "accepted-core.wasm"][..],
            &["build", "--output", "accepted-component.wasm"][..],
        ] {
            let build = f.run(arguments);
            assert!(build.status.success(), "{accepted}: {build:?}");
        }
        for output in [
            f.run(&["run"]),
            f.run(&["run", "accepted-core.wasm"]),
            f.run(&["run", "--engine", "wasmtime", "accepted-core.wasm"]),
            f.run(&["run", "--engine", "wasmtime", "accepted-component.wasm"]),
        ] {
            assert_eq!(output.status.code(), Some(0), "{accepted}: {output:?}");
            assert_eq!(output.stdout, expected.as_bytes(), "{accepted}: {output:?}");
            assert!(output.stderr.is_empty(), "{accepted}: {output:?}");
        }
    }

    f.write(
        "src/main.mb",
        format!("fn main() -> {} {{ None }}", nested_type(33)),
    );
    f.write("rejected.wasm", "existing artifact");
    let diagnostic = err(f.run(&["build", "--output", "rejected.wasm"]), "LE900");
    assert!(diagnostic.contains("at most 32 levels"), "{diagnostic}");
    assert_eq!(
        fs::read(f.0.join("rejected.wasm")).unwrap(),
        b"existing artifact"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_root_outcomes_match_source_and_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-outcome'\n[host.cli]\nentry='main::main'\n",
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
            &["build", "--core", "--output", "outcome-core.wasm"][..],
            &["build", "--output", "outcome.wasm"][..],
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
        let exec = f.run(&["run", "--engine", "wasmtime", "outcome.wasm"]);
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
fn component_outcomes_preserve_derived_error_fields_and_identity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-derived-error'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Derived: Error { pub stage: u16, pub observed: i64 }\nfn main() -> i32 ! Derived { Err(Derived { code: 17, stage: 3, observed: 4294967297 }) }\n",
    );
    let expected =
        "Result: Err(component-derived-error::main::Derived, code=17, stage=u16(3), observed=i64(4294967297))\n";
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected.as_bytes());
    for args in [
        &["build", "--core", "--output", "derived-core.wasm"][..],
        &["build", "--output", "derived-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    for (artifact, command) in [
        ("derived-core.wasm", "wasmtime"),
        ("derived-component.wasm", "wasmtime"),
    ] {
        let output = f.run(&["run", "--engine", command, artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("derived-component.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component");
    };
    let main = resolve.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "main" => Some(function),
            _ => None,
        })
        .unwrap();
    let Some(wit_parser::Type::Id(result)) = main.result else {
        panic!("expected result type");
    };
    let wit_parser::TypeDefKind::Result(result) = &resolve.types[result].kind else {
        panic!("expected result type");
    };
    let Some(wit_parser::Type::Id(error)) = result.err else {
        panic!("expected named Error record");
    };
    let wit_parser::TypeDefKind::Record(record) = &resolve.types[error].kind else {
        panic!("expected Error record");
    };
    assert_eq!(
        record
            .fields
            .iter()
            .map(|field| field.name.as_str())
            .collect::<Vec<_>>(),
        ["code", "stage", "observed"]
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_preserve_unit_enum_error_fields() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-enum-error'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Stage [ Queued, InFlight, Done ]\npub type Derived: Error { pub stage: Stage }\nfn main() -> i32 ! Derived { Err(Derived { code: 17, stage: Stage::InFlight }) }\n",
    );
    let expected =
        "Result: Err(component-enum-error::main::Derived, code=17, stage=enum(InFlight))\n";
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected.as_bytes());
    for args in [
        &["build", "--core", "--output", "enum-error-core.wasm"][..],
        &["build", "--output", "enum-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    for artifact in ["enum-error-core.wasm", "enum-error-component.wasm"] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("enum-error-component.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component");
    };
    let main = resolve.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "main" => Some(function),
            _ => None,
        })
        .unwrap();
    let Some(wit_parser::Type::Id(result)) = main.result else {
        panic!("expected named result");
    };
    let wit_parser::TypeDefKind::Result(result) = &resolve.types[result].kind else {
        panic!("expected result");
    };
    let Some(wit_parser::Type::Id(error)) = result.err else {
        panic!("expected named Error record");
    };
    let wit_parser::TypeDefKind::Record(fields) = &resolve.types[error].kind else {
        panic!("expected Error record");
    };
    let stage = fields
        .fields
        .iter()
        .find(|field| field.name == "stage")
        .unwrap();
    let wit_parser::Type::Id(stage) = stage.ty else {
        panic!("expected named WIT enum");
    };
    let wit_parser::TypeDefKind::Enum(cases) = &resolve.types[stage].kind else {
        panic!("expected WIT enum field");
    };
    assert_eq!(
        cases
            .cases
            .iter()
            .map(|case| case.name.as_str())
            .collect::<Vec<_>>(),
        ["queued", "in-flight", "done"]
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_preserve_primitive_payload_enum_error_fields() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-variant-error'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Stage [ Queued, InFlight(i32), Done(i32) ]\npub type Derived: Error { pub stage: Stage }\nfn main() -> i32 ! Derived { Err(Derived { code: 17, stage: Stage::InFlight(42) }) }\n",
    );
    let expected = "Result: Err(component-variant-error::main::Derived, code=17, stage=variant(InFlight, i32(42)))\n";
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected.as_bytes());
    for args in [
        &["build", "--core", "--output", "variant-error-core.wasm"][..],
        &["build", "--output", "variant-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    for artifact in ["variant-error-core.wasm", "variant-error-component.wasm"] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("variant-error-component.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component");
    };
    let main = resolve.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "main" => Some(function),
            _ => None,
        })
        .unwrap();
    let Some(wit_parser::Type::Id(result)) = main.result else {
        panic!("expected named result");
    };
    let wit_parser::TypeDefKind::Result(result) = &resolve.types[result].kind else {
        panic!("expected result");
    };
    let Some(wit_parser::Type::Id(error)) = result.err else {
        panic!("expected named Error record");
    };
    let wit_parser::TypeDefKind::Record(fields) = &resolve.types[error].kind else {
        panic!("expected Error record");
    };
    let stage = fields
        .fields
        .iter()
        .find(|field| field.name == "stage")
        .unwrap();
    let wit_parser::Type::Id(stage) = stage.ty else {
        panic!("expected named WIT variant");
    };
    let wit_parser::TypeDefKind::Variant(cases) = &resolve.types[stage].kind else {
        panic!("expected WIT variant field");
    };
    assert_eq!(
        cases
            .cases
            .iter()
            .map(|case| case.name.as_str())
            .collect::<Vec<_>>(),
        ["queued", "in-flight", "done"]
    );
    assert!(cases.cases[0].ty.is_none());
    assert_eq!(cases.cases[1].ty, Some(wit_parser::Type::S32));
    assert_eq!(cases.cases[2].ty, Some(wit_parser::Type::S32));
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_transfer_string_error_fields_and_clean_them_in_post_return() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-string-error'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Derived: Error { pub message: string, pub context: string }\nfn main() -> i32 ! Derived { Err(Derived { code: 17, message: \"Zoë 東京 🌍\".concat(\"\"), context: \"context\".concat(\"\") }) }\n",
    );
    let expected = "Result: Err(component-string-error::main::Derived, code=17, message=string(\"Zoë 東京 🌍\"), context=string(\"context\"))\n";
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected.as_bytes());
    for args in [
        &["build", "--core", "--output", "string-error-core.wasm"][..],
        &["build", "--output", "string-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    for (command, artifact) in [
        ("wasmtime", "string-error-core.wasm"),
        ("wasmtime", "string-error-component.wasm"),
    ] {
        let output = f.run(&["run", "--engine", command, artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("string-error-component.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&bytes).unwrap()
    else {
        panic!("expected component");
    };
    let main = resolve.worlds[world]
        .exports
        .values()
        .find_map(|item| match item {
            wit_parser::WorldItem::Function(function) if function.name == "main" => Some(function),
            _ => None,
        })
        .unwrap();
    let Some(wit_parser::Type::Id(result_id)) = main.result else {
        panic!("expected result type");
    };
    let wit_parser::TypeDefKind::Result(result) = &resolve.types[result_id].kind else {
        panic!("expected WIT result");
    };
    let Some(wit_parser::Type::Id(error_id)) = result.err else {
        panic!("expected named Error record");
    };
    let wit_parser::TypeDefKind::Record(error) = &resolve.types[error_id].kind else {
        panic!("expected Error record");
    };
    assert!(matches!(error.fields.as_slice(),
        [code, message, context]
            if code.name == "code"
                && message.name == "message"
                && message.ty == wit_parser::Type::String
                && context.name == "context"
                && context.ty == wit_parser::Type::String));

    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..256 {
        let mut results = [Val::Bool(false)];
        main.call(&mut store, &[], &mut results).unwrap();
        assert!(matches!(&results[0], Val::Result(Err(Some(error)))
            if matches!(error.as_ref(), Val::Record(fields)
                if matches!(fields.as_slice(), [
                    (code, Val::U32(17)),
                    (message, Val::String(text)),
                    (context, Val::String(context_text)),
                ] if code == "code" && message == "message" && text == "Zoë 東京 🌍"
                    && context == "context" && context_text == "context"))));
        main.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_transfer_nested_record_error_fields_and_clean_them_in_post_return() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-nested-error'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Detail { pub label: string, pub count: u16 }\npub type Derived: Error { pub detail: Detail, pub context: string }\nfn main() -> i32 ! Derived { let detail := Detail { label: \"Zoë 東京 🌍\".concat(\"\"), count: 4 }; Err(Derived { code: 17, detail: detail, context: \"context\".concat(\"\") }) }\n",
    );
    for args in [
        &["build", "--core", "--output", "nested-error-core.wasm"][..],
        &["build", "--output", "nested-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let expected = "Result: Err(component-nested-error::main::Derived, code=17, detail.label=string(\"Zoë 東京 🌍\"), detail.count=u16(4), context=string(\"context\"))\n";
    for artifact in ["nested-error-core.wasm", "nested-error-component.wasm"] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("nested-error-component.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..256 {
        let mut results = [Val::Bool(false)];
        main.call(&mut store, &[], &mut results).unwrap();
        assert!(matches!(&results[0], Val::Result(Err(Some(error)))
            if matches!(error.as_ref(), Val::Record(fields)
                if matches!(fields.as_slice(), [
                    (code, Val::U32(17)),
                    (detail, Val::Record(detail_fields)),
                    (context, Val::String(context_text)),
                ] if code == "code" && context == "context" && context_text == "context"
                    && matches!(detail_fields.as_slice(), [
                        (label, Val::String(text)),
                        (count, Val::U16(4)),
                    ] if label == "label" && text == "Zoë 東京 🌍" && count == "count")))));
        main.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_transfer_fixed_array_error_fields_and_clean_them_in_post_return() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-array-error'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "pub type Detail { pub label: string, pub count: u16 }\npub type Derived: Error { pub items: array<Detail, 2>, pub context: string }\nfn main() -> i32 ! Derived { let first := Detail { label: \"Zoë 東京 🌍\".concat(\"\"), count: 4 }; let second := Detail { label: \"again\".concat(\"\"), count: 5 }; let items := [first, second]; Err(Derived { code: 18, items: items, context: \"context\".concat(\"\") }) }\n",
    );
    for args in [
        &["build", "--core", "--output", "array-error-core.wasm"][..],
        &["build", "--output", "array-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let expected = "Result: Err(component-array-error::main::Derived, code=18, items.0.label=string(\"Zoë 東京 🌍\"), items.0.count=u16(4), items.1.label=string(\"again\"), items.1.count=u16(5), context=string(\"context\"))\n";
    for artifact in ["array-error-core.wasm", "array-error-component.wasm"] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("array-error-component.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..256 {
        let mut results = [Val::Bool(false)];
        main.call(&mut store, &[], &mut results).unwrap();
        assert!(matches!(&results[0], Val::Result(Err(Some(error)))
            if matches!(error.as_ref(), Val::Record(fields)
                if matches!(fields.as_slice(), [
                    (code, Val::U32(18)),
                    (items_name, Val::Tuple(items_value)),
                    (context, Val::String(context_text)),
                ] if code == "code" && items_name == "items" && context == "context" && context_text == "context"
                    && matches!(items_value.as_slice(), [
                        Val::Record(first), Val::Record(second),
                    ] if matches!(first.as_slice(), [(label, Val::String(text)), (count, Val::U16(4))]
                        if label == "label" && text == "Zoë 東京 🌍" && count == "count")
                        && matches!(second.as_slice(), [(label, Val::String(text)), (count, Val::U16(5))]
                            if label == "label" && text == "again" && count == "count"))))));
        main.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_transfer_primitive_list_error_fields_and_clean_them_in_post_return() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-list-error'\n[host.cli]\nentry='main::main'\nallocator='growable'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List;\npub type Detail { pub values: List<u32> }\npub type Derived: Error { pub detail: Detail }\nfn make_values() -> List<u32> { var values: List<u32> = []; values.push(10); values.push(20); values }\nfn main() -> i32 ! Derived { let values := make_values(); let detail := Detail { values: values }; Err(Derived { code: 12, detail: detail }) }\n",
    );
    for args in [
        &["build", "--core", "--output", "list-error-core.wasm"][..],
        &["build", "--output", "list-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let expected = "Result: Err(component-list-error::main::Derived, code=12, detail.values=list([u32(10), u32(20)]))\n";
    for artifact in ["list-error-core.wasm", "list-error-component.wasm"] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("list-error-component.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..256 {
        let mut results = [Val::Bool(false)];
        main.call(&mut store, &[], &mut results).unwrap();
        assert!(matches!(&results[0], Val::Result(Err(Some(error)))
            if matches!(error.as_ref(), Val::Record(fields)
                if matches!(fields.as_slice(), [
                    (code, Val::U32(12)),
                    (detail_name, Val::Record(detail)),
                ] if code == "code" && detail_name == "detail"
                    && matches!(detail.as_slice(), [
                        (values_name, Val::List(values)),
                    ] if values_name == "values"
                        && matches!(values.as_slice(), [Val::U32(10), Val::U32(20)]))))));
        main.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_transfer_string_list_error_fields_and_clean_them_in_post_return() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-string-list-error'\n[host.cli]\nentry='main::main'\nallocator='growable'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List;\npub type Detail { pub labels: List<string> }\npub type Derived: Error { pub detail: Detail }\nfn make_labels() -> List<string> { var labels: List<string> = []; labels.push(\"Zoë 東京 🌍\"); labels.push(\"second\"); labels }\nfn main() -> i32 ! Derived { let labels := make_labels(); let detail := Detail { labels: labels }; Err(Derived { code: 19, detail: detail }) }\n",
    );
    for args in [
        &["build", "--core", "--output", "string-list-error-core.wasm"][..],
        &["build", "--output", "string-list-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let expected = "Result: Err(component-string-list-error::main::Derived, code=19, detail.labels=list([string(\"Zoë 東京 🌍\"), string(\"second\")]))\n";
    for artifact in [
        "string-list-error-core.wasm",
        "string-list-error-component.wasm",
    ] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("string-list-error-component.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..256 {
        let mut results = [Val::Bool(false)];
        main.call(&mut store, &[], &mut results).unwrap();
        assert!(matches!(&results[0], Val::Result(Err(Some(error)))
            if matches!(error.as_ref(), Val::Record(fields)
                if matches!(fields.as_slice(), [
                    (code, Val::U32(19)),
                    (detail_name, Val::Record(detail)),
                ] if code == "code" && detail_name == "detail"
                    && matches!(detail.as_slice(), [
                        (labels_name, Val::List(labels)),
                    ] if labels_name == "labels"
                        && matches!(labels.as_slice(), [
                            Val::String(first), Val::String(second),
                        ] if first == "Zoë 東京 🌍" && second == "second"))))));
        main.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_outcomes_transfer_nested_string_lists_and_clean_them_in_post_return() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-nested-string-list-error'\n[host.cli]\nentry='main::main'\nallocator='growable'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List;\npub type Detail { pub rows: List<List<string>> }\npub type Derived: Error { pub detail: Detail }\nfn make_rows() -> List<List<string>> { var row: List<string> = []; row.push(\"nested 🌍\"); var rows: List<List<string>> = []; rows.push(row); rows }\nfn main() -> i32 ! Derived { let rows := make_rows(); let detail := Detail { rows: rows }; Err(Derived { code: 29, detail: detail }) }\n",
    );
    for args in [
        &["build", "--core", "--output", "nested-list-error-core.wasm"][..],
        &["build", "--output", "nested-list-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let expected = "Result: Err(component-nested-string-list-error::main::Derived, code=29, detail.rows=list([list([string(\"nested 🌍\")])]))\n";
    for artifact in [
        "nested-list-error-core.wasm",
        "nested-list-error-component.wasm",
    ] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("nested-list-error-component.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..256 {
        let mut results = [Val::Bool(false)];
        main.call(&mut store, &[], &mut results).unwrap();
        assert!(matches!(&results[0], Val::Result(Err(Some(error)))
            if matches!(error.as_ref(), Val::Record(fields)
                if matches!(fields.as_slice(), [
                    (code, Val::U32(29)),
                    (detail_name, Val::Record(detail)),
                ] if code == "code" && detail_name == "detail"
                    && matches!(detail.as_slice(), [
                        (rows_name, Val::List(rows)),
                    ] if rows_name == "rows"
                        && matches!(rows.as_slice(), [Val::List(row)]
                            if matches!(row.as_slice(), [Val::String(text)] if text == "nested 🌍")))))));
        main.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_error_lists_support_sixteen_levels_and_clean_recursive_storage() {
    use wasmtime::component::Val;

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-deep-list-error'\n[host.cli]\nentry='main::main'\nallocator='growable'\n",
    );
    let mut list_type = "List<string>".to_owned();
    let mut body =
        "var values_1: List<string> = []; values_1.push(\"depth sixteen 🌍\"); ".to_owned();
    let mut variable = "values_1".to_owned();
    for depth in 2..=16 {
        list_type = format!("List<{list_type}>");
        let next = format!("values_{depth}");
        body.push_str(&format!(
            "var {next}: {list_type} = []; {next}.push({variable}); "
        ));
        variable = next;
    }
    let source = format!(
        "use alloc::List; pub type Detail {{ pub values: {list_type} }} pub type Derived: Error {{ pub detail: Detail }} fn make_values() -> {list_type} {{ {body} {variable} }} fn main() -> i32 ! Derived {{ let values := make_values(); let detail := Detail {{ values: values }}; Err(Derived {{ code: 31, detail: detail }}) }}"
    );
    f.write("src/main.mb", &source);
    for args in [
        &["build", "--core", "--output", "deep-list-error-core.wasm"][..],
        &["build", "--output", "deep-list-error-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }

    let mut expected_value = "string(\"depth sixteen 🌍\")".to_owned();
    for _ in 0..16 {
        expected_value = format!("list([{expected_value}])");
    }
    let expected = format!(
        "Result: Err(component-deep-list-error::main::Derived, code=31, detail.values={expected_value})\n"
    );
    for artifact in [
        "deep-list-error-core.wasm",
        "deep-list-error-component.wasm",
    ] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    let bytes = fs::read(f.0.join("deep-list-error-component.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let main = instance.get_func(&mut store, "main").unwrap();
    for _ in 0..64 {
        let mut results = [Val::Bool(false)];
        main.call(&mut store, &[], &mut results).unwrap();
        main.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn library_component_outcomes_preserve_derived_error_fields_and_identity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='library-derived-error'\n[host.cli]\nentry='main::main'\nallocator='growable'\n[exports]\nchecked='main::checked'\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List;\npub type Phase [ Waiting, Running(i64), Finished(i64) ]\npub type Derived: Error { pub stage: u16, pub observed: i64, pub phase: Phase, pub message: string, pub labels: List<string>, pub nested: List<List<string>> }\npub fn checked() -> i32 ! Derived { var labels: List<string> = []; labels.push(\"library 🌍\"); var row: List<string> = []; row.push(\"nested library\"); var nested: List<List<string>> = []; nested.push(row); Err(Derived { code: 23, stage: 5, observed: 8589934593, phase: Phase::Running(4294967297), message: \"checked 🌍\".concat(\"\"), labels: labels, nested: nested }) }\nfn main() {}\n",
    );
    for args in [
        &["build", "--core", "--lib", "--output", "derived-core.wasm"][..],
        &["build", "--lib", "--output", "derived-component.wasm"][..],
    ] {
        let build = f.run(args);
        assert!(build.status.success(), "{args:?}: {build:?}");
    }
    let expected = "Result: Err(library-derived-error::main::Derived, code=23, stage=u16(5), observed=i64(8589934593), phase=variant(Running, i64(4294967297)), message=string(\"checked 🌍\"), labels=list([string(\"library 🌍\")]), nested=list([list([string(\"nested library\")])]))\n";
    for (artifact, entry) in [
        ("derived-core.wasm", "checked"),
        ("derived-component.wasm", "checked"),
    ] {
        let output = f.run(&["run", "--engine", "wasmtime", artifact, "--entry", entry]);
        assert!(output.status.success(), "{artifact}: {output:?}");
        assert_eq!(output.stdout, expected.as_bytes(), "{artifact}");
        assert!(output.stderr.is_empty(), "{artifact}: {output:?}");
    }

    use wasmtime::component::Val;
    let bytes = fs::read(f.0.join("derived-component.wasm")).unwrap();
    let engine = wasmtime::Engine::default();
    let component = wasmtime::component::Component::new(&engine, &bytes).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = wasmtime::component::Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let checked = instance.get_func(&mut store, "checked").unwrap();
    for _ in 0..256 {
        let mut results = [Val::Bool(false)];
        checked.call(&mut store, &[], &mut results).unwrap();
        assert!(matches!(&results[0], Val::Result(Err(Some(error)))
            if matches!(error.as_ref(), Val::Record(fields)
                if matches!(fields.as_slice(), [
                    (code, Val::U32(23)),
                    (stage, Val::U16(5)),
                    (observed, Val::S64(8589934593)),
                    (phase, Val::Variant(phase_value, Some(phase_payload))),
                    (message, Val::String(text)),
                    (labels, Val::List(labels_value)),
                    (nested, Val::List(nested_value)),
                ] if code == "code" && stage == "stage" && observed == "observed"
                    && phase == "phase" && phase_value == "running"
                    && matches!(phase_payload.as_ref(), Val::S64(4294967297))
                    && message == "message" && text == "checked 🌍" && labels == "labels"
                    && matches!(labels_value.as_slice(), [Val::String(label)] if label == "library 🌍")
                    && nested == "nested"
                    && matches!(nested_value.as_slice(), [Val::List(row)]
                        if matches!(row.as_slice(), [Val::String(label)] if label == "nested library"))))));
        checked.post_return(&mut store).unwrap();
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_optional_root_outcomes_match_source_and_core() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-optional-outcome'\n[host.cli]\nentry='main::main'\n",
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
            &["build", "--core", "--output", "core.wasm"][..],
            &["build", "--output", "optional.wasm"][..],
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
        let component = f.run(&["run", "--engine", "wasmtime", "optional.wasm"]);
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
        "[package]\nname='component-char-outcome'\n[host.cli]\nentry='main::main'\n",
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
            &["build", "--core", "--output", "core.wasm"][..],
            &["build", "--output", "component.wasm"][..],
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
        let component = f.run(&["run", "component.wasm"]);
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
        "[package]\nname='component-outcome-trap'\n[host.cli]\nentry='main::main'\n",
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
            &["build", "--core", "--output", "core.wasm"][..],
            &["build", "--output", "component.wasm"][..],
        ] {
            let out = f.run(args);
            assert!(out.status.success(), "{source}: {out:?}");
        }
        let core = f.run(&["run", "core.wasm"]);
        let component = f.run(&["run", "component.wasm"]);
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
        "[package]\nname='component-outcome-reuse'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/outcome/i32_err.mb"),
    );
    let build = f.run(&["build", "--output", "outcome.wasm"]);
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
    let output = f.run(&["run", "--engine", "wasmtime", "duplicate.wasm"]);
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
        "[package]\nname='component-option-gates'\n[host.cli]\nentry='main::main'\n",
    );
    for source in [
        include_str!("../fixtures/cli/components/gates/nominal_option.mb"),
        include_str!("../fixtures/cli/components/gates/nominal_option_outcome.mb"),
        include_str!("../fixtures/cli/components/gates/array_option.mb"),
    ] {
        f.write("src/main.mb", source);
        f.write("component.wasm", "preserve this artifact");
        let result = f.run(&["build", "--output", "component.wasm"]);
        assert!(!result.status.success(), "{source}: {result:?}");
        let stderr = String::from_utf8_lossy(&result.stderr);
        assert!(
            stderr.contains("LE900") || stderr.contains("PE006"),
            "{source}: {stderr}"
        );
        assert!(
            stderr.replace('\\', "/").contains("src/main.mb:1:"),
            "{source}: {stderr}"
        );
        assert_eq!(
            fs::read(f.0.join("component.wasm")).unwrap(),
            b"preserve this artifact"
        );
    }
    let over_depth = (0..33).fold("i32".to_owned(), |ty, _| format!("({ty})?"));
    let source = format!("fn main() -> {over_depth} {{ None }}");
    f.write("src/main.mb", &source);
    f.write("component.wasm", "preserve this artifact");
    let result = f.run(&["build", "--output", "component.wasm"]);
    assert!(!result.status.success(), "{source}: {result:?}");
    let stderr = String::from_utf8_lossy(&result.stderr);
    assert!(stderr.contains("at most 32 levels"), "{stderr}");
    assert!(
        stderr.replace('\\', "/").contains("src/main.mb:1:"),
        "{stderr}"
    );
    assert_eq!(
        fs::read(f.0.join("component.wasm")).unwrap(),
        b"preserve this artifact"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn component_standalone_option_reuses_result_cell_on_one_instance() {
    use wasmtime::component::Val;
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='component-option-reuse'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/components/option/i32_some.mb"),
    );
    let build = f.run(&["build", "--output", "option.wasm"]);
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

#[test]
fn aggregate_application_results_agree_across_engines() {
    let f = Fixture::new("aggregate-entry");
    f.write(
        "project.toml",
        "[package]\nname='values'\n[host.cli]\nentry='main::main'\n",
    );
    for (source, expected) in [
        (
            "pub fn main() -> (i32, bool) { (42,true) }",
            "tuple([i32(42), bool(true)])",
        ),
        (
            "pub fn main() -> array<i32, 2> { [42,7] }",
            "tuple([i32(42), i32(7)])",
        ),
        (
            "pub fn main() -> List<u32> { let xs: List<u32> = [42,7]; xs }",
            "list([u32(42), u32(7)])",
        ),
        (
            "pub type Point { pub x: i32 } pub fn main() -> Point { Point { x:42 } }",
            "record(x=i32(42))",
        ),
        (
            "pub type State [Idle, Busy] pub fn main() -> State { State::Busy }",
            "enum(busy)",
        ),
        (
            "pub type State [Idle, Busy(i32)] pub fn main() -> State { State::Busy(42) }",
            "variant(busy, i32(42))",
        ),
    ] {
        f.write("src/main.mb", source);
        for args in [
            &["run"][..],
            #[cfg(feature = "wasmtime")]
            &["run", "--engine", "wasmtime"][..],
        ] {
            let out = f.run(args);
            assert!(out.status.success(), "{source}: {out:?}");
            assert_eq!(
                String::from_utf8(out.stdout).unwrap(),
                format!("Result: {expected}\n")
            );
        }
        #[cfg(feature = "wasmtime")]
        {
            let build = f.run(&["build", "--output", "values.wasm"]);
            assert!(build.status.success(), "{source}: {build:?}");
            let out = f.run(&["run", "--engine", "wasmtime", "values.wasm"]);
            assert!(out.status.success(), "{source}: {out:?}");
            assert_eq!(
                String::from_utf8(out.stdout).unwrap(),
                format!("Result: {expected}\n")
            );
        }
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn nested_owned_row_lists_round_trip_and_release_in_fixed_memory() {
    use wasmtime::component::{Component, Linker, Val};
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        include_str!("../../../../benchmarks/row-transfer/project.toml"),
    );
    f.write(
        "src/main.mb",
        include_str!("../../../../benchmarks/row-transfer/src/main.mb"),
    );
    let build = f.run(&["build", "--lib", "--output", "cargo.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let engine = wasmtime::Engine::default();
    let component = Component::from_file(&engine, f.0.join("cargo.wasm")).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    let sample = instance.get_func(&mut store, "sample").unwrap();
    let forward = instance.get_func(&mut store, "forward").unwrap();
    let batch = instance.get_func(&mut store, "batch").unwrap();
    let count = instance.get_func(&mut store, "count").unwrap();
    let lot = Val::Record(vec![
        ("label".into(), Val::String("湾 A".into())),
        ("units".into(), Val::U32(42)),
    ]);
    let row = Val::Record(vec![
        ("dock".into(), Val::U8(7)),
        ("price".into(), Val::Float64(2.5)),
        ("lots".into(), Val::List(vec![lot])),
        (
            "tags".into(),
            Val::List(vec![Val::String("one".into()), Val::String("two".into())]),
        ),
    ]);
    let rows = Val::List(vec![row.clone()]);
    let value = Val::Record(vec![("rows".into(), rows.clone())]);
    let many = Val::List(vec![row; 3]);
    let mut result = [Val::U32(0)];
    for i in 0..1024 {
        sample.call(&mut store, &[], &mut result).unwrap();
        assert_eq!(result[0], value);
        sample.post_return(&mut store).unwrap();
        let input = if i % 2 == 0 {
            &many
        } else {
            &Val::List(vec![])
        };
        forward
            .call(&mut store, std::slice::from_ref(input), &mut result)
            .unwrap();
        assert_eq!(&result[0], input);
        forward.post_return(&mut store).unwrap();
        batch
            .call(&mut store, std::slice::from_ref(&value), &mut result)
            .unwrap();
        assert_eq!(result[0], value);
        batch.post_return(&mut store).unwrap();
        count
            .call(&mut store, std::slice::from_ref(&value), &mut result)
            .unwrap();
        assert_eq!(result[0], Val::U32(42));
        count.post_return(&mut store).unwrap();
    }
    let wit = fs::read_to_string(f.0.join("cargo.wit")).unwrap();
    wit_parser::Resolve::default()
        .push_str("cargo.wit", &wit)
        .unwrap();
}

#[test]
#[cfg(feature = "wasmtime")]
fn dense_and_padded_row_lists_preserve_values_across_repeated_returns() {
    use wasmtime::component::{Component, Linker, Val};
    let f = Fixture::new("row-layouts");
    f.write("project.toml", "[package]\nname='layout'\n[host.cli]\nallocator='fixed'\nfixed_heap_pages=2\n[exports]\ndense='main::dense'\npadded='main::padded'\n");
    f.write(
        "src/main.mb",
        "pub type Pair { pub a:u32, pub b:i32 }
        pub type Dense { pub pair:Pair, pub tag:u32 }
        pub type Padded { pub tag:u8, pub price:f64 }
        pub fn dense(rows:List<Dense>) -> List<Dense> { rows }
        pub fn padded(rows:List<Padded>) -> List<Padded> { rows }",
    );
    let build = f.run(&["build", "--lib", "--output", "layout.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let engine = wasmtime::Engine::default();
    let component = Component::from_file(&engine, f.0.join("layout.wasm")).unwrap();
    let mut store = wasmtime::Store::new(&engine, ());
    let instance = Linker::new(&engine)
        .instantiate(&mut store, &component)
        .unwrap();
    for name in ["dense", "padded"] {
        let func = instance.get_func(&mut store, name).unwrap();
        let rows = Val::List(
            (0..256)
                .map(|i| {
                    if name == "dense" {
                        let pair = Val::Record(vec![
                            ("a".into(), Val::U32(u32::MAX - i)),
                            ("b".into(), Val::S32(-(i as i32))),
                        ]);
                        Val::Record(vec![("pair".into(), pair), ("tag".into(), Val::U32(i))])
                    } else {
                        Val::Record(vec![
                            ("tag".into(), Val::U8(i as u8)),
                            ("price".into(), Val::Float64(i as f64 + 0.5)),
                        ])
                    }
                })
                .collect(),
        );
        let mut result = [Val::U32(0)];
        for input in [Val::List(vec![]), rows] {
            for _ in 0..64 {
                func.call(&mut store, std::slice::from_ref(&input), &mut result)
                    .unwrap();
                assert_eq!(result[0], input);
                func.post_return(&mut store).unwrap();
            }
        }
    }
}
