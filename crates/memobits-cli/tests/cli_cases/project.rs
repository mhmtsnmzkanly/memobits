use super::{err, Fixture};
use std::{fs, path::PathBuf};

#[test]
fn inventory_is_sorted_and_does_not_compile_sources() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='demo'\nversion='1.2'\n[host.cli]\nentry='main::run'\n[exports]\nZed='z::Zed'\nAlpha='a::Alpha'\n");
    f.write("src/z.mb", "not valid source syntax");
    f.write("src/a/b.mb", "");
    f.write("src/ignored.txt", "");
    let output = f.run(&["project"]);
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains(
        "Package: demo\nHost profile: cli (import-free)\nVersion: 1.2\nEntry: main::run\n"
    ));
    assert!(text.contains("Exports (2):\n  Alpha -> a::Alpha\n  Zed -> z::Zed\n"));
    assert!(text.contains(&format!(
        "Modules (2):\n  a::b -> {}\n  z -> z.mb\n",
        PathBuf::from("a").join("b.mb").display()
    )));
    assert_eq!(text.as_bytes(), f.run(&["project"]).stdout);
}

#[test]
fn local_lock_refresh_check_and_locked_build_validate_package_inputs() {
    let f = Fixture::new("memobits-cli-lock");
    f.write(
        "project.toml",
        "[package]\nname='demo'\nversion='1.0.0'\n[host.cli]\nentry='main::run'\n",
    );
    f.write("src/main.mb", "fn run() -> i32 { 42 }\n");

    let missing = f.run(&["build", "--core", "--locked"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(String::from_utf8_lossy(&missing.stderr).contains("requires memobits.lock"));

    let refresh = f.run(&["lock"]);
    assert!(refresh.status.success(), "{refresh:?}");
    assert!(f.0.join("memobits.lock").is_file());
    assert!(f.run(&["lock", "--check"]).status.success());
    assert!(f.run(&["run", "--locked"]).status.success());
    assert!(f.run(&["test", "--locked"]).status.success());
    let build = f.run(&["build", "--core", "--locked", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");

    f.write("src/main.mb", "fn run() -> i32 { 43 }\n");
    let stale = f.run(&["build", "--core", "--locked"]);
    assert!(!stale.status.success(), "{stale:?}");
    assert!(String::from_utf8_lossy(&stale.stderr).contains("does not match"));
    assert!(!f.run(&["run", "--locked"]).status.success());
    assert!(!f.run(&["test", "--locked"]).status.success());
    assert!(!f.run(&["lock", "--check"]).status.success());
    assert!(f.run(&["lock"]).status.success());
    assert!(f.run(&["build", "--core", "--locked"]).status.success());
}

#[test]
fn stale_lock_precedes_isolated_source_compilation() {
    let f = Fixture::new("mb-lock-before-package");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\n\
         [dependencies.lib]\ntype='source'\npath='lib'\nimport=[]\nmemory='isolated'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { lib::answer() }");
    f.write(
        "lib/project.toml",
        "[package]\nname='common'\n[exports]\nanswer='api::answer'\n",
    );
    f.write("lib/src/api.mb", "pub fn answer() -> i32 { 42 }");
    assert!(f.run(&["lock"]).status.success());
    let build = ["build", "--core", "--locked", "--output", "app.wasm"];
    let ok = f.run(&build);
    assert!(ok.status.success(), "{ok:?}");
    let original = fs::read(f.0.join("app.wasm")).unwrap();

    // Graph construction can still validate the public declaration. Its body
    // must not be compiled until the lock covers this new source revision.
    f.write("lib/src/api.mb", "pub fn answer() -> i32 { false }");
    for command in [&build[..], &["check"], &["run", "--locked"], &["test"]] {
        let out = f.run(command);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{command:?}: {out:?}");
        assert!(stderr.contains("memobits.lock does not match"), "{stderr}");
        assert!(!stderr.contains("TE002"), "{stderr}");
    }
    assert!(f.run(&["lock"]).status.success());
    let out = f.run(&build);
    assert!(!out.status.success(), "{out:?}");
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("TE002"),
        "{out:?}"
    );
    assert_eq!(fs::read(f.0.join("app.wasm")).unwrap(), original);
}

#[cfg(unix)]
#[test]
fn only_isolated_source_builds_create_a_temporary_workspace() {
    let f = Fixture::new("mb-source-workspace");
    f.write("src/main.mb", "fn main() -> i32 { lib::answer() }");
    f.write(
        "lib/project.toml",
        "[package]\nname='common'\n[exports]\nanswer='api::answer'\n",
    );
    f.write("lib/src/api.mb", "pub fn answer() -> i32 { 42 }");
    let tmp = f.0.join("missing").join("temp");
    let run = || {
        std::process::Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&f.0)
            .env("TMPDIR", &tmp)
            .arg("run")
            .output()
            .unwrap()
    };
    for memory in ["internal", "isolated"] {
        f.write(
            "project.toml",
            format!(
                "[package]\nname='app'\n[host.cli]\nentry='main::main'\n\
                 [dependencies.lib]\ntype='source'\npath='lib'\nimport=[]\nmemory='{memory}'\n"
            ),
        );
        let out = run();
        assert!(out.status.success(), "{memory}: {out:?}");
        assert_eq!(out.stdout, b"Result: i32(42)\n");
        if memory == "internal" {
            assert!(!tmp.exists());
        } else {
            assert_eq!(fs::read_dir(&tmp).unwrap().count(), 0);
            // Fail in the root after the package has written its sidecars.
            f.write("src/main.mb", "fn main() -> i32 { false }");
            let failed = run();
            assert!(!failed.status.success());
            assert!(String::from_utf8_lossy(&failed.stderr).contains("TE002"));
            assert_eq!(fs::read_dir(&tmp).unwrap().count(), 0);
        }
    }
}

#[test]
fn override_uses_manifest_parent_for_sources() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "nested/custom.toml",
        "[package]\nname='override'\nsrc='code'\n[host.cli]\nentry='main::run'\n",
    );
    f.write("nested/code/main.mb", "");
    let output = f.run(&["project", "--project", "nested/custom.toml"]);
    assert!(output.status.success());
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .contains("Modules (1):\n  main -> main.mb\n"));
    let path = f.0.join("nested/custom.toml");
    assert!(f
        .run(&["project", "--project", path.to_str().unwrap()])
        .status
        .success());
}

#[test]
fn typed_project_failures_have_stable_codes() {
    let f = Fixture::new("memobits-cli");
    err(f.run(&["project"]), "PE001");
    f.write("project.toml", "this is not TOML");
    err(f.run(&["project"]), "PE002");
    f.write(
        "project.toml",
        "[package]\nname=''\n[host.cli]\nentry='main::run'\n",
    );
    err(f.run(&["project"]), "PE003");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='main::run'\n",
    );
    err(f.run(&["project"]), "PE001");
    f.write("src/not-valid.mb", "");
    err(f.run(&["project"]), "PE003");
}

#[test]
fn local_source_dependency_cycles_fail_before_build_output_is_replaced() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.dep]\ntype='source'\npath='dep'\nimport=[]\n",
    );
    f.write(
        "dep/project.toml",
        "[package]\nname='dep'\n[host.cli]\nentry='main::run'\n\
         [dependencies.app]\ntype='source'\npath='../'\nimport=[]\n",
    );
    f.write("src/main.mb", "fn run() {}\n");
    f.write("dep/src/main.mb", "fn run() {}\n");
    for args in [
        &["project"][..],
        &["build", "--core", "--output", "app.wasm"][..],
    ] {
        f.write("app.wasm", "existing artifact");
        let output = f.run(args);
        assert!(!output.status.success(), "{args:?}: {output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("package dependency cycle"),
            "{args:?}: {output:?}"
        );
        assert_eq!(
            fs::read(f.0.join("app.wasm")).unwrap(),
            b"existing artifact"
        );
    }
}

#[test]
fn source_dependency_export_resolves_and_runs_through_its_alias() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\nimport=['api::answer']\n",
    );
    f.write(
        "src/main.mb",
        "use geometry::answer;\nfn run() -> i32 { answer() }\n",
    );
    f.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\n[host.cli]\nentry='api::answer'\n\
         [exports]\nanswer='api::answer'\n",
    );
    f.write("geometry/src/api.mb", "pub fn answer() -> i32 { 42 }\n");

    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\nimport=['api::answer']\n",
    );
    f.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\n[host.cli]\nentry='api::answer'\n\
         [exports]\nanswer='api::answer'\n",
    );
    f.write(
        "geometry/src/api.mb",
        "pub fn answer() -> i32 { 42 }\npub fn hidden() -> i32 { 0 }\n",
    );
    f.write(
        "src/main.mb",
        "use geometry::hidden;\nfn run() -> i32 { hidden() }\n",
    );
    let output = f.run(&["check"]);
    assert!(!output.status.success(), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("unresolved name 'hidden'"),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn source_dependency_public_types_keep_their_package_identity() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\n\
         import=['api::Point', 'api::make_point']\n",
    );
    f.write(
        "src/main.mb",
        "use geometry::Point;\nuse geometry::make_point;\n\
         fn run() -> i32 { let point := make_point(); point.value }\n",
    );
    f.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\n[host.cli]\nentry='api::make_point'\n\
         [exports]\nPoint='api::Point'\nmake_point='api::make_point'\n",
    );
    f.write(
        "geometry/src/api.mb",
        "pub type Point { pub value: i32 }\n\
         pub fn make_point() -> Point { Point { value: 42 } }\n",
    );

    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let first = f.run(&["build", "--core", "--output", "first.wasm"]);
    assert!(first.status.success(), "{first:?}");
    let second = f.run(&["build", "--core", "--output", "second.wasm"]);
    assert!(second.status.success(), "{second:?}");
    let first_bytes = fs::read(f.0.join("first.wasm")).unwrap();
    assert_eq!(first_bytes, fs::read(f.0.join("second.wasm")).unwrap());
    let artifact = f.run(&["run", "first.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");
}

#[test]
fn transitive_source_exports_resolve_within_the_declaring_package_namespace() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.geometry]\ntype='source'\npath='geometry'\nimport=['api::answer']\n",
    );
    f.write(
        "src/main.mb",
        "use geometry::answer;\nfn run() -> i32 { answer() }\n",
    );
    f.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\n[host.cli]\nentry='api::answer'\n\
         [exports]\nanswer='api::answer'\n\
         [dependencies.units]\ntype='source'\npath='../units'\nimport=['api::count']\n",
    );
    f.write(
        "geometry/src/api.mb",
        "use units::count;\npub fn answer() -> i32 { count() }\n",
    );
    f.write(
        "units/project.toml",
        "[package]\nname='units'\n[host.cli]\nentry='api::count'\n\
         [exports]\ncount='api::count'\n",
    );
    f.write("units/src/api.mb", "pub fn count() -> i32 { 42 }\n");

    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");
    assert!(
        output.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let first = f.run(&["build", "--core", "--output", "first.wasm"]);
    assert!(first.status.success(), "{first:?}");
    let artifact = f.run(&["run", "first.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, b"Result: i32(42)\n");
}

#[test]
fn library_build_emits_versioned_package_interface_metadata() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='math'\nversion='1.2.3'\n\
         [exports]\nadd='api::add'\n",
    );
    f.write(
        "src/api.mb",
        "pub fn add(left: i32, ignored: (), right: i32) -> i32 { left + right }\n",
    );
    let output = f.run(&["build", "--core", "--lib", "--output", "math.wasm"]);
    assert!(output.status.success(), "{output:?}");
    let wasm = fs::read(f.0.join("math.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&wasm).unwrap();
    interface.validate_wasm(&wasm).unwrap();
    assert_eq!(interface.package.name, "math");
    assert_eq!(interface.package.version.as_deref(), Some("1.2.3"));
    assert_eq!(interface.exports.len(), 1);
    assert_eq!(interface.exports[0].alias, "add");
    assert_eq!(interface.exports[0].target, "api::add");
    assert_eq!(
        interface.format_version,
        memobits_package_abi::FORMAT_VERSION
    );
    assert_eq!(
        interface.exports[0].signature.parameters,
        [
            memobits_package_abi::Parameter {
                access: memobits_package_abi::ParameterAccess::Owned,
                ty: memobits_package_abi::ValueType::I32,
            },
            memobits_package_abi::Parameter {
                access: memobits_package_abi::ParameterAccess::Owned,
                ty: memobits_package_abi::ValueType::Unit,
            },
            memobits_package_abi::Parameter {
                access: memobits_package_abi::ParameterAccess::Owned,
                ty: memobits_package_abi::ValueType::I32,
            },
        ]
    );
    assert_eq!(
        interface.exports[0].signature.result,
        Some(memobits_package_abi::ValueType::I32)
    );
}

#[test]
fn binary_package_string_and_record_boundary_copies_owned_values_for_both_engines() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\necho='api::echo'\nhas_prefix='api::has_prefix'\nroundtrip='api::roundtrip'\nPoint='api::Point'\n",
    );
    f.write(
        "codec/src/api.mb",
        "pub type Point { pub x: i32, pub label: string, }\npub fn roundtrip(point: Point) -> Point { point }\npub fn echo(value: string) -> string { value }\npub fn has_prefix(value: string) -> bool { value.starts_with(\"é\") }\n",
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(
        interface.format_version,
        memobits_package_abi::FORMAT_VERSION
    );
    let echo = interface
        .exports
        .iter()
        .find(|export| export.alias == "echo")
        .unwrap();
    assert_eq!(
        echo.signature.parameters[0].ty,
        memobits_package_abi::ValueType::String
    );
    assert_eq!(
        echo.signature.result,
        Some(memobits_package_abi::ValueType::String)
    );

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo', 'api::has_prefix', 'api::roundtrip', 'api::Point']\n",
    );
    f.write(
        "src/main.mb",
        "use codec::{echo, has_prefix, roundtrip, Point};\nfn run() -> i32 { let first: string = echo(\"Aé🙂\"); let second: string = echo(\"β\"); let empty: string = echo(\"\"); let moved: string = echo(\"A\".concat(\"é\")); let point: Point = roundtrip(Point { x: 40, label: \"from binary\" }); if first.starts_with(\"Aé🙂\") && second.starts_with(\"β\") && empty.starts_with(\"\") && moved.starts_with(\"Aé\") && has_prefix(\"é🙂\") && point.x == 40 && point.label.starts_with(\"from binary\") { 42 } else { 0 } }\n",
    );

    for args in [
        &(["run"] as [&str; 1])[..],
        &["build", "--core", "--output", "bundled.wasm"][..],
    ] {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
    }
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n", "{bundled_run:?}");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo', 'api::has_prefix', 'api::roundtrip', 'api::Point']\nexternal=true\n",
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let external_run = f.run(&["run", "external.wasm"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_enum_boundary_copies_only_active_owned_payload_for_both_engines() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nroundtrip='api::roundtrip'\nMessage='api::Message'\n",
    );
    f.write(
        "codec/src/api.mb",
        "pub type Message [ Empty, Text(string), Count(i32), Pair(string, i32) ]\npub fn roundtrip(value: Message) -> Message { value }\n",
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(interface.enums.len(), 1);
    assert_eq!(interface.enums[0].variants.len(), 4);

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::roundtrip', 'api::Message']\n",
    );
    f.write(
        "src/main.mb",
        "use codec::{roundtrip, Message};\nfn run() -> i32 { let empty: Message = roundtrip(Message::Empty); let text: Message = roundtrip(Message::Text(\"owned text\")); let count: Message = roundtrip(Message::Count(40)); let pair: Message = roundtrip(Message::Pair(\"pair text\", 2)); if match empty { Message::Empty => true, _ => false } && match text { Message::Text(value) => value.starts_with(\"owned text\"), _ => false } && match count { Message::Count(value) => value == 40, _ => false } && match pair { Message::Pair(value, count) => value.starts_with(\"pair text\") && count == 2, _ => false } { 42 } else { 0 } }\n",
    );

    for args in [
        &(["run"] as [&str; 1])[..],
        &["build", "--core", "--output", "bundled.wasm"][..],
    ] {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
    }
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::roundtrip', 'api::Message']\nexternal=true\n",
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let external_run = f.run(&["run", "external.wasm"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_fixed_arrays_cross_the_boundary_with_canonical_element_stride() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nroundtrip='api::roundtrip'\nsum='api::sum'\nwith_record='api::with_record'\nRecord='api::Record'\n",
    );
    f.write(
        "codec/src/api.mb",
        "pub type Record { pub values: array<i32, 3> }\npub fn roundtrip(labels: array<string, 2>) -> array<string, 2> { labels }\npub fn sum(values: array<i32, 3>) -> i32 { values[0] + values[1] + values[2] }\npub fn with_record(value: Record) -> Record { value }\n",
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(
        interface.format_version,
        memobits_package_abi::FORMAT_VERSION
    );
    assert!(matches!(
        interface
            .exports
            .iter()
            .find(|export| export.alias == "roundtrip")
            .unwrap()
            .signature
            .result,
        Some(memobits_package_abi::ValueType::Array { length: 2, .. })
    ));

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::roundtrip', 'api::sum', 'api::with_record', 'api::Record']\n",
    );
    f.write(
        "src/main.mb",
        "use codec::{roundtrip, sum, with_record, Record};\nfn run() -> i32 { let labels: array<string, 2> = roundtrip([\"north\", \"south\"]); let record: Record = with_record(Record { values: [20, 22, 0] }); if labels[0].starts_with(\"north\") && labels[1].starts_with(\"south\") && sum([20, 22, 0]) == 42 && record.values[0] + record.values[1] == 42 { 42 } else { 0 } }\n",
    );

    for args in [
        &(["run"] as [&str; 1])[..],
        &["build", "--core", "--output", "bundled.wasm"][..],
    ] {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
    }
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::roundtrip', 'api::sum', 'api::with_record', 'api::Record']\nexternal=true\n",
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let external_run = f.run(&["run", "external.wasm"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_borrow_and_share_parameters_preserve_caller_ownership() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\ntext_len='api::text_len'\nnumber_next='api::number_next'\narray_sum='api::array_sum'\nrecord_value='api::record_value'\nlist_len='api::list_len'\nLabel='api::Label'\n",
    );
    f.write(
        "codec/src/api.mb",
        "use alloc::List; pub type Label { pub text: string, pub value: i64 } pub fn text_len(value: borrow string) -> u32 { value.len() } pub fn number_next(value: borrow i64) -> i64 { value + 1 } pub fn array_sum(value: borrow array<i64, 2>) -> i64 { value[0] + value[1] } pub fn record_value(value: borrow Label) -> i64 { value.value } pub fn list_len(value: share List<string>) -> u32 { value.len() }\n",
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert!(interface.exports.iter().any(|export| {
        export.alias == "text_len"
            && export.signature.parameters[0].access
                == memobits_package_abi::ParameterAccess::Borrow
    }));
    for (alias, access) in [
        ("text_len", memobits_package_abi::ParameterAccess::Borrow),
        ("number_next", memobits_package_abi::ParameterAccess::Borrow),
        ("array_sum", memobits_package_abi::ParameterAccess::Borrow),
        (
            "record_value",
            memobits_package_abi::ParameterAccess::Borrow,
        ),
        ("list_len", memobits_package_abi::ParameterAccess::Share),
    ] {
        assert_eq!(
            interface
                .exports
                .iter()
                .find(|export| export.alias == alias)
                .unwrap()
                .signature
                .parameters[0]
                .access,
            access,
            "wrong reference access in {alias} package signature",
        );
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::text_len', 'api::number_next', 'api::array_sum', 'api::record_value', 'api::list_len', 'api::Label']\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; use codec::{text_len, number_next, array_sum, record_value, list_len, Label}; fn run() -> i32 { let text: string = \"hello\"; let number: i64 = 6; let values: array<i64, 2> = [20, 22]; let record: Label = Label { text: \"record\", value: 10 }; var names: List<string> = [\"a\", \"b\"]; if text_len(text.borrow()) != 5 { 1 } else if number_next(number.borrow()) != 7 { 2 } else if array_sum(values.borrow()) != 42 { 3 } else if record_value(record.borrow()) != 10 { 4 } else if list_len(names.share()) != 2 { 5 } else if text.len() != 5 { 6 } else if values[1] != 22 { 7 } else if !record.text.starts_with(\"record\") { 8 } else if names.len() != 2 { 9 } else { 42 } }\n",
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bundled.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::text_len', 'api::number_next', 'api::array_sum', 'api::record_value', 'api::list_len', 'api::Label']\nexternal=true\n",
    );
    let external_build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(external_build.status.success(), "{external_build:?}");
    let external_run = f.run(&["run", "external.wasm"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn external_source_dependencies_build_and_flatten_nested_sidecars() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "geometry/project.toml",
        "[package]\nname='geometry'\nversion='1'\n[exports]\nvalue='api::value'\n",
    );
    f.write("geometry/src/api.mb", "pub fn value() -> i32 { 42 }\n");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nanswer='api::answer'\n[dependencies.geometry]\ntype='source'\npath='../geometry'\nimport=['api::value']\nexternal=true\n",
    );
    f.write(
        "codec/src/api.mb",
        "use geometry::value; pub fn answer() -> i32 { value() }\n",
    );
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='source'\npath='codec'\nimport=['api::answer']\nexternal=true\n",
    );
    f.write(
        "src/main.mb",
        "use codec::answer; fn run() -> i32 { answer() }\n",
    );

    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "external-source.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let sidecar = f.0.join("external-source.wasm.dependencies");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(sidecar.join("manifest.json")).unwrap()).unwrap();
    let mut modules = manifest["dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|dependency| dependency["module"].as_str().unwrap())
        .collect::<Vec<_>>();
    modules.sort();
    assert_eq!(
        modules,
        ["memobits:package:codec@1", "memobits:package:geometry@1"]
    );
    let artifact_run = f.run(&["run", "external-source.wasm"]);
    assert!(artifact_run.status.success(), "{artifact_run:?}");
    assert_eq!(artifact_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let artifact_exec = f.run(&["run", "--engine", "wasmtime", "external-source.wasm"]);
        assert!(artifact_exec.status.success(), "{artifact_exec:?}");
        assert_eq!(artifact_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_list_boundary_deep_copies_and_cleans_owned_values() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\necho='api::echo'\necho_names='api::echo_names'\necho_nested='api::echo_nested'\n",
    );
    f.write(
        "codec/src/api.mb",
        "use alloc::List; pub fn echo(values: List<u32>) -> List<u32> { values } pub fn echo_names(values: List<string>) -> List<string> { values } pub fn echo_nested(values: List<List<string>>) -> List<List<string>> { values }\n",
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(
        interface.format_version,
        memobits_package_abi::FORMAT_VERSION
    );
    assert_eq!(
        interface
            .exports
            .iter()
            .find(|export| export.alias == "echo_nested")
            .unwrap()
            .signature
            .parameters[0]
            .ty,
        memobits_package_abi::ValueType::List(Box::new(memobits_package_abi::ValueType::List(
            Box::new(memobits_package_abi::ValueType::String)
        )))
    );

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo', 'api::echo_names', 'api::echo_nested']\n",
    );
    f.write(
        "src/main.mb",
        "use alloc::List; use codec::{echo, echo_names, echo_nested}; fn run() -> i32 { let values: List<u32> = [10, 20, 12]; let copied := echo(values); let empty: List<u32> = []; let empty_copy := echo(empty); let names: List<string> = [\"Aé\", \"β\"]; let copied_names := echo_names(names); let empty_names: List<string> = []; let empty_names_copy := echo_names(empty_names); let rows: List<List<string>> = [[\"nested 🌍\"], []]; let copied_rows := echo_nested(rows); let empty_rows: List<List<string>> = []; let empty_rows_copy := echo_nested(empty_rows); var sum: u32 = 0; loop value in copied { sum += value; } var checks := 0; loop name in copied_names { if name.starts_with(\"Aé\") || name.starts_with(\"β\") { checks += 1; } } var nested_ok := false; loop row in copied_rows { loop value in row { nested_ok = value.starts_with(\"nested 🌍\"); } } var repeated_sum: u32 = 0; loop i in 0..8 { let per_call: List<u32> = [i as u32]; let pass := echo(per_call); repeated_sum += pass[0]; } if sum == 42 && checks == 2 && nested_ok && repeated_sum == 28 && empty_copy.len() == 0 && empty_names_copy.len() == 0 && empty_rows_copy.len() == 0 { 42 } else { 0 } }\n",
    );

    for args in [
        &(["run"] as [&str; 1])[..],
        &["build", "--core", "--output", "bundled.wasm"][..],
    ] {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
    }
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::echo', 'api::echo_names', 'api::echo_nested']\nexternal=true\n",
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let external_run = f.run(&["run", "external.wasm"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_function_import_runs_from_source_and_bundled_artifact() {
    use memobits_package_abi::{
        FunctionSignature, PackageExport, PackageIdentity, PackageInterface, ValueType,
    };
    use wasm_encoder::{
        CodeSection, ExportKind, ExportSection, Function, FunctionSection, Instruction,
        Module as WasmModule, TypeSection, ValType,
    };

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::answer']\n",
    );
    f.write(
        "src/main.mb",
        "use codec::answer;\nfn run() -> i32 { answer(()) }\n",
    );

    let interface = PackageInterface::new(
        PackageIdentity {
            name: "codec".into(),
            version: Some("1".into()),
        },
        vec![PackageExport {
            alias: "answer".into(),
            target: "api::answer".into(),
            signature: FunctionSignature {
                parameters: vec![memobits_package_abi::Parameter {
                    access: memobits_package_abi::ParameterAccess::Owned,
                    ty: ValueType::Unit,
                }],
                result: Some(ValueType::I32),
            },
        }],
    )
    .unwrap();
    let mut module = WasmModule::new();
    let mut types = TypeSection::new();
    types.ty().function([ValType::I32], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("answer", ExportKind::Func, 0);
    let mut function = Function::new([]);
    function.instruction(&Instruction::I32Const(42));
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    module
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    f.write(
        "codec.wasm",
        interface.append_to_wasm(&module.finish()).unwrap(),
    );

    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact_run = f.run(&["run", "app.wasm"]);
    assert!(artifact_run.status.success(), "{artifact_run:?}");
    assert_eq!(artifact_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let artifact_exec = f.run(&["run", "--engine", "wasmtime", "app.wasm"]);
        assert!(artifact_exec.status.success(), "{artifact_exec:?}");
        assert_eq!(artifact_exec.stdout, b"Result: i32(42)\n");
    }
    let first_bytes = fs::read(f.0.join("app.wasm")).unwrap();
    let second_build = f.run(&["build", "--core", "--output", "app-second.wasm"]);
    assert!(second_build.status.success(), "{second_build:?}");
    assert_eq!(first_bytes, fs::read(f.0.join("app-second.wasm")).unwrap());

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::answer']\nexternal=true\n",
    );
    let external_source_run = f.run(&["run"]);
    assert!(
        external_source_run.status.success(),
        "{external_source_run:?}"
    );
    assert_eq!(external_source_run.stdout, b"Result: i32(42)\n");
    let external_build = f.run(&["build", "--core", "--output", "external-app.wasm"]);
    assert!(external_build.status.success(), "{external_build:?}");
    let sidecar = f.0.join("external-app.wasm.dependencies");
    let manifest = fs::read(sidecar.join("manifest.json")).unwrap();
    let manifest: serde_json::Value = serde_json::from_slice(&manifest).unwrap();
    assert_eq!(manifest["format_version"], 1);
    assert_eq!(
        manifest["dependencies"][0]["module"],
        "memobits:package:codec@1"
    );
    assert_eq!(
        manifest["dependencies"][0]["sha256"]
            .as_str()
            .unwrap()
            .len(),
        64
    );
    let manifest_bytes = fs::read(sidecar.join("manifest.json")).unwrap();
    let external_wasm = fs::read(f.0.join("external-app.wasm")).unwrap();
    let external_artifact_run = f.run(&["run", "external-app.wasm"]);
    assert!(
        external_artifact_run.status.success(),
        "{external_artifact_run:?}"
    );
    assert_eq!(external_artifact_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_artifact_exec = f.run(&["run", "--engine", "wasmtime", "external-app.wasm"]);
        assert!(
            external_artifact_exec.status.success(),
            "{external_artifact_exec:?}"
        );
        assert_eq!(external_artifact_exec.stdout, b"Result: i32(42)\n");
    }

    let second_external_build = f.run(&["build", "--core", "--output", "external-app-second.wasm"]);
    assert!(
        second_external_build.status.success(),
        "{second_external_build:?}"
    );
    assert_eq!(
        manifest_bytes,
        fs::read(f.0.join("external-app-second.wasm.dependencies/manifest.json")).unwrap()
    );

    f.write("src/main.mb", "fn run( -> i32 { 0 }\n");
    let failed_rebuild = f.run(&["build", "--core", "--output", "external-app.wasm"]);
    assert!(!failed_rebuild.status.success());
    assert_eq!(
        external_wasm,
        fs::read(f.0.join("external-app.wasm")).unwrap()
    );
    assert_eq!(
        manifest_bytes,
        fs::read(sidecar.join("manifest.json")).unwrap()
    );
    f.write(
        "src/main.mb",
        "use codec::answer;\nfn run() -> i32 { answer() }\n",
    );

    fs::write(sidecar.join("dependency-0000.wasm"), b"tampered package").unwrap();
    let rejected_tampered_dependency = f.run(&["run", "external-app.wasm"]);
    assert!(!rejected_tampered_dependency.status.success());
    assert!(
        String::from_utf8_lossy(&rejected_tampered_dependency.stderr).contains("SHA-256 mismatch")
    );

    f.write(
        "src/main.mb",
        "use codec::hidden;\nfn run() -> i32 { hidden() }\n",
    );
    let rejected_unselected = f.run(&["build", "--core", "--output", "unselected.wasm"]);
    assert!(!rejected_unselected.status.success());
    assert!(!rejected_unselected.stderr.is_empty());
}

#[test]
fn binary_package_borrowed_string_results_keep_the_callers_source_alive() {
    let f = Fixture::new("memobits-cli-borrowed-package-result");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nprefix='api::prefix'\n",
    );
    f.write(
        "codec/src/api.mb",
        "pub fn prefix(text: borrow string, end: u32) -> (borrow string)? from text { text.view(0, end) }\n",
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(
        interface.exports[0].signature.result,
        Some(memobits_package_abi::ValueType::BorrowedStringOption {
            source_parameter: 0,
        })
    );

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::prefix']\n",
    );
    f.write(
        "src/main.mb",
        "use codec::prefix;\nfn run() -> i32 { let ascii := \"hello\"; let unicode := \"éclair\"; let good_ascii := match prefix(ascii.borrow(), 2) { Some(value) => value.len() == 2 && value.starts_with(\"he\"), None => false }; let good_unicode := match prefix(unicode.borrow(), 2) { Some(value) => value.len() == 2 && value.starts_with(\"é\"), None => false }; let invalid_boundary := match prefix(unicode.borrow(), 1) { Some(_) => false, None => true }; if good_ascii && good_unicode && invalid_boundary { 42 } else { 0 } }\n",
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bundled.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::prefix']\nexternal=true\n",
    );
    let external_run = f.run(&["run"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    let external_build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(external_build.status.success(), "{external_build:?}");
    let external_wasm_run = f.run(&["run", "external.wasm"]);
    assert!(external_wasm_run.status.success(), "{external_wasm_run:?}");
    assert_eq!(external_wasm_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_borrowed_string_record_results_keep_the_callers_source_alive() {
    let f = Fixture::new("memobits-cli-borrowed-package-record-result");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nview='api::view'\n",
    );
    f.write(
        "codec/src/api.mb",
        r#"
        pub type Envelope { pub snippet: (borrow string)?, pub length: u32, pub code: u32, pub label: string }
        pub fn view(text: borrow string, end: u32, include: bool) -> Envelope from text {
            Envelope {
                snippet: if include { text.view(0, end) } else { None },
                length: text.len(),
                code: text.len(),
                label: "ok",
            }
        }
        "#,
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(interface.format_version, 12);
    assert!(matches!(
        interface.exports[0].signature.result.as_ref(),
        Some(memobits_package_abi::ValueType::BorrowedStringOptionRecord {
            source_parameter: 0,
            depth: 1,
            field_path,
            ..
        }) if field_path == &[0]
    ));

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::view']\n",
    );
    f.write(
        "src/main.mb",
        r#"
        use codec::view;
        fn run() -> i32 {
            let text := "hello, 世界";
            let included := view(text.borrow(), 2, true);
            let present := match included.snippet {
                Some(value) => value.len() == 2 && value.starts_with("he"),
                None => false,
            };
            let empty := view(text.borrow(), 0, true);
            let empty_present := match empty.snippet {
                Some(value) => value.len() == 0,
                None => false,
            };
            let absent := view(text.borrow(), 99, true);
            let absent_inner := match absent.snippet {
                Some(_) => false,
                None => true,
            };
            let absent_outer := view(text.borrow(), 2, false);
            let absent_outer_ok := match absent_outer.snippet {
                Some(_) => false,
                None => true,
            };
            if present && empty_present && absent_inner && absent_outer_ok
                && included.code == 13 && included.length == 13
                && included.label.starts_with("ok") { 42 } else { 0 }
        }
        "#,
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bundled.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::view']\nexternal=true\n",
    );
    let external_run = f.run(&["run"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    let external_build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(external_build.status.success(), "{external_build:?}");
    let external_wasm_run = f.run(&["run", "external.wasm"]);
    assert!(external_wasm_run.status.success(), "{external_wasm_run:?}");
    assert_eq!(external_wasm_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_borrowed_string_arrays_keep_the_callers_source_alive() {
    let f = Fixture::new("memobits-cli-borrowed-package-array-result");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nviews='api::views'\n",
    );
    f.write(
        "codec/src/api.mb",
        r#"
        pub fn views(text: borrow string, split: u32) -> array<(borrow string)?, 3> from text {
            [text.view(0, split), text.view(split, text.len()), text.view(99, 100)]
        }
        "#,
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(interface.format_version, 12);
    assert!(matches!(
        interface.exports[0].signature.result.as_ref(),
        Some(memobits_package_abi::ValueType::BorrowedStringOptionArray {
            source_parameter: 0,
            depth: 1,
            length: 3,
        })
    ));

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::views']\n",
    );
    f.write(
        "src/main.mb",
        r#"
        use codec::views;
        fn run() -> i32 {
            let text := "hello";
            let split := views(text.borrow(), 2);
            let first := match split[0] {
                Some(value) => value.len() == 2 && value.starts_with("he"),
                None => false,
            };
            let second := match split[1] {
                Some(value) => value.len() == 3 && value.starts_with("llo"),
                None => false,
            };
            let absent := match split[2] {
                Some(_) => false,
                None => true,
            };
            let empty := views(text.borrow(), 0);
            let empty_first := match empty[0] {
                Some(value) => value.len() == 0,
                None => false,
            };
            if first && second && absent && empty_first { 42 } else { 0 }
        }
        "#,
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let bundled_build = f.run(&["build", "--core", "--output", "bundled.wasm"]);
    assert!(bundled_build.status.success(), "{bundled_build:?}");
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::views']\nexternal=true\n",
    );
    let external_run = f.run(&["run"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    let external_build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(external_build.status.success(), "{external_build:?}");
    let external_wasm_run = f.run(&["run", "external.wasm"]);
    assert!(external_wasm_run.status.success(), "{external_wasm_run:?}");
    assert_eq!(external_wasm_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_borrowed_string_enum_results_keep_the_callers_source_alive() {
    let f = Fixture::new("memobits-cli-borrowed-package-enum-result");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nmake='api::make'\nViewResult='api::ViewResult'\n",
    );
    f.write(
        "codec/src/api.mb",
        r#"
        pub type ViewResult [ Snippet((borrow string)?), Missing ]
        pub fn make(text: borrow string, mode: u32) -> ViewResult from text {
            if mode == 0 { ViewResult::Snippet(text.view(0, 2)) }
            else if mode == 1 { ViewResult::Snippet(None) }
            else if mode == 2 { ViewResult::Missing }
            else { ViewResult::Snippet(text.view(0, 0)) }
        }
        "#,
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(interface.format_version, 12);
    assert!(matches!(
        interface.exports[0].signature.result.as_ref(),
        Some(memobits_package_abi::ValueType::BorrowedStringOptionEnum {
            source_parameter: 0,
            depth: 1,
            variant_index: 0,
            field_index: 0,
            ..
        })
    ));

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::make', 'api::ViewResult']\n",
    );
    f.write(
        "src/main.mb",
        r#"
        use codec::{make, ViewResult};
        fn run() -> i32 {
            let text := "hello";
            let included := match make(text.borrow(), 0) {
                ViewResult::Snippet(Some(value)) => value.len() == 2 && value.starts_with("he"),
                _ => false,
            };
            let absent := match make(text.borrow(), 1) {
                ViewResult::Snippet(None) => true,
                _ => false,
            };
            let missing := match make(text.borrow(), 2) {
                ViewResult::Missing => true,
                _ => false,
            };
            let empty := match make(text.borrow(), 3) {
                ViewResult::Snippet(Some(value)) => value.len() == 0,
                _ => false,
            };
            if included && absent && missing && empty { 42 } else { 0 }
        }
        "#,
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bundled.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(exec.status.success(), "{exec:?}");
        assert_eq!(exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::make', 'api::ViewResult']\nexternal=true\n",
    );
    let external_run = f.run(&["run"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    let external_build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(external_build.status.success(), "{external_build:?}");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn binary_package_nested_borrowed_string_options_keep_the_callers_source_alive() {
    let f = Fixture::new("memobits-cli-nested-borrowed-package-result");
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\nversion='1'\n[exports]\nprefix='api::prefix'\n",
    );
    f.write(
        "codec/src/api.mb",
        "pub fn prefix(text: borrow string, end: u32, mode: u32) -> ((borrow string)?)? from text { if mode == 0 { None } else if mode == 1 { Some(None) } else { Some(text.view(0, end)) } }\n",
    );
    let package_build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(package_build.status.success(), "{package_build:?}");
    let package_wasm = fs::read(f.0.join("codec.wasm")).unwrap();
    let interface = memobits_package_abi::PackageInterface::from_wasm(&package_wasm).unwrap();
    interface.validate_wasm(&package_wasm).unwrap();
    assert_eq!(
        interface.exports[0].signature.result,
        Some(memobits_package_abi::ValueType::BorrowedStringOptionChain {
            source_parameter: 0,
            depth: 2,
        })
    );

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::prefix']\n",
    );
    f.write(
        "src/main.mb",
        "use codec::prefix;\nfn run() -> i32 { let text := \"éclair\"; let none := match prefix(text.borrow(), 2, 0) { None => true, Some(_) => false }; let some_none := match prefix(text.borrow(), 2, 1) { None => false, Some(value) => match value { None => true, Some(_) => false } }; let some_some := match prefix(text.borrow(), 2, 2) { None => false, Some(value) => match value { None => false, Some(view) => view.len() == 2 && view.starts_with(\"é\") } }; if none && some_none && some_some { 42 } else { 0 } }\n",
    );
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bundled.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let bundled_run = f.run(&["run", "bundled.wasm"]);
    assert!(bundled_run.status.success(), "{bundled_run:?}");
    assert_eq!(bundled_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let bundled_exec = f.run(&["run", "--engine", "wasmtime", "bundled.wasm"]);
        assert!(bundled_exec.status.success(), "{bundled_exec:?}");
        assert_eq!(bundled_exec.stdout, b"Result: i32(42)\n");
    }

    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::prefix']\nexternal=true\n",
    );
    let external_run = f.run(&["run"]);
    assert!(external_run.status.success(), "{external_run:?}");
    assert_eq!(external_run.stdout, b"Result: i32(42)\n");
    let external_build = f.run(&["build", "--core", "--output", "external.wasm"]);
    assert!(external_build.status.success(), "{external_build:?}");
    let external_wasm_run = f.run(&["run", "external.wasm"]);
    assert!(external_wasm_run.status.success(), "{external_wasm_run:?}");
    assert_eq!(external_wasm_run.stdout, b"Result: i32(42)\n");
    #[cfg(feature = "wasmtime")]
    {
        let external_exec = f.run(&["run", "--engine", "wasmtime", "external.wasm"]);
        assert!(external_exec.status.success(), "{external_exec:?}");
        assert_eq!(external_exec.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn nested_binary_package_imports_are_bundled_and_instantiated_in_dependency_order() {
    use memobits_package_abi::{
        FunctionSignature, PackageExport, PackageIdentity, PackageInterface, ValueType,
    };
    use wasm_encoder::{
        CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection,
        ImportSection, Instruction, Module as WasmModule, TypeSection, ValType,
    };

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n\
         [dependencies.geometry]\ntype='binary'\npath='geometry.wasm'\nimport=['api::double']\n",
    );
    f.write(
        "src/main.mb",
        "use geometry::double;\nfn run() -> i32 { double() }\n",
    );

    let codec_interface = PackageInterface::new(
        PackageIdentity {
            name: "codec".into(),
            version: Some("1".into()),
        },
        vec![PackageExport {
            alias: "answer".into(),
            target: "api::answer".into(),
            signature: FunctionSignature {
                parameters: Vec::new(),
                result: Some(ValueType::I32),
            },
        }],
    )
    .unwrap();
    let mut codec = WasmModule::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("answer", ExportKind::Func, 0);
    let mut function = Function::new([]);
    function.instruction(&Instruction::I32Const(42));
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    codec
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let codec = codec_interface.append_to_wasm(&codec.finish()).unwrap();

    let geometry_interface = PackageInterface::new(
        PackageIdentity {
            name: "geometry".into(),
            version: Some("1".into()),
        },
        vec![PackageExport {
            alias: "double".into(),
            target: "api::double".into(),
            signature: FunctionSignature {
                parameters: Vec::new(),
                result: Some(ValueType::I32),
            },
        }],
    )
    .unwrap();
    let mut geometry = WasmModule::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut imports = ImportSection::new();
    imports.import(
        "memobits:package:codec@1",
        "answer",
        EntityType::Function(0),
    );
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("double", ExportKind::Func, 1);
    let mut function = Function::new([]);
    function.instruction(&Instruction::Call(0));
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    geometry
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let geometry = memobits_package_abi::append_bundled_dependency(
        &geometry.finish(),
        "memobits:package:codec@1",
        &["answer".into()],
        &codec,
    )
    .unwrap();
    f.write(
        "geometry.wasm",
        geometry_interface.append_to_wasm(&geometry).unwrap(),
    );

    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact_run = f.run(&["run", "app.wasm"]);
    assert!(artifact_run.status.success(), "{artifact_run:?}");
    assert_eq!(artifact_run.stdout, b"Result: i32(42)\n");
}

#[test]
fn external_binary_sidecars_are_flattened_for_source_and_artifact_runs() {
    use memobits_package_abi::{
        FunctionSignature, PackageExport, PackageIdentity, PackageInterface, ValueType,
    };
    use sha2::{Digest, Sha256};
    use wasm_encoder::{
        CodeSection, EntityType, ExportKind, ExportSection, Function, FunctionSection,
        ImportSection, Instruction, Module as WasmModule, TypeSection, ValType,
    };

    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::run'\n[dependencies.geometry]\ntype='binary'\npath='geometry.wasm'\nimport=['api::answer']\nexternal=true\n",
    );
    f.write(
        "src/main.mb",
        "use geometry::answer;\nfn run() -> i32 { answer() }\n",
    );

    let codec_interface = PackageInterface::new(
        PackageIdentity {
            name: "codec".into(),
            version: Some("1".into()),
        },
        vec![PackageExport {
            alias: "answer".into(),
            target: "api::answer".into(),
            signature: FunctionSignature {
                parameters: Vec::new(),
                result: Some(ValueType::I32),
            },
        }],
    )
    .unwrap();
    let mut codec = WasmModule::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("answer", ExportKind::Func, 0);
    let mut function = Function::new([]);
    function.instruction(&Instruction::I32Const(42));
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    codec
        .section(&types)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let codec_wasm = codec_interface.append_to_wasm(&codec.finish()).unwrap();
    let sha256 = Sha256::digest(&codec_wasm)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect::<String>();

    let geometry_interface = PackageInterface::new(
        PackageIdentity {
            name: "geometry".into(),
            version: Some("1".into()),
        },
        vec![PackageExport {
            alias: "answer".into(),
            target: "api::answer".into(),
            signature: FunctionSignature {
                parameters: Vec::new(),
                result: Some(ValueType::I32),
            },
        }],
    )
    .unwrap();
    let mut geometry = WasmModule::new();
    let mut types = TypeSection::new();
    types.ty().function([], [ValType::I32]);
    let mut imports = ImportSection::new();
    imports.import(
        "memobits:package:codec@1",
        "answer",
        EntityType::Function(0),
    );
    let mut functions = FunctionSection::new();
    functions.function(0);
    let mut exports = ExportSection::new();
    exports.export("answer", ExportKind::Func, 1);
    let mut function = Function::new([]);
    function.instruction(&Instruction::Call(0));
    function.instruction(&Instruction::End);
    let mut code = CodeSection::new();
    code.function(&function);
    geometry
        .section(&types)
        .section(&imports)
        .section(&functions)
        .section(&exports)
        .section(&code);
    let geometry_wasm = geometry_interface
        .append_to_wasm(&geometry.finish())
        .unwrap();
    f.write("geometry.wasm", geometry_wasm);
    f.write(
        "geometry.wasm.dependencies/dependency-0000.wasm",
        &codec_wasm,
    );
    f.write(
        "geometry.wasm.dependencies/manifest.json",
        serde_json::to_vec(&serde_json::json!({
            "format_version": 1,
            "dependencies": [{
                "module": "memobits:package:codec@1",
                "aliases": ["codec"],
                "package": { "name": "codec", "version": "1" },
                "exports": ["answer"],
                "path": "dependency-0000.wasm",
                "sha256": sha256,
            }]
        }))
        .unwrap(),
    );

    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{source_run:?}");
    assert_eq!(source_run.stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let manifest: serde_json::Value =
        serde_json::from_slice(&fs::read(f.0.join("app.wasm.dependencies/manifest.json")).unwrap())
            .unwrap();
    let modules = manifest["dependencies"]
        .as_array()
        .unwrap()
        .iter()
        .map(|dependency| dependency["module"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(
        modules,
        ["memobits:package:codec@1", "memobits:package:geometry@1"]
    );
    let artifact_run = f.run(&["run", "app.wasm"]);
    assert!(artifact_run.status.success(), "{artifact_run:?}");
    assert_eq!(artifact_run.stdout, b"Result: i32(42)\n");
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let dependency = f.0.join("app.wasm.dependencies/dependency-0000.wasm");
        let outside = f.0.join("outside-codec.wasm");
        fs::rename(&dependency, &outside).unwrap();
        symlink("../outside-codec.wasm", &dependency).unwrap();
        let rejected_symlink = f.run(&["run", "app.wasm"]);
        assert!(!rejected_symlink.status.success());
        assert!(String::from_utf8_lossy(&rejected_symlink.stderr).contains("is not a regular file"));
        fs::remove_file(&dependency).unwrap();
        fs::rename(outside, dependency).unwrap();
    }
}

#[test]
fn cli_host_profile_is_validated_before_import_free_execution() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='host-profile'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let project = f.run(&["project"]);
    assert!(project.status.success(), "{project:?}");
    assert!(String::from_utf8_lossy(&project.stdout).contains("Host profile: cli (import-free)"));
    let output = f.run(&["run"]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");

    for (manifest, code, expected) in [
        (
            "[package]\nname='missing-profile'\n[host.core]\nentry='main::main'\n",
            "PE003",
            "missing default host",
        ),
        (
            "[package]\nname='unknown-profile'\n[host.cli]\nentry='main::main'\n[host.browser]\nentry='main::run'\n",
            "PE003",
            "unsupported host",
        ),
        (
            "[package]\nname='host-capability'\n[host.cli]\nentry='main::main'\n[host]\nprofile = \"cli\"\ncapability = \"clock\"\n",
            "PE002",
            "invalid project manifest",
        ),
        (
            "[package]\nname='host-import'\n[host.cli]\nentry='main::main'\n[host]\nprofile = \"cli\"\n[host.imports]\nclock = \"clock.now\"\n",
            "PE002",
            "invalid project manifest",
        ),
    ] {
        f.write("project.toml", manifest);
        let output = err(f.run(&["run"]), code);
        assert!(output.contains(expected), "{output}");
    }
}

#[test]
fn project_inventory_lists_requested_capabilities() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='host-profile'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n");
    f.write("src/main.mb", "this is not valid Memobits source");
    let output = f.run(&["project"]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty());
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert!(
        stdout.lines().any(|line| line == "Host profile: cli"),
        "{stdout}"
    );
    assert!(
        stdout.contains("Required capabilities: console"),
        "{stdout}"
    );
}

#[test]
fn core_record_with_list_of_owned_rows_crosses_isolated_memories() {
    let f = Fixture::new("memobits-cli");
    f.write("codec/project.toml", "[package]\nname='codec'\nversion='1'\n[host.cli]\nallocator='fixed'\nfixed_heap_pages=2\n[exports]\nforward='api::forward'\nupdate='api::update'\nLot='api::Lot'\nRow='api::Row'\nBatch='api::Batch'\n");
    f.write(
        "codec/src/api.mb",
        r#"
pub type Lot { pub text: string }
pub type Row { pub count: i32, pub label: string, pub lots: List<Lot> }
pub type Batch { pub rows: List<Row> }
pub fn forward(rows: List<Row>) -> List<Row> { rows }
pub fn update(input: Batch) -> Batch {
    var b := input;
    b.rows.push(Row { count: 2, label: "port".concat(" B"), lots: [] });
    b
}
"#,
    );
    let build = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "codec/project.toml",
        "--output",
        "codec.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    f.write("project.toml", "[package]\nname='app'\n[host.cli]\nentry='main::run'\nallocator='fixed'\nfixed_heap_pages=2\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::forward','api::update','api::Batch','api::Row','api::Lot']\n");
    f.write("src/main.mb", r#"
use codec::{Lot, Row, Batch, update, forward};
fn run() -> i32 {
    loop i in 0u32..4096 {
        let row := Row { count: 40, label: "港".concat(" A"), lots: [Lot { text: "cargo".concat(" C") }] };
        let rows: List<Row> = [row];
        let b := update(Batch { rows: forward(rows) });
        if b.rows.len() != 2 || !b.rows[0].label.starts_with("港 A") || !b.rows[1].label.starts_with("port B") { return 0; }
        if !b.rows[0].lots[0].text.starts_with("cargo C") || b.rows[1].lots.len() != 0 { return 2; }
        if b.rows[0].count + b.rows[1].count != 42 { return 1; }
    }
    42
}
"#);
    let build = f.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let out = f.run(&["run", "--engine", engine, "app.wasm"]);
        assert!(out.status.success(), "{engine}: {out:?}");
        assert_eq!(out.stdout, b"Result: i32(42)\n");
    }
}
