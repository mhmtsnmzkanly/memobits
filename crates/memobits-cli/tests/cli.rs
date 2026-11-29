use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

#[test]
fn astar_example_checks_optimal_cost_and_unreachable_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/astar", b"Result: Ok(i32(12))\n");
}

#[test]
fn enf_lexer_example_checks_byte_fixtures_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/enf-lexer", b"Result: Ok(i32(0))\n");
}

#[test]
fn utf8_validator_example_checks_byte_fixtures_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/utf8-validator", b"Result: Ok(i32(0))\n");
}

#[test]
fn language_guide_checks_bytes_array_equivalence_in_source_and_wasm() {
    assert_example_runs_in_both_modes("guide", b"Result: Ok(i32(42))\n");
}

fn assert_example_runs_in_both_modes(project: &str, expected: &[u8]) {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(project)
        .join("project.toml");
    let manifest = manifest.to_str().unwrap();
    // Build into an isolated directory so the standalone run uses only Wasm.
    let f = Fixture::new();
    let source = f.run(&["run", "--project", manifest]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected);

    let build = f.run(&["build", "--project", manifest, "--output", "example.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "example.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

struct Fixture(PathBuf);
impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "memobits-cli-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }
    fn write(&self, name: &str, text: &str) {
        let path = self.0.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
    fn run(&self, args: &[&str]) -> Output {
        Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap()
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn err(output: Output, code: &str) -> String {
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains(code), "{text}");
    text
}

fn wasm_exports(bytes: &[u8]) -> Vec<String> {
    wasmparser::Validator::new().validate_all(bytes).unwrap();
    let mut names = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::ExportSection(exports) = payload.unwrap() {
            for export in exports {
                names.push(export.unwrap().name.to_owned());
            }
        }
    }
    names
}

#[test]
fn inventory_is_sorted_and_does_not_compile_sources() {
    let f = Fixture::new();
    f.write("project.toml", "[package]\nname='demo'\nversion='1.2'\nentry='main::run'\n[export]\nZed='z::Zed'\nAlpha='a::Alpha'\n");
    f.write("src/z.mb", "not valid source syntax");
    f.write("src/a/b.mb", "");
    f.write("src/ignored.txt", "");
    let output = f.run(&["project"]);
    assert!(output.status.success(), "{:?}", output);
    assert!(output.stderr.is_empty());
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("Package: demo\nVersion: 1.2\nEntry: main::run\n"));
    assert!(text.contains("Exports (2):\n  Alpha -> a::Alpha\n  Zed -> z::Zed\n"));
    assert!(text.contains(&format!(
        "Modules (2):\n  a::b -> {}\n  z -> z.mb\n",
        PathBuf::from("a").join("b.mb").display()
    )));
    assert_eq!(text.as_bytes(), f.run(&["project"]).stdout);
}

#[test]
fn override_uses_manifest_parent_for_sources() {
    let f = Fixture::new();
    f.write(
        "nested/custom.toml",
        "[package]\nname='override'\nentry='main::run'\nsrc='code'\n",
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
    let f = Fixture::new();
    err(f.run(&["project"]), "PE001");
    f.write("project.toml", "this is not TOML");
    err(f.run(&["project"]), "PE002");
    f.write("project.toml", "[package]\nname=''\nentry='main::run'\n");
    err(f.run(&["project"]), "PE003");
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::run'\n",
    );
    err(f.run(&["project"]), "PE001");
    f.write("src/not-valid.mb", "");
    err(f.run(&["project"]), "PE003");
}

#[test]
fn cli_host_profile_is_validated_before_import_free_execution() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='host-profile'\nentry='main::main'\n\n[host]\nprofile = \"cli\"\n",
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
            "[package]\nname='missing-profile'\nentry='main::main'\n[host]\n",
            "PE003",
            "host.profile is required",
        ),
        (
            "[package]\nname='unknown-profile'\nentry='main::main'\n[host]\nprofile = \"browser\"\n",
            "PE003",
            "unknown host profile",
        ),
        (
            "[package]\nname='host-capability'\nentry='main::main'\n[host]\nprofile = \"cli\"\ncapability = \"clock\"\n",
            "PE002",
            "invalid project manifest",
        ),
        (
            "[package]\nname='host-import'\nentry='main::main'\n[host]\nprofile = \"cli\"\n[host.imports]\nclock = \"clock.now\"\n",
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
fn project_inventory_labels_configured_host_imports() {
    let f = Fixture::new();
    f.write("project.toml", "[package]\nname='host-profile'\nentry='main::main'\n[host]\nprofile='cli'\n[[host.imports]]\nmodule='memobits:console'\nname='write_i32'\nparams=['i32']\nresult='unit'\n");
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
        stdout.contains("  import memobits:console.write_i32"),
        "{stdout}"
    );
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_matches_run_for_unused_externref_table() {
    let f = Fixture::new();
    // (module (table 1 externref) (func (export "main") (result i32) i32.const 42))
    let bytes: &[u8] = &[
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic and version
        0x01, 0x05, 0x01, 0x60, 0x00, 0x01, 0x7f, // () -> i32
        0x03, 0x02, 0x01, 0x00, // one function of that type
        0x04, 0x04, 0x01, 0x6f, 0x00, 0x01, // one externref table
        0x07, 0x08, 0x01, 0x04, b'm', b'a', b'i', b'n', 0x00, 0x00, // export
        0x0a, 0x06, 0x01, 0x04, 0x00, 0x41, 0x2a, 0x0b, // return 42
    ];
    fs::write(f.0.join("externref.wasm"), bytes).unwrap();
    let run = f.run(&["run", "externref.wasm"]);
    let exec = f.run(&["exec", "externref.wasm"]);
    for output in [&run, &exec] {
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"Result: i32(42)\n");
        assert!(output.stderr.is_empty(), "{output:?}");
    }
    assert_eq!(run.status.code(), exec.status.code());
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_matches_run_for_the_same_outcome_artifact() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='exec-parity'\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 ! Error { Ok(42) }");
    assert!(f.run(&["build", "--output", "app.wasm"]).status.success());
    let run = f.run(&["run", "app.wasm"]);
    let exec = f.run(&["exec", "app.wasm"]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Result: Ok(i32(42))\n");
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    assert_eq!(exec.status.code(), run.status.code());
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_parity_for_outcomes_traps_and_fuel() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='exec-cases'\nentry='main::main'\n",
    );
    for (source, expected) in [
        ("fn main() -> i32 { 42 }", "Result: i32(42)\n"),
        ("fn main() {}", "Result: Unit\n"),
        (
            "fn main() -> i32 ?! Error { Ok(Some(42)) }",
            "Result: Ok(Some(i32(42)))\n",
        ),
        (
            "fn main() -> i32 ?! Error { Ok(None) }",
            "Result: Ok(None)\n",
        ),
        (
            "fn main() -> i32 ! Error { Err(Error { code: 9 }) }",
            "Result: Err(Error, code=9)\n",
        ),
    ] {
        f.write("src/main.mb", source);
        assert!(
            f.run(&["build", "--output", "app.wasm"]).status.success(),
            "{source}"
        );
        let run = f.run(&["run", "app.wasm"]);
        let exec = f.run(&["exec", "app.wasm"]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(exec.status.code(), run.status.code(), "{source}");
        assert_eq!(exec.stdout, run.stdout, "{source}");
        assert_eq!(exec.stderr, run.stderr, "{source}");
        assert_eq!(
            String::from_utf8(exec.stdout).unwrap(),
            expected,
            "{source}"
        );
    }
    f.write("src/main.mb", "fn main() { assert(false); }");
    assert!(f.run(&["build", "--output", "trap.wasm"]).status.success());
    let run = f.run(&["run", "trap.wasm"]);
    let exec = f.run(&["exec", "trap.wasm"]);
    assert_eq!(exec.status.code(), run.status.code());
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    assert!(String::from_utf8_lossy(&exec.stderr).contains("assertion failed"));
    f.write("src/main.mb", "fn main() { loop {} }");
    assert!(f.run(&["build", "--output", "loop.wasm"]).status.success());
    let run = f.run(&["run", "loop.wasm", "--fuel", "100"]);
    let exec = f.run(&["exec", "loop.wasm", "--fuel", "100"]);
    assert_eq!(exec.status.code(), run.status.code());
    assert_eq!(exec.stderr, run.stderr);
    assert!(String::from_utf8_lossy(&exec.stderr).contains("fuel exhausted"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_parity_for_export_selection_invalid_input_and_stack_overflow() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='exec-stack'\nentry='main::main'\n[build]\nstack_size=65536\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/remaining/exec_parity_for_export_selection_invalid_input_and_stack_overflow/case_01.mb"),
    );
    let build = f.run(&["build", "--output", "stack.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for args in [
        vec!["stack.wasm", "--entry", "main"],
        vec!["stack.wasm", "--entry", "missing"],
    ] {
        let mut run_args = vec!["run"];
        run_args.extend(args.iter().copied());
        let mut exec_args = vec!["exec"];
        exec_args.extend(args.iter().copied());
        let run = f.run(&run_args);
        let exec = f.run(&exec_args);
        assert_eq!(exec.status.code(), run.status.code());
        assert_eq!(exec.stdout, run.stdout);
        assert_eq!(exec.stderr, run.stderr);
    }
    f.write("invalid.wasm", "not wasm");
    for command in ["run", "exec"] {
        let output = f.run(&[command, "invalid.wasm"]);
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("invalid WebAssembly module"));
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn exec_parity_for_typed_host_import() {
    let f = Fixture::new();
    f.write("project.toml", "[package]\nname='exec-host'\nentry='main::main'\n[host]\nprofile='cli'\n[[host.imports]]\nmodule='memobits:console'\nname='write_i32'\nparams=['i32']\nresult='unit'\n");
    f.write(
        "src/main.mb",
        "extern fn write_i32(value: i32); fn main() -> i32 { write_i32(42); 7 }",
    );
    let build = f.run(&["build", "--output", "host.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let run = f.run(&["run", "host.wasm", "--project", "project.toml"]);
    let exec = f.run(&["exec", "host.wasm", "--project", "project.toml"]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Host i32: 42\nResult: i32(7)\n");
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    let no_host = f.run(&["exec", "host.wasm"]);
    assert!(!no_host.status.success());
    assert!(String::from_utf8_lossy(&no_host.stderr).contains("memobits:console.write_i32"));
}

#[cfg(not(feature = "wasmtime"))]
#[test]
fn exec_is_not_advertised_when_wasmtime_is_disabled() {
    let f = Fixture::new();
    let help = f.run(&["--help"]);
    assert!(help.status.success());
    assert!(!String::from_utf8_lossy(&help.stdout).contains("mb exec"));
    let output = f.run(&["exec", "app.wasm"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("built without the wasmtime feature"));
}

#[test]
fn help_usage_and_unsupported_commands_are_truthful() {
    let f = Fixture::new();
    for args in [&["--help"][..], &["-h"], &["project", "--help"]] {
        let output = f.run(args);
        assert!(output.status.success());
        assert!(output.stderr.is_empty());
        let text = String::from_utf8(output.stdout).unwrap();
        assert!(text.contains("Usage: mb project [--project PATH]"));
        assert!(text.contains("mb resolve [--project PATH] [--lib]"));
        assert!(text.contains("mb ownership-project [--project PATH] [--lib]"));
        assert!(text.contains("one typed source-declared Wasm import"));
        assert!(text.contains("memobits:console.write_i32(i32) -> unit"));
        assert!(!text.contains("source-declared imports remain unsupported"));
        assert!(text.contains("mb check [--project PATH] [--lib]"));
        assert!(!text.contains("not supported yet"));
    }
    for args in [
        &[][..],
        &["unknown"],
        &["project", "--project"],
        &["project", "--project", "--help"],
        &["project", "extra"],
        &["project", "--project", "a", "--project", "b"],
        &["--help", "extra"],
        &["project", "--lib"],
        &["resolve", "--project"],
        &["resolve", "--lib", "--lib"],
        &["resolve", "--project", "a", "--project", "b"],
        &["build", "--output"],
        &["build", "--output", "a", "--output", "b"],
        &["build", "--lib", "--lib"],
        &["run", "app.wasm", "--entry"],
        &["run", "app.wasm", "--entry", "a", "--entry", "b"],
        &["run", "app.wasm", "--unexpected"],
        &["run", "--project", "project.toml", "--entry", "main"],
    ] {
        err(f.run(args), "PE004");
    }
    err(f.run(&["check"]), "PE001");
}

#[test]
fn build_writes_valid_application_and_library_wasm_exports() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write("src/app.mb", "fn main() -> i32 { 42 }");
    let output = f.run(&["build", "--output", "app.wasm"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(wasm_exports(&fs::read(f.0.join("app.wasm")).unwrap()).contains(&"main".into()));
    let output = f.run(&["build"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(f.0.join("target/memobits/app.wasm").is_file());

    f.write(
        "library/project.toml",
        "[package]\nname='lib'\n[export]\nplus='math::add'\n",
    );
    f.write(
        "library/src/math.mb",
        "pub fn add(value: i32) -> i32 { value }",
    );
    let output = f.run(&[
        "build",
        "--lib",
        "--project",
        "library/project.toml",
        "--output",
        "library.wasm",
    ]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let names = wasm_exports(&fs::read(f.0.join("library.wasm")).unwrap());
    assert!(names.contains(&"plus".into()), "{names:?}");
    assert!(!names.contains(&"main".into()), "{names:?}");
}

#[test]
fn failed_build_preserves_existing_artifact_and_rejects_type_exports() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn main() { let x := [1]; let y := x; let z := x; }",
    );
    f.write("previous.wasm", "previous artifact");
    let message = err(f.run(&["build", "--output", "previous.wasm"]), "BE001");
    assert!(message.contains("app.mb:1:"), "{message}");
    assert_eq!(
        fs::read(f.0.join("previous.wasm")).unwrap(),
        b"previous artifact"
    );

    f.write(
        "library/project.toml",
        "[package]\nname='lib'\n[export]\nNumber='math::Number'\n",
    );
    f.write("library/src/math.mb", "pub type Number = i32;");
    let message = err(
        f.run(&[
            "build",
            "--lib",
            "--project",
            "library/project.toml",
            "--output",
            "type.wasm",
        ]),
        "PE006",
    );
    assert!(
        message.contains("type export 'Number' is unsupported"),
        "{message}"
    );
    assert!(!f.0.join("type.wasm").exists());
}

#[test]
fn source_and_artifact_run_use_the_same_wasm_runtime() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write("src/app.mb", "fn main() -> i32 { 42 }");
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(
        String::from_utf8(source.stdout).unwrap(),
        "Result: i32(42)\n"
    );

    let build = f.run(&["build", "--output", "app.wasm"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let artifact = f.run(&["run", "app.wasm"]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(
        String::from_utf8(artifact.stdout).unwrap(),
        "Result: i32(42)\n"
    );
    let bare = Fixture::new();
    fs::copy(f.0.join("app.wasm"), bare.0.join("app.wasm")).unwrap();
    let without_project = bare.run(&["run", "app.wasm"]);
    assert!(
        without_project.status.success(),
        "{}",
        String::from_utf8_lossy(&without_project.stderr)
    );
    assert_eq!(
        String::from_utf8(without_project.stdout).unwrap(),
        "Result: i32(42)\n"
    );

    f.write("src/app.mb", "fn main() {}");
    let unit_source = f.run(&["run"]);
    assert!(unit_source.status.success());
    assert_eq!(
        String::from_utf8(unit_source.stdout).unwrap(),
        "Result: Unit\n"
    );
    let unit_build = f.run(&["build", "--output", "unit.wasm"]);
    assert!(unit_build.status.success());
    let unit_artifact = f.run(&["run", "unit.wasm"]);
    assert!(unit_artifact.status.success());
    assert_eq!(
        String::from_utf8(unit_artifact.stdout).unwrap(),
        "Result: Unit\n"
    );
}

#[test]
fn run_reports_runtime_and_compile_failures_with_nonzero_status() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        "fn main() -> i32 { let value := 2147483647; value + 1 }",
    );
    let output = f.run(&["run"]);
    assert_eq!(output.status.code(), Some(1));
    let message = String::from_utf8(output.stderr).unwrap();
    assert!(message.contains("RE007"), "{message}");
    assert!(
        message.contains("integer overflow in addition"),
        "{message}"
    );
    assert!(message.contains("app.mb:1:"), "{message}");

    f.write("bad.wasm", "not a wasm module");
    assert!(err(f.run(&["run", "bad.wasm"]), "RE001").contains("invalid WebAssembly"));
    let build = f.run(&["build", "--output", "app.wasm"]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(
        err(f.run(&["run", "app.wasm", "--entry", "missing"]), "RE004")
            .contains("missing function export")
    );

    f.write(
        "src/app.mb",
        "fn main() { let value := [1]; let moved := value; let again := value; }",
    );
    let message = err(f.run(&["run"]), "BE001");
    assert!(message.contains("app.mb:1:"), "{message}");

    f.write("src/app.mb", "fn main(value: i32) -> i32 { value }");
    assert!(err(f.run(&["run"]), "RE005").contains("takes 1 parameter"));
}

#[test]
fn ownership_project_checks_resolved_roots_and_imported_moves() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nconsume='api::consume'\n",
    );
    f.write("src/api.mb", "pub fn consume(value: array<i32, 1>) {}");
    f.write(
        "src/main.mb",
        "use api::consume; fn main() { let value := [1]; consume(value); consume(value); }",
    );
    let message = err(f.run(&["ownership-project"]), "BE001");
    assert!(message.contains("main.mb:1:"), "{message}");
    assert!(message.contains("value"));

    // Library mode follows exports and must not load the application's entry.
    f.write("src/main.mb", "not valid source syntax");
    let output = f.run(&["ownership-project", "--lib"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(text.contains("library exports"));
    assert!(text.contains("supported moves, loans and aggregate access checked"));
    assert!(text.contains("complete language safety not established"));
}

#[test]
fn ownership_project_accepts_supported_imported_calls() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nadd='math::add'\n[prelude]\nother_add='math::add'\n",
    );
    f.write("src/math.mb", "pub fn add(a: i32, b: i32) -> i32 { a + b }");
    f.write(
        "src/main.mb",
        include_str!(
            "fixtures/cli/remaining/ownership_project_accepts_supported_imported_calls/case_01.mb"
        ),
    );
    let output = f.run(&["ownership-project"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    f.write(
        "src/main.mb",
        "use absent::consume; fn main() { consume(1); }",
    );
    assert!(err(f.run(&["ownership-project"]), "ME003").contains("unavailable"));
}

#[test]
fn resolve_uses_target_roots_and_ignores_unreachable_sources() {
    let f = Fixture::new();
    f.write(
        "nested/project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nadd='math::add'\n",
    );
    f.write(
        "nested/src/main.mb",
        "use self::math::add; fn main() -> i32 { add(1, 2) }",
    );
    f.write(
        "nested/src/math.mb",
        "pub fn add(a: i32, b: i32) -> i32 { a + b }",
    );
    f.write("nested/src/unreachable.mb", "not valid source syntax");
    let app = f.run(&["resolve", "--project", "nested/project.toml"]);
    assert!(app.status.success(), "{:?}", app);
    assert!(app.stderr.is_empty());
    let text = String::from_utf8(app.stdout).unwrap();
    assert!(
        text.contains("Resolved application entry: 2 reachable module(s)"),
        "{text}"
    );
    assert!(text.contains("names checked; further semantics, types, and ownership not checked"));
    assert!(text.contains("  main -> main.mb\n  math -> math.mb\n"));
    assert!(!text.contains("unreachable"));
    let lib = f.run(&["resolve", "--lib", "--project", "nested/project.toml"]);
    assert!(lib.status.success(), "{:?}", lib);
    let text = String::from_utf8(lib.stdout).unwrap();
    assert!(text.contains("Resolved library exports: 1 reachable module(s)"));
    assert!(text.contains("  math -> math.mb\n"));
    assert!(!text.contains("  main ->"));
}

#[test]
fn resolve_renders_source_diagnostics_and_root_errors() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nadd='math::add'\n",
    );
    f.write("src/main.mb", "fn main() { unknown_name; }");
    f.write("src/math.mb", "fn add() {}");
    let message = err(f.run(&["resolve"]), "NE001");
    assert!(message.contains("main.mb:1:"), "{message}");
    assert!(message.contains("unknown_name"));
    let message = err(f.run(&["resolve", "--lib"]), "ME007");
    assert!(message.contains("private"));
    f.write("src/main.mb", "fn main() { let x = 1; }");
    let message = err(f.run(&["resolve"]), "SE002");
    assert!(message.contains("main.mb:1:"), "{message}");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[export]\nadd='math::add'\n",
    );
    err(f.run(&["resolve"]), "ME001");
}

#[test]
fn syntax_reports_source_diagnostics_without_claiming_semantic_validation() {
    let f = Fixture::new();
    f.write("valid.mb", "fn main() -> i32 { unknown_name }");
    let output = f.run(&["syntax", "valid.mb"]);
    assert!(output.status.success());
    assert!(String::from_utf8(output.stdout)
        .unwrap()
        .contains("semantics not checked"));
    f.write("broken.mb", "fn main() { let x = 1; }");
    let message = err(f.run(&["syntax", "broken.mb"]), "SE002");
    assert!(message.contains("broken.mb:1:"));
    assert!(message.contains("let x = 1"));
    err(f.run(&["syntax"]), "PE004");
    err(f.run(&["syntax", "missing.mb"]), "PE001");
    err(f.run(&["syntax", "valid.mb", "extra.mb"]), "PE004");
}

#[test]
fn standalone_analysis_checks_types_and_loop_control() {
    let f = Fixture::new();
    f.write("valid.mb", "fn main() -> i32 { let value := 2; value + 3 }");
    let output = f.run(&["analyze", "valid.mb"]);
    assert!(output.status.success());
    assert!(String::from_utf8_lossy(&output.stdout).contains("ownership not checked"));
    f.write("invalid.mb", "fn main() { break; let value: bool = 1; }");
    let output = f.run(&["analyze", "invalid.mb"]);
    let message = err(output, "TE020");
    assert!(message.contains("TE002"));
    assert!(message.contains("invalid.mb:1:"));
    f.write("syntax.mb", "fn main( {");
    let message = err(f.run(&["analyze", "syntax.mb"]), "SE002");
    assert!(!message.contains("TE"));
}

#[test]
fn standalone_ownership_checks_moves_and_renders_source_errors() {
    let f = Fixture::new();
    f.write(
        "moves.mb",
        "fn main() { let x := [1]; let y := x; let z := x; }",
    );
    let message = err(f.run(&["ownership", "moves.mb"]), "BE001");
    assert!(message.contains("moves.mb:1:"), "{message}");
    assert!(message.contains("x"));

    f.write("reads.mb", "fn main() { let x := 1; x + x; }");
    let output = f.run(&["ownership", "reads.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(String::from_utf8_lossy(&output.stdout)
        .contains("supported moves, loans and aggregate access checked"));

    f.write(
        "reinit.mb",
        "fn g(a: i32, b: i32) {} fn main() { var x := 1; g(x, { x = 2; 0 }); x + 1; }",
    );
    let output = f.run(&["ownership", "reinit.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );

    f.write("types.mb", "fn main() { let x: bool = 1; }");
    assert!(err(f.run(&["ownership", "types.mb"]), "TE002").contains("types.mb:1:"));
    f.write("syntax.mb", "fn main( {");
    assert!(err(f.run(&["ownership", "syntax.mb"]), "SE002").contains("syntax.mb:1:"));
    for access in ["borrow", "share"] {
        f.write("access.mb", &format!("fn main(x: {access} i32) {{}}"));
        let output = f.run(&["ownership", "access.mb"]);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
    }
}

#[test]
fn project_analysis_checks_imported_call_types() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='test'\nentry='main::main'\n[export]\nadd='math::add'\n",
    );
    f.write("src/math.mb", "pub fn add(x: i32) -> i32 { x + 1 }");
    f.write("src/main.mb", "use math::add; fn main() -> i32 { add(2) }");
    assert!(f.run(&["analyze-project"]).status.success());
    assert!(f.run(&["analyze-project", "--lib"]).status.success());
    f.write(
        "src/main.mb",
        "use math::add; fn main() -> i32 { add(false) }",
    );
    let message = err(f.run(&["analyze-project"]), "TE002");
    assert!(message.contains("main.mb:1:"));
    assert!(f.run(&["analyze-project", "--lib"]).status.success());
}

#[test]
fn library_build_excludes_same_module_entry_and_unrelated_bodies() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='demo'\nentry='main::main'\n[export]\nanswer='main::answer'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/cli/remaining/library_build_excludes_same_module_entry_and_unrelated_bodies/case_01.mb"),
    );
    let output = f.run(&["build", "--lib", "--output", "library.wasm"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let bytes = fs::read(f.0.join("library.wasm")).unwrap();
    wasmparser::validate(&bytes).unwrap();
    let count = wasmparser::Parser::new(0)
        .parse_all(&bytes)
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::FunctionSection(section) => Some(section.count()),
            _ => None,
        })
        .unwrap();
    assert_eq!(count, 2);
    assert_eq!(wasm_exports(&bytes), vec!["answer".to_string()]);
}

fn run_both(f: &Fixture, source: &str) -> String {
    f.write("src/app.mb", source);
    let direct = f.run(&["run"]);
    assert!(
        direct.status.success(),
        "{}",
        String::from_utf8_lossy(&direct.stderr)
    );
    let built = f.run(&["build"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", "target/memobits/app.wasm"]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(direct.stdout, artifact.stdout);
    String::from_utf8_lossy(&direct.stdout).into_owned()
}

#[path = "cli_cases/arrays.rs"]
mod arrays;

#[path = "cli_cases/components.rs"]
mod components;

#[path = "cli_cases/extensions.rs"]
mod extensions;

#[path = "cli_cases/generics.rs"]
mod generics;

#[path = "cli_cases/lists.rs"]
mod lists;

#[path = "cli_cases/memory.rs"]
mod memory;

#[path = "cli_cases/numeric.rs"]
mod numeric;

#[path = "cli_cases/operators.rs"]
mod operators;

#[path = "cli_cases/options.rs"]
mod options;

#[path = "cli_cases/outcomes.rs"]
mod outcomes;

#[path = "cli_cases/ownership.rs"]
mod ownership;

#[path = "cli_cases/strings.rs"]
mod strings;

#[path = "cli_cases/structs.rs"]
mod structs;

#[path = "cli_cases/tuples.rs"]
mod tuples;
