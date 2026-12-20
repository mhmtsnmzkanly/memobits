use super::Fixture;
#[cfg(feature = "wasmtime")]
use std::fs;

#[cfg(feature = "wasmtime")]
#[test]
fn wasmtime_matches_wasmi_for_unused_externref_table() {
    let f = Fixture::new("memobits-cli");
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
    let exec = f.run(&["run", "--engine", "wasmtime", "externref.wasm"]);
    for output in [&run, &exec] {
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"Result: i32(42)\n");
        assert!(output.stderr.is_empty(), "{output:?}");
    }
    assert_eq!(run.status.code(), exec.status.code());
}

#[cfg(feature = "wasmtime")]
#[test]
fn wasmtime_matches_wasmi_for_the_same_outcome_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='exec-parity'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 ! Error { Ok(42) }");
    assert!(f
        .run(&["build", "--core", "--output", "app.wasm"])
        .status
        .success());
    let run = f.run(&["run", "app.wasm"]);
    let exec = f.run(&["run", "--engine", "wasmtime", "app.wasm"]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Result: Ok(i32(42))\n");
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    assert_eq!(exec.status.code(), run.status.code());
}

#[cfg(feature = "wasmtime")]
#[test]
fn engine_parity_for_outcomes_traps_and_fuel() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='exec-cases'\n[host.cli]\nentry='main::main'\n",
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
            f.run(&["build", "--core", "--output", "app.wasm"])
                .status
                .success(),
            "{source}"
        );
        let run = f.run(&["run", "app.wasm"]);
        let exec = f.run(&["run", "--engine", "wasmtime", "app.wasm"]);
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
    assert!(f
        .run(&["build", "--core", "--output", "trap.wasm"])
        .status
        .success());
    let run = f.run(&["run", "trap.wasm"]);
    let exec = f.run(&["run", "--engine", "wasmtime", "trap.wasm"]);
    assert_eq!(exec.status.code(), run.status.code());
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    assert!(String::from_utf8_lossy(&exec.stderr).contains("assertion failed"));
    f.write("src/main.mb", "fn main() { loop {} }");
    assert!(f
        .run(&["build", "--core", "--output", "loop.wasm"])
        .status
        .success());
    let run = f.run(&["run", "loop.wasm", "--fuel", "100"]);
    let exec = f.run(&["run", "--engine", "wasmtime", "loop.wasm", "--fuel", "100"]);
    assert_eq!(exec.status.code(), run.status.code());
    assert_eq!(exec.stderr, run.stderr);
    assert!(String::from_utf8_lossy(&exec.stderr).contains("fuel exhausted"));
}

#[cfg(feature = "wasmtime")]
#[test]
fn engine_parity_for_export_selection_invalid_input_and_stack_overflow() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='exec-stack'\n[host.cli]\nentry='main::main'\nstack_size=65536\n",
    );
    f.write(
        "src/main.mb",
        include_str!(
            "../fixtures/cli/remaining/exec_parity_for_export_selection_invalid_input_and_stack_overflow/case_01.mb"
        ),
    );
    let build = f.run(&["build", "--core", "--output", "stack.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for args in [
        vec!["stack.wasm", "--entry", "main"],
        vec!["stack.wasm", "--entry", "missing"],
    ] {
        let mut run_args = vec!["run"];
        run_args.extend(args.iter().copied());
        let mut exec_args = vec!["run", "--engine", "wasmtime"];
        exec_args.extend(args.iter().copied());
        let run = f.run(&run_args);
        let exec = f.run(&exec_args);
        assert_eq!(exec.status.code(), run.status.code());
        assert_eq!(exec.stdout, run.stdout);
        assert_eq!(exec.stderr, run.stderr);
    }
    f.write("invalid.wasm", "not wasm");
    for command in ["wasmi", "wasmtime"] {
        let output = f.run(&["run", "--engine", command, "invalid.wasm"]);
        assert!(!output.status.success());
        assert!(String::from_utf8_lossy(&output.stderr).contains("invalid WebAssembly module"));
    }
}

#[cfg(feature = "wasmtime")]
#[test]
fn engine_parity_for_typed_host_import() {
    let f = Fixture::new("memobits-cli");
    f.write("project.toml", "[package]\nname='exec-host'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n");
    f.write(
        "src/main.mb",
        "use host::cli::io::write_i32; fn main() -> i32 { write_i32(42); 7 }",
    );
    let build = f.run(&["build", "--core", "--output", "host.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let run = f.run(&[
        "run",
        "host.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    let exec = f.run(&[
        "run",
        "--engine",
        "wasmtime",
        "host.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(exec.status.success(), "{exec:?}");
    assert_eq!(exec.stdout, b"Host i32: 42\nResult: i32(7)\n");
    assert_eq!(exec.stdout, run.stdout);
    assert_eq!(exec.stderr, run.stderr);
    let no_host = f.run(&["run", "--engine", "wasmtime", "host.wasm"]);
    assert!(!no_host.status.success());
    assert!(String::from_utf8_lossy(&no_host.stderr).contains("--allow console"));
}

#[cfg(not(feature = "wasmtime"))]
#[test]
fn explicit_wasmtime_is_rejected_in_light_builds() {
    let f = Fixture::new("memobits-cli");
    let help = f.run(&["--help"]);
    assert!(help.status.success());
    assert!(!String::from_utf8_lossy(&help.stdout).contains("mb exec"));
    let output = f.run(&["run", "--engine", "wasmtime", "app.wasm"]);
    assert!(!output.status.success());
    assert!(String::from_utf8_lossy(&output.stderr).contains("built without the wasmtime feature"));
}
