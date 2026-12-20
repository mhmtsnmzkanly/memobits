mod common;

use common::Fixture;
use std::fs;

fn fixture() -> Fixture {
    let f = Fixture::new("memobits-host-capability");
    fs::create_dir(f.0.join("src")).unwrap();
    f
}

fn wasm_section(module: &mut Vec<u8>, id: u8, payload: &[u8]) {
    assert!(payload.len() < 128, "fixture section uses one-byte lengths");
    module.extend([id, payload.len() as u8]);
    module.extend_from_slice(payload);
}

fn wasm_name(name: &str, output: &mut Vec<u8>) {
    assert!(name.len() < 128, "fixture name uses one-byte lengths");
    output.push(name.len() as u8);
    output.extend_from_slice(name.as_bytes());
}

// Imports memobits:console.write_i32, calls it with 42, then returns 7 from
// `main`. `import_type` selects the import's Wasm type for rejection coverage.
fn guest_module(import_type: u8, body: &[u8]) -> Vec<u8> {
    let mut module = b"\0asm\x01\0\0\0".to_vec();

    let types = [0x02, 0x60, 0x01, 0x7f, 0x00, 0x60, 0x00, 0x01, 0x7f];
    wasm_section(&mut module, 1, &types);

    let mut import = vec![0x01];
    wasm_name("memobits:console", &mut import);
    wasm_name("write_i32", &mut import);
    import.extend([0x00, import_type]);
    wasm_section(&mut module, 2, &import);
    wasm_section(&mut module, 3, &[0x01, 0x01]);

    let mut exports = vec![0x01];
    wasm_name("main", &mut exports);
    exports.extend([0x00, 0x01]);
    wasm_section(&mut module, 7, &exports);

    let mut code = vec![0x01, body.len() as u8];
    code.extend_from_slice(body);
    wasm_section(&mut module, 10, &code);
    module
}

fn guest_module_with_console_write() -> Vec<u8> {
    guest_module(0, &[0x00, 0x41, 0x2a, 0x10, 0x00, 0x41, 0x07, 0x0b])
}

const HOST_MANIFEST: &str = "[package]\nname='host-guest'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n";

#[test]
fn cli_profile_links_one_typed_capability_for_wasm_guests() {
    let fixture = fixture();
    fixture.write("project.toml", HOST_MANIFEST.as_bytes());
    fixture.write("guest.wasm", guest_module_with_console_write());

    let output = fixture.run(&[
        "run",
        "guest.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"Host i32: 42\nResult: i32(7)\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn source_extern_declaration_calls_typed_import_in_run_build_and_artifact_run() {
    let fixture = fixture();
    fixture.write("project.toml", HOST_MANIFEST.as_bytes());
    fixture.write(
        "src/main.mb",
        b"use host::cli::io::write_i32; fn main() -> i32 { write_i32(42); 7 }",
    );

    let source = fixture.run(&["run", "--allow", "console"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, b"Host i32: 42\nResult: i32(7)\n");

    let build = fixture.run(&["build", "--core", "--output", "host-guest.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let artifact = fixture.run(&[
        "run",
        "host-guest.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

#[test]
fn source_extern_must_match_manifest_profile_and_signature() {
    let fixture = fixture();
    fixture.write(
        "project.toml",
        b"[package]\nname='host-mismatch'\n[host.cli]\nentry='main::main'\n",
    );
    fixture.write(
        "src/main.mb",
        b"use host::cli::io::write_i32; fn main() { write_i32(42); }",
    );
    let missing = fixture.run(&["run", "--allow", "console"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(missing.stdout.is_empty());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("request console"));

    fixture.write("project.toml", HOST_MANIFEST.as_bytes());
    fixture.write(
        "src/main.mb",
        b"extern fn write_i32(value: u32); fn main() { write_i32(42); }",
    );
    let wrong_signature = fixture.run(&["run", "--allow", "console"]);
    assert!(!wrong_signature.status.success(), "{wrong_signature:?}");
    assert!(wrong_signature.stdout.is_empty());
    assert!(
        String::from_utf8_lossy(&wrong_signature.stderr).contains("host::cli"),
        "{wrong_signature:?}"
    );
}

#[test]
fn undeclared_and_mismatched_guest_imports_fail_before_guest_execution() {
    let fixture = fixture();
    fixture.write(
        "project.toml",
        b"[package]\nname='no-host'\n[host.cli]\nentry='main::main'\n",
    );
    fixture.write("guest.wasm", guest_module_with_console_write());

    let undeclared = fixture.run(&[
        "run",
        "guest.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(!undeclared.status.success());
    assert!(undeclared.stdout.is_empty());
    assert!(String::from_utf8_lossy(&undeclared.stderr).contains("RE002"));

    fixture.write("project.toml", HOST_MANIFEST.as_bytes());
    // Import type 1 is () -> i32. This body calls that signature, discards its
    // result, then returns 7; the configured profile must reject the mismatch.
    let mismatched = guest_module(1, &[0x00, 0x10, 0x00, 0x1a, 0x41, 0x07, 0x0b]);
    fixture.write("mismatched.wasm", &mismatched);
    let mismatch = fixture.run(&[
        "run",
        "mismatched.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(!mismatch.status.success());
    assert!(mismatch.stdout.is_empty());
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("RE002"));
}

#[test]
fn guest_output_survives_a_later_runtime_trap_without_a_result_report() {
    let fixture = fixture();
    fixture.write("project.toml", HOST_MANIFEST.as_bytes());
    // Call the host, then trap with unreachable instead of returning a value.
    let guest = guest_module(0, &[0x00, 0x41, 0x2a, 0x10, 0x00, 0x00, 0x0b]);
    fixture.write("trap.wasm", &guest);

    let output = fixture.run(&[
        "run",
        "trap.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert_eq!(output.status.code(), Some(1), "{output:?}");
    assert_eq!(output.stdout, b"Host i32: 42\n");
    assert!(String::from_utf8_lossy(&output.stderr).contains("RE007"));
}

const WRITE_STR_MANIFEST: &str = "[package]\nname='write-str-guest'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n";

const WRITE_STR_NO_ALLOC_MANIFEST: &str = "[package]\nname='write-str-no-alloc'\n[host.cli]\nentry='main::main'\nallocator='fixed'\npermissions.required=['console']\n";

fn wasm_has_memory_grow(bytes: &[u8]) -> bool {
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::CodeSectionEntry(body) = payload.unwrap() {
            for op in body.get_operators_reader().unwrap() {
                if matches!(op.unwrap(), wasmparser::Operator::MemoryGrow { .. }) {
                    return true;
                }
            }
        }
    }
    false
}

#[test]
fn write_str_owned_supports_utf8_empty_heap_interpolation_and_fn_value_across_engines() {
    let fixture = fixture();
    fixture.write("project.toml", WRITE_STR_MANIFEST.as_bytes());
    fixture.write(
        "src/main.mb",
        r#"use host::cli::io::write_owned as write_str;

fn call_it(f: fn(string), s: string) {
    f(s);
}

fn main() -> i32 {
    write_str("");
    write_str("ASCII ");
    write_str("Merhaba dünya ğüşıöç 日本語 🚀\n");
    let joined := "heap:".concat("ok\n");
    write_str(joined);
    let n := 42;
    write_str("n={n}\n");
    call_it(write_str, "via-fn\n");
    7
}
"#
        .as_bytes(),
    );

    let expected = "ASCII Merhaba dünya ğüşıöç 日本語 🚀\nheap:ok\nn=42\nvia-fn\nResult: i32(7)\n";

    let source = fixture.run(&["run", "--allow", "console"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(String::from_utf8(source.stdout).unwrap(), expected);

    let build = fixture.run(&["build", "--core", "--output", "write-str.wasm"]);
    assert!(build.status.success(), "{build:?}");

    let wasmi = fixture.run(&[
        "run",
        "write-str.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(wasmi.status.success(), "{wasmi:?}");
    assert_eq!(String::from_utf8(wasmi.stdout).unwrap(), expected);

    #[cfg(feature = "wasmtime")]
    {
        let wasmtime = fixture.run(&[
            "run",
            "--engine",
            "wasmtime",
            "write-str.wasm",
            "--project",
            "project.toml",
            "--allow",
            "console",
        ]);
        assert!(wasmtime.status.success(), "{wasmtime:?}");
        assert_eq!(String::from_utf8(wasmtime.stdout).unwrap(), expected);
    }

    // Running a write_str artifact without a grant must fail closed.
    let no_project = fixture.run(&["run", "write-str.wasm"]);
    assert!(!no_project.status.success(), "{no_project:?}");
    assert!(no_project.stdout.is_empty());
    let stderr = String::from_utf8_lossy(&no_project.stderr);
    assert!(stderr.contains("--allow console"));

    #[cfg(feature = "wasmtime")]
    {
        let no_project_exec = fixture.run(&["run", "--engine", "wasmtime", "write-str.wasm"]);
        assert!(!no_project_exec.status.success(), "{no_project_exec:?}");
        assert!(no_project_exec.stdout.is_empty());
        let stderr = String::from_utf8_lossy(&no_project_exec.stderr);
        assert!(stderr.contains("--allow console"));
    }
}

#[test]
fn write_str_borrow_supports_reuse_slices_and_no_alloc() {
    let fixture = fixture();
    fixture.write("project.toml", WRITE_STR_NO_ALLOC_MANIFEST.as_bytes());
    fixture.write(
        "src/main.mb",
        r#"use host::cli::io::write_str;

fn emit_twice(msg: borrow string) {
    write_str(msg);
    write_str(msg);
}

fn main() -> i32 {
    let greeting := "hello-world!";
    emit_twice(greeting.borrow());
    match greeting.view(0, 5) {
        Some(part) => write_str(part),
        None => {},
    }
    let empty := "";
    write_str(empty.borrow());
    0
}
"#
        .as_bytes(),
    );

    let expected = "hello-world!hello-world!helloResult: i32(0)\n";

    let source = fixture.run(&["run", "--allow", "console"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(String::from_utf8(source.stdout).unwrap(), expected);

    let build = fixture.run(&["build", "--core", "--output", "no-alloc-borrow.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = fs::read(fixture.0.join("no-alloc-borrow.wasm")).unwrap();
    assert!(
        !wasm_has_memory_grow(&wasm),
        "allocator='fixed' write_str build must not emit memory.grow"
    );

    let wasmi = fixture.run(&[
        "run",
        "no-alloc-borrow.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(wasmi.status.success(), "{wasmi:?}");
    assert_eq!(String::from_utf8(wasmi.stdout).unwrap(), expected);

    #[cfg(feature = "wasmtime")]
    {
        let wasmtime = fixture.run(&[
            "run",
            "--engine",
            "wasmtime",
            "no-alloc-borrow.wasm",
            "--project",
            "project.toml",
            "--allow",
            "console",
        ]);
        assert!(wasmtime.status.success(), "{wasmtime:?}");
        assert_eq!(String::from_utf8(wasmtime.stdout).unwrap(), expected);
    }
}

#[test]
fn write_str_owned_static_literal_works_with_alloc_false() {
    let fixture = fixture();
    fixture.write("project.toml", WRITE_STR_NO_ALLOC_MANIFEST.as_bytes());
    fixture.write(
        "src/main.mb",
        b"use host::cli::io::write_owned as write_str;\nfn main() -> i32 { write_str(\"static-only\\n\"); 3 }\n",
    );

    let expected = "static-only\nResult: i32(3)\n";
    let source = fixture.run(&["run", "--allow", "console"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(String::from_utf8(source.stdout).unwrap(), expected);

    let build = fixture.run(&["build", "--core", "--output", "no-alloc-owned.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = fs::read(fixture.0.join("no-alloc-owned.wasm")).unwrap();
    assert!(
        !wasm_has_memory_grow(&wasm),
        "allocator='fixed' static write_str build must not emit memory.grow"
    );

    let wasmi = fixture.run(&[
        "run",
        "no-alloc-owned.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(wasmi.status.success(), "{wasmi:?}");
    assert_eq!(String::from_utf8(wasmi.stdout).unwrap(), expected);

    #[cfg(feature = "wasmtime")]
    {
        let wasmtime = fixture.run(&[
            "run",
            "--engine",
            "wasmtime",
            "no-alloc-owned.wasm",
            "--project",
            "project.toml",
            "--allow",
            "console",
        ]);
        assert!(wasmtime.status.success(), "{wasmtime:?}");
        assert_eq!(String::from_utf8(wasmtime.stdout).unwrap(), expected);
    }
}

fn read_uleb(bytes: &[u8], cursor: &mut usize) -> u32 {
    let mut value = 0u32;
    let mut shift = 0;
    loop {
        let byte = bytes[*cursor];
        *cursor += 1;
        value |= u32::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return value;
        }
        shift += 7;
    }
}

fn write_uleb(mut value: u32, out: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if value == 0 {
            return;
        }
    }
}

fn cap_memory(bytes: &[u8]) -> Vec<u8> {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0");
    let mut module = bytes[..8].to_vec();
    let mut section_start = 8;
    let mut capped = false;
    while section_start < bytes.len() {
        let id = bytes[section_start];
        let mut header_cursor = section_start + 1;
        let payload_len = read_uleb(bytes, &mut header_cursor) as usize;
        let payload_start = header_cursor;
        let section_end = payload_start + payload_len;
        if id != 5 {
            module.extend_from_slice(&bytes[section_start..section_end]);
        } else {
            let mut cursor = payload_start;
            assert_eq!(read_uleb(bytes, &mut cursor), 1, "expected one memory");
            let limits = read_uleb(bytes, &mut cursor);
            assert_ne!(limits & 1, 0, "expected a declared maximum");
            let initial = read_uleb(bytes, &mut cursor);
            let maximum_start = cursor;
            let _old_maximum = read_uleb(bytes, &mut cursor);
            let mut payload = bytes[payload_start..maximum_start].to_vec();
            write_uleb(initial + 1, &mut payload);
            payload.extend_from_slice(&bytes[cursor..section_end]);
            module.push(id);
            write_uleb(payload.len() as u32, &mut module);
            module.extend_from_slice(&payload);
            capped = true;
        }
        section_start = section_end;
    }
    assert!(capped, "expected a Wasm memory section");
    module
}

#[test]
fn write_str_repeated_heap_calls_do_not_leak() {
    let fixture = fixture();
    fixture.write("project.toml", WRITE_STR_MANIFEST.as_bytes());
    // 2000 iterations of a 128-byte heap string (~256 KiB total) under a 1-page
    // (64 KiB) heap cap would trap with allocation failure if owned string
    // arguments were not released after write_str returns.
    fixture.write(
        "src/main.mb",
        r#"use host::cli::io::write_owned as write_str;

fn main() -> i32 {
    let chunk := "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    var i := 0;
    loop {
        if i >= 2000 { break; }
        write_str(chunk.concat(chunk.borrow()));
        i = i + 1;
    }
    i
}
"#
        .as_bytes(),
    );

    let build = fixture.run(&["build", "--core", "--output", "no-leak.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm_path = fixture.0.join("no-leak.wasm");
    let capped = cap_memory(&fs::read(&wasm_path).unwrap());
    let header = memobits_package_abi::artifact::Header::read(&capped)
        .unwrap()
        .unwrap();
    fs::write(
        wasm_path.with_extension("json"),
        header.locator_json("no-leak.wasm", &capped).unwrap(),
    )
    .unwrap();
    common::write_rewritten_wasm(&wasm_path, capped);

    let run = fixture.run(&[
        "run",
        "no-leak.wasm",
        "--project",
        "project.toml",
        "--allow",
        "console",
    ]);
    assert!(run.status.success(), "{run:?}");
    let stdout = String::from_utf8(run.stdout).unwrap();
    assert!(stdout.ends_with("Result: i32(2000)\n"));
    assert_eq!(stdout.len(), 2000 * 128 + "Result: i32(2000)\n".len());
}

#[test]
fn write_str_rejects_missing_manifest_and_wrong_signatures() {
    let fixture = fixture();
    fixture.write(
        "project.toml",
        b"[package]\nname='no-write-str'\n[host.cli]\nentry='main::main'\n",
    );
    fixture.write(
        "src/main.mb",
        b"use host::cli::io::write_owned as write_str; fn main() { write_str(\"hi\"); }",
    );
    let missing = fixture.run(&["check"]);
    assert!(!missing.status.success(), "{missing:?}");
    assert!(String::from_utf8_lossy(&missing.stderr).contains("request console"));

    fixture.write("project.toml", WRITE_STR_MANIFEST.as_bytes());
    for bad_decl in [
        "extern fn write_str(text: share string); fn main() {}",
        "extern fn write_str(text: i32); fn main() {}",
        "extern fn write_str(text: string) -> i32; fn main() {}",
        "extern fn write_str(); fn main() {}",
    ] {
        fixture.write("src/main.mb", bad_decl.as_bytes());
        let check = fixture.run(&["check"]);
        assert!(!check.status.success(), "{bad_decl}: {check:?}");
        assert!(
            String::from_utf8_lossy(&check.stderr).contains("host::cli"),
            "{bad_decl}: {check:?}"
        );
    }
}

const READ_LINE_MANIFEST: &str = "[package]\nname='read-line-guest'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n";

const READ_LINE_ECHO: &str = r#"use host::cli::io::read_line;
use host::cli::io::write_str;

fn main() -> u32 {
    var bytes := 0u32;
    var lines := 0u32;
    loop {
        match read_line() {
            Some(line) => {
                write_str("[");
                write_str(line.borrow());
                write_str("]\n");
                bytes += line.len();
                lines += 1;
            },
            None => { return bytes * 100 + lines; },
        }
    }
}
"#;

#[test]
fn read_line_returns_owned_lines_without_endings_until_eof_across_engines() {
    let fixture = fixture();
    fixture.write("project.toml", READ_LINE_MANIFEST.as_bytes());
    fixture.write("src/main.mb", READ_LINE_ECHO.as_bytes());

    // CRLF and LF endings are stripped, an empty line is `Some("")`, and a
    // final line without an ending is still delivered before EOF.
    let input = "héllo\r\n\nwörld 😀\nlast".as_bytes();
    let output = "[héllo]\n[]\n[wörld 😀]\n[last]\n";
    // Source runs print the declared `u32`; artifacts only know the Wasm `i32`.
    let expected = format!("{output}Result: u32(2104)\n");
    let artifact_expected = format!("{output}Result: i32(2104)\n");

    let source = fixture.run_with_stdin(&["run", "--allow", "console"], input);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(String::from_utf8(source.stdout).unwrap(), expected);

    let build = fixture.run(&["build", "--core", "--output", "read-line.wasm"]);
    assert!(build.status.success(), "{build:?}");

    let wasmi = fixture.run_with_stdin(
        &[
            "run",
            "read-line.wasm",
            "--project",
            "project.toml",
            "--allow",
            "console",
        ],
        input,
    );
    assert!(wasmi.status.success(), "{wasmi:?}");
    assert_eq!(String::from_utf8(wasmi.stdout).unwrap(), artifact_expected);

    #[cfg(feature = "wasmtime")]
    {
        let wasmtime = fixture.run_with_stdin(
            &[
                "run",
                "--engine",
                "wasmtime",
                "read-line.wasm",
                "--project",
                "project.toml",
                "--allow",
                "console",
            ],
            input,
        );
        assert!(wasmtime.status.success(), "{wasmtime:?}");
        assert_eq!(
            String::from_utf8(wasmtime.stdout).unwrap(),
            artifact_expected
        );
    }

    // Empty input is immediate EOF.
    let empty = fixture.run_with_stdin(&["run", "--allow", "console"], b"");
    assert!(empty.status.success(), "{empty:?}");
    assert_eq!(String::from_utf8(empty.stdout).unwrap(), "Result: u32(0)\n");

    // Running the artifact without a grant must fail closed.
    let no_project = fixture.run(&["run", "read-line.wasm"]);
    assert!(!no_project.status.success(), "{no_project:?}");
    assert!(String::from_utf8_lossy(&no_project.stderr).contains("--allow console"));
}

#[test]
fn read_line_rejects_invalid_utf8_and_requires_the_alloc_layer() {
    let fixture = fixture();
    fixture.write("project.toml", READ_LINE_MANIFEST.as_bytes());
    fixture.write("src/main.mb", READ_LINE_ECHO.as_bytes());
    let invalid = fixture.run_with_stdin(&["run", "--allow", "console"], b"ok\n\xff\xfe\n");
    assert!(!invalid.status.success(), "{invalid:?}");
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("invalid UTF-8"));

    let no_alloc = "[package]\nname='read-line-no-alloc'\n[host.cli]\nentry='main::main'\nallocator='fixed'\npermissions.required=['console']\n";
    fixture.write("project.toml", no_alloc.as_bytes());
    fixture.write(
        "src/main.mb",
        b"use host::cli::io::read_line;\nfn main() -> u32 {\n    match read_line() { Some(line) => line.len(), None => 0 }\n}\n",
    );
    let rejected = fixture.run(&["build", "--core", "--output", "no-alloc.wasm"]);
    assert!(!rejected.status.success(), "{rejected:?}");
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("read_line"));
}

#[test]
fn read_line_handles_a_long_loop_of_large_lines() {
    let fixture = fixture();
    fixture.write("project.toml", READ_LINE_MANIFEST.as_bytes());
    // 40,000 lines of 4 KiB each. This checks long-loop behavior only; that
    // each line's block is released was verified by comparing peak memory for
    // 10 and 1,000,000 lines (see the progress ledger).
    fixture.write(
        "src/main.mb",
        b"use host::cli::io::read_line;\nfn main() -> u32 {\n    var n := 0u32;\n    loop {\n        match read_line() {\n            Some(line) => { n += line.len() % 2; },\n            None => { return n; },\n        }\n    }\n}\n",
    );
    let line = format!("{}\n", "x".repeat(4095));
    let input = line.repeat(40_000);
    let run = fixture.run_with_stdin(&["run", "--allow", "console"], input.as_bytes());
    assert!(run.status.success(), "{run:?}");
    assert_eq!(
        String::from_utf8(run.stdout).unwrap(),
        "Result: u32(40000)\n"
    );
}

const SIZED_READ_MANIFEST: &str = "[package]\nname='sized-read'\n[host.cli]\nentry='main::main'\nallocator='fixed'\npermissions.required=['console']\n";

const SIZED_READ_SOURCE: &str = r#"use host::cli::io::read_line_into;
use host::cli::io::read_into;

fn main() -> u32 {
    var line: array<u8, 16> = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let n := read_line_into(line.share());
    var raw: array<u8, 8> = [0, 0, 0, 0, 0, 0, 0, 0];
    let m := read_into(raw.share());
    if n < 0 {
        return 1000 + m;
    }
    n as u32 * 10000 + line[0] as u32 * 100 + m
}
"#;

#[test]
fn sized_reads_fill_array_buffers_without_the_alloc_layer_across_engines() {
    let fixture = fixture();
    fixture.write("project.toml", SIZED_READ_MANIFEST.as_bytes());
    fixture.write("src/main.mb", SIZED_READ_SOURCE.as_bytes());

    // "AB" is 2 bytes (CRLF stripped, first byte 65) and "xyz" is read raw.
    let input = b"AB\r\nxyz";
    let source = fixture.run_with_stdin(&["run", "--allow", "console"], input);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(
        String::from_utf8(source.stdout).unwrap(),
        "Result: u32(26503)\n"
    );

    let build = fixture.run(&["build", "--core", "--output", "sized.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = fs::read(fixture.0.join("sized.wasm")).unwrap();
    assert!(
        !wasm_has_memory_grow(&wasm),
        "allocator='fixed' sized reads must not emit memory.grow"
    );

    let wasmi = fixture.run_with_stdin(
        &[
            "run",
            "sized.wasm",
            "--project",
            "project.toml",
            "--allow",
            "console",
        ],
        input,
    );
    assert!(wasmi.status.success(), "{wasmi:?}");
    assert_eq!(
        String::from_utf8(wasmi.stdout).unwrap(),
        "Result: i32(26503)\n"
    );

    #[cfg(feature = "wasmtime")]
    {
        let wasmtime = fixture.run_with_stdin(
            &[
                "run",
                "--engine",
                "wasmtime",
                "sized.wasm",
                "--project",
                "project.toml",
                "--allow",
                "console",
            ],
            input,
        );
        assert!(wasmtime.status.success(), "{wasmtime:?}");
        assert_eq!(
            String::from_utf8(wasmtime.stdout).unwrap(),
            "Result: i32(26503)\n"
        );
    }

    // EOF: read_line_into returns -1 and read_into returns 0.
    let eof = fixture.run_with_stdin(&["run", "--allow", "console"], b"");
    assert!(eof.status.success(), "{eof:?}");
    assert_eq!(
        String::from_utf8(eof.stdout).unwrap(),
        "Result: u32(1000)\n"
    );

    // A line longer than the buffer fails closed instead of truncating.
    let long = fixture.run_with_stdin(&["run", "--allow", "console"], b"0123456789abcdefXYZ\n");
    assert!(!long.status.success(), "{long:?}");
    assert!(String::from_utf8_lossy(&long.stderr).contains("longer than the buffer"));
}

#[test]
fn sized_reads_reject_wrong_declarations() {
    let fixture = fixture();
    fixture.write("project.toml", SIZED_READ_MANIFEST.as_bytes());
    // Not an array<u8, N>, and not a `share` parameter.
    for source in [
        "extern fn read_into(buffer: share array<u32, 8>) -> u32;\nfn main() -> u32 { 0 }\n",
        "extern fn read_into(buffer: borrow array<u8, 8>) -> u32;\nfn main() -> u32 { 0 }\n",
        "extern fn read_into(buffer: share array<u8, 8>) -> i32;\nfn main() -> u32 { 0 }\n",
    ] {
        fixture.write("src/main.mb", source.as_bytes());
        let check = fixture.run(&["check"]);
        assert!(!check.status.success(), "{source}: {check:?}");
        assert!(
            String::from_utf8_lossy(&check.stderr).contains("host::cli"),
            "{source}"
        );
    }
}

const VIEW_STR_MANIFEST: &str = "[package]\nname='view-str'\n[host.cli]\nentry='main::main'\nallocator='fixed'\npermissions.required=['console']\n";

const VIEW_STR_SOURCE: &str = r#"use host::cli::io::read_line_into;

fn main() -> u32 {
    var line: array<u8, 32> = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let n := read_line_into(line.share());
    if n < 0 {
        return 1;
    }
    match line.view_str(0, n as u32) {
        Some(text) => match text.find("=") {
            Some(at) => at * 1000 + text.len(),
            None => 2,
        },
        None => 3,
    }
}
"#;

#[test]
fn view_str_processes_alloc_free_input_across_engines() {
    let fixture = fixture();
    fixture.write("project.toml", VIEW_STR_MANIFEST.as_bytes());
    fixture.write("src/main.mb", VIEW_STR_SOURCE.as_bytes());

    // "key=héllo" is 10 bytes with `=` at byte 3; the other lines select the
    // no-separator, invalid-UTF-8 and EOF results.
    let cases: [(&[u8], &str); 4] = [
        ("key=héllo\n".as_bytes(), "3010"),
        (b"abc\n", "2"),
        (b"\xff\xfe\n", "3"),
        (b"", "1"),
    ];
    let build = fixture.run(&["build", "--core", "--output", "view.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let wasm = fs::read(fixture.0.join("view.wasm")).unwrap();
    assert!(
        !wasm_has_memory_grow(&wasm),
        "allocator='fixed' view_str must not emit memory.grow"
    );
    for (input, value) in cases {
        let source = fixture.run_with_stdin(&["run", "--allow", "console"], input);
        assert!(source.status.success(), "{source:?}");
        assert_eq!(
            String::from_utf8(source.stdout).unwrap(),
            format!("Result: u32({value})\n")
        );
        let wasmi = fixture.run_with_stdin(
            &[
                "run",
                "view.wasm",
                "--project",
                "project.toml",
                "--allow",
                "console",
            ],
            input,
        );
        assert_eq!(
            String::from_utf8(wasmi.stdout).unwrap(),
            format!("Result: i32({value})\n")
        );
        #[cfg(feature = "wasmtime")]
        {
            let wasmtime = fixture.run_with_stdin(
                &[
                    "run",
                    "--engine",
                    "wasmtime",
                    "view.wasm",
                    "--project",
                    "project.toml",
                    "--allow",
                    "console",
                ],
                input,
            );
            assert_eq!(
                String::from_utf8(wasmtime.stdout).unwrap(),
                format!("Result: i32({value})\n")
            );
        }
    }
}

#[test]
fn view_str_keeps_its_buffer_borrowed_and_checks_the_receiver() {
    let fixture = fixture();
    fixture.write("project.toml", VIEW_STR_MANIFEST.as_bytes());
    for (source, expected) in [
        (
            "fn main() -> u32 {\n    var b: array<u8, 4> = [65, 66, 67, 68];\n    match b.view_str(0, 4) {\n        Some(s) => { b[0] = 66; s.len() }\n        None => 0,\n    }\n}\n",
            "cannot write `b[0]` while it is borrowed",
        ),
        (
            "fn main() -> u32 {\n    var b: array<u32, 2> = [65, 66];\n    match b.view_str(0, 2) { Some(s) => s.len(), None => 0 }\n}\n",
            "view_str() requires a fixed byte array",
        ),
        (
            "fn text(b: borrow array<u8, 4>) -> (borrow string)? from b {\n    b.view_str(0, 4)\n}\nfn main() -> u32 { 0 }\n",
            "must be a `borrow string` or `share string` parameter",
        ),
    ] {
        fixture.write("src/main.mb", source.as_bytes());
        let check = fixture.run(&["check"]);
        assert!(!check.status.success(), "{source}: {check:?}");
        assert!(
            String::from_utf8_lossy(&check.stderr).contains(expected),
            "{source}: {}",
            String::from_utf8_lossy(&check.stderr)
        );
    }
}

fn engines() -> &'static [&'static str] {
    &[
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ]
}

#[test]
fn redirected_streams_preserve_raw_bytes_and_return_the_guest_status() {
    let f = fixture();
    f.write(
        "project.toml",
        format!("{HOST_MANIFEST}allocator='fixed'\n"),
    );
    f.write(
        "src/main.mb",
        r#"
use host::cli::io;
use host::cli::io::write_bytes;
fn main() -> i32 {
    assert(io::is_terminal(1) == 0);
    assert(io::is_terminal(2) == 0);
    let data: array<u8, 3> = [0, 255, 65];
    io::write_str("out");
    assert(write_bytes(data.borrow()) == 3);
    io::write_byte(data[1] as u32);
    io::flush(1);
    io::write_error("é");
    io::flush(2);
    17
}
"#,
    );
    let build = f.run(&["build", "--core", "--output", "streams.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for &engine in engines() {
        for mut args in [
            vec!["run", "--engine", engine],
            vec!["run", "--engine", engine, "streams.wasm"],
        ] {
            args.extend(["--allow", "console", "--exit-code"]);
            let out = f.run(&args);
            assert_eq!(out.status.code(), Some(17), "{out:?}");
            assert_eq!(out.stdout, b"out\0\xffA\xff");
            assert_eq!(out.stderr, "é".as_bytes());
        }
    }
}

#[test]
fn optional_stream_denials_precede_io_and_argument_validation() {
    let f = fixture();
    f.write(
        "project.toml",
        HOST_MANIFEST.replace("required", "optional"),
    );
    f.write(
        "src/main.mb",
        r#"
use host::cli::io;
use host::cli::io::write_bytes;
fn main() -> i32 {
    let data: array<u8, 1> = [65];
    assert(write_bytes(data.borrow()).is_err());
    assert(io::write_error("denied").is_err());
    assert(io::write_byte(256).is_err());
    assert(io::flush(0).is_err());
    assert(io::is_terminal(99).is_err());
    42
}
"#,
    );
    for &engine in engines() {
        let out = f.run(&["run", "--engine", engine]);
        assert_eq!(out.stdout, b"Result: i32(42)\n", "{out:?}");
        assert!(out.stderr.is_empty(), "{out:?}");
    }
}

#[test]
fn exit_code_is_opt_in_bounded_and_handles_returned_errors() {
    let f = fixture();
    f.write(
        "project.toml",
        "[package]\nname='status'\n[host.cli]\nentry='main::main'\n",
    );
    for (entry, code) in [
        ("fn main() {}", 0),
        ("fn main() -> i32 { 255 }", 255),
        ("fn main() -> i32 ! Error { Ok(42) }", 42),
        ("fn main() -> i32 ! Error { Err(Error { code: 9 }) }", 9),
        ("fn main() -> i32 ! Error { Err(Error { code: 0 }) }", 1),
        ("fn main() -> i32 ! Error { Err(Error { code: 256 }) }", 1),
    ] {
        f.write("src/main.mb", entry);
        for &engine in engines() {
            let out = f.run(&["run", "--engine", engine, "--exit-code"]);
            assert_eq!(out.status.code(), Some(code), "{entry} {out:?}");
            assert!(
                out.stdout.is_empty() && out.stderr.is_empty(),
                "{entry} {out:?}"
            );
        }
    }
    for entry in [
        "fn main() -> i32 { -1 }",
        "fn main() -> i32 { 256 }",
        "fn main() -> f32 { 1.0f }",
    ] {
        f.write("src/main.mb", entry);
        let out = f.run(&["run", "--exit-code"]);
        assert!(!out.status.success());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("--exit-code"),
            "{out:?}"
        );
        assert!(f.run(&["run"]).status.success());
    }
    assert!(!f
        .run(&["run", "--exit-code", "--exit-code"])
        .status
        .success());
}
