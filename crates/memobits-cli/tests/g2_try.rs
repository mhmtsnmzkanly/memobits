//! G2: divergence in branch values and `try ... else`.
use std::{
    fs,
    path::PathBuf,
    process::{Command, Output},
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Fixture(PathBuf);

impl Fixture {
    fn new() -> Self {
        let path = std::env::temp_dir().join(format!(
            "memobits-g2-try-{}-{}",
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

fn read_uleb(bytes: &[u8], cursor: &mut usize) -> u32 {
    let mut value = 0;
    let mut shift = 0;
    loop {
        let byte = bytes[*cursor];
        *cursor += 1;
        value |= u32::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return value;
        }
        shift += 7;
        assert!(shift < 35, "invalid Wasm LEB128");
    }
}

fn write_uleb(mut value: u32, output: &mut Vec<u8>) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        output.push(byte);
        if value == 0 {
            break;
        }
    }
}

/// Lower this test artifact's memory maximum while preserving every other
/// section. The extra page permits the first String blocks and then forces
/// repeated iterations to reuse released blocks.
fn cap_memory(bytes: &[u8]) -> (Vec<u8>, u32, u32) {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0");
    let mut module = bytes[..8].to_vec();
    let mut section_start = 8;
    let mut result = None;
    while section_start < bytes.len() {
        let id = bytes[section_start];
        let mut header_cursor = section_start + 1;
        let payload_len = read_uleb(bytes, &mut header_cursor) as usize;
        let payload_start = header_cursor;
        let section_end = payload_start + payload_len;
        assert!(section_end <= bytes.len(), "truncated Wasm section");
        if id != 5 {
            module.extend_from_slice(&bytes[section_start..section_end]);
        } else {
            assert!(result.is_none(), "unexpected second Wasm memory section");
            let mut cursor = payload_start;
            assert_eq!(read_uleb(bytes, &mut cursor), 1, "expected one memory");
            let limits = read_uleb(bytes, &mut cursor);
            assert_ne!(limits & 1, 0, "expected a declared maximum");
            let initial = read_uleb(bytes, &mut cursor);
            let maximum_start = cursor;
            let old_maximum = read_uleb(bytes, &mut cursor);
            let new_maximum = initial + 1;
            assert!(new_maximum <= old_maximum);

            let mut payload = bytes[payload_start..maximum_start].to_vec();
            // Replace only the maximum LEB, retaining any remaining memories.
            write_uleb(new_maximum, &mut payload);
            payload.extend_from_slice(&bytes[cursor..section_end]);
            module.push(id);
            write_uleb(payload.len() as u32, &mut module);
            module.extend_from_slice(&payload);
            result = Some((initial, new_maximum));
        }
        section_start = section_end;
    }
    let (initial, maximum) = result.expect("Wasm memory section");
    (module, initial, maximum)
}

fn build_wasm(f: &Fixture, name: &str) -> PathBuf {
    let build = f.run(&["build", "--output", name]);
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    f.0.join(name)
}

fn assert_capped_memory(wasm_path: &PathBuf, initial: u32, maximum: u32) {
    let memory = wasmparser::Parser::new(0)
        .parse_all(&fs::read(wasm_path).unwrap())
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("Wasm memory section")
        .unwrap();
    assert_eq!(memory.initial, u64::from(initial));
    assert_eq!(memory.maximum, Some(u64::from(maximum)));
}

fn project(f: &Fixture, name: &str, source: &str) {
    f.write(
        "project.toml",
        &format!("[package]\nname='{name}'\nentry='main::main'\n[build]\nstack_size=4096\n"),
    );
    f.write("src/main.mb", source);
}

fn run_source_and_wasm(f: &Fixture, artifact: &str, source_out: &[u8], wasm_out: &[u8]) {
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(source.stdout, source_out);
    build_wasm(f, artifact);
    let wasm = f.run(&["run", artifact]);
    assert!(
        wasm.status.success(),
        "Wasm failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, wasm_out);
}

fn rejects(f: &Fixture, source: &str, code: &str, text: &str) {
    f.write("src/main.mb", source);
    let check = f.run(&["check"]);
    assert!(!check.status.success(), "expected {code} for:\n{source}");
    let stderr = String::from_utf8_lossy(&check.stderr);
    assert!(stderr.contains(code), "expected {code}, got: {stderr}");
    assert!(stderr.contains(text), "expected `{text}`, got: {stderr}");
}

/// Run the source and Wasm artifacts, then the Wasm artifact again with its
/// memory capped to the initial size plus one page.
fn assert_source_wasm_and_capped(f: &Fixture, artifact: &str, expected: u64) {
    run_source_and_wasm(
        f,
        artifact,
        format!("Result: u32({expected})\n").as_bytes(),
        format!("Result: i32({expected})\n").as_bytes(),
    );
    let wasm_path = f.0.join(artifact);
    let (capped, initial, maximum) = cap_memory(&fs::read(&wasm_path).unwrap());
    fs::write(&wasm_path, capped).unwrap();
    let wasm = f.run(&["run", artifact]);
    assert!(
        wasm.status.success(),
        "capped Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, format!("Result: i32({expected})\n").as_bytes());
    assert_capped_memory(&wasm_path, initial, maximum);
}

const ITERATIONS: u32 = 4_096;
const TEXT_BYTES: usize = 1_024;

const DIVERGE: &str = include_str!("fixtures/g2_try/diverge.mb");

const RESULTS: &str = include_str!("fixtures/g2_try/results.mb");

const HEAP: &str = include_str!("fixtures/g2_try/heap.mb");

const MIX: &str = include_str!("fixtures/g2_try/mix.mb");

const STRESS: &str = r#"type Label { text: string, n: u32 }
type NameError: Error { why: u32 }
fn mk(n: u32) -> string ! NameError {
    let s := "TEXT".concat("");
    if n % 3 == 0 { return Err(NameError { code: 7, why: 5 }); }
    Ok(s)
}
fn lab(n: u32) -> Label ! NameError {
    let s := "TEXT".concat("");
    if n % 3 == 0 { return Err(NameError { code: 7, why: 5 }); }
    let l := Label { text: s, n: n };
    Ok(l)
}
fn so(n: u32) -> string? {
    if n % 3 == 0 { return None; }
    let s := "TEXT".concat("");
    Some(s)
}
fn h_ret(n: u32) -> u32 {
    let s := try mk(n) else e { return e.why + 1000; };
    s.len()
}
fn h_val(n: u32) -> u32 {
    let s := try mk(n) else { let z := "TEXT".concat(""); z };
    s.len()
}
fn h_disc(n: u32) -> u32 {
    try mk(n);
    try so(n);
    1
}
fn h_assign(n: u32) -> u32 {
    var s := "TEXT".concat("");
    s = try mk(n);
    s.len()
}
fn h_lab(n: u32) -> u32 {
    let l := try lab(n) else e { return e.code; };
    l.text.len() + l.n
}
fn h_opt(n: u32) -> u32 {
    let s := try so(n) else { return 2; };
    s.len()
}
fn h_loop() -> u32 {
    var total: u32 = 0;
    var i: u32 = 0;
    loop {
        i += 1;
        if i > 6 { break; }
        let s := try mk(i) else e { continue; };
        total += s.len();
    }
    total
}
fn h_brk() -> u32 {
    var total: u32 = 0;
    var i: u32 = 0;
    loop {
        i += 1;
        let s := try mk(i) else e { break; };
        total += s.len();
    }
    total
}
fn h_nested(n: u32) -> u32 {
    let a := try mk(n) else { return 1; };
    let l := try lab(n + 1) else e { return e.code; };
    a.len() + l.text.len() + l.n
}
fn main() -> u32 {
    var iteration: u32 = 0;
    var total: u32 = 0;
    loop {
        if iteration == ITERATIONS { break; }
        total += h_ret(1) + h_ret(3);
        total += h_val(1) + h_val(3);
        total += h_disc(1) + h_disc(3);
        total += h_assign(1) + h_assign(3);
        total += h_lab(1) + h_lab(3);
        total += h_opt(1) + h_opt(3);
        total += h_loop() + h_brk();
        total += h_nested(1) + h_nested(2) + h_nested(3);
        iteration += 1;
    }
    total
}
"#;

#[test]
fn diverging_branches_join_with_any_type() {
    let f = Fixture::new();
    project(&f, "g2-diverge", DIVERGE);
    run_source_and_wasm(
        &f,
        "g2-diverge.wasm",
        b"Result: u32(190)\n",
        b"Result: i32(190)\n",
    );
}

#[test]
fn try_else_on_results_and_options() {
    let f = Fixture::new();
    project(&f, "g2-results", RESULTS);
    run_source_and_wasm(
        &f,
        "g2-results.wasm",
        b"Result: Ok(u32(136))\n",
        b"Result: Ok(u32(136))\n",
    );
}

#[test]
fn try_else_moves_heap_payloads() {
    let f = Fixture::new();
    project(&f, "g2-heap", HEAP);
    run_source_and_wasm(
        &f,
        "g2-heap.wasm",
        b"Result: u32(138)\n",
        b"Result: i32(138)\n",
    );
}

#[test]
fn try_else_nested_and_in_loops() {
    let f = Fixture::new();
    project(&f, "g2-mix", MIX);
    run_source_and_wasm(
        &f,
        "g2-mix.wasm",
        b"Result: u32(151)\n",
        b"Result: i32(151)\n",
    );
}

#[test]
fn try_release_heap_payloads_exactly_under_capped_memory() {
    let f = Fixture::new();
    let text = "x".repeat(TEXT_BYTES);
    project(
        &f,
        "g2-try-stress",
        &STRESS
            .replace("TEXT", &text)
            .replace("ITERATIONS", &ITERATIONS.to_string()),
    );
    let t = TEXT_BYTES as u64;
    // h_ret t+1005; h_val 2t; h_disc 2; h_assign 2t; h_lab t+8; h_opt t+2;
    // h_loop 4t; h_brk 2t; h_nested (2t+2)+7+1.
    let per_iteration = 15 * t + 1027;
    assert_source_wasm_and_capped(
        &f,
        "g2-try-stress.wasm",
        per_iteration * u64::from(ITERATIONS),
    );
}

#[test]
fn try_and_divergence_misuse_is_rejected() {
    let f = Fixture::new();
    project(&f, "g2-negatives", "fn main() -> u32 { 0 }");
    let wrap = |body: &str| {
        format!(
            "fn r() -> u32 ! Error {{ Ok(1) }}\nfn o() -> u32? {{ Some(1) }}\nfn g() -> u32 {{ {body} }}\nfn main() -> u32 {{ g() }}\n"
        )
    };
    rejects(
        &f,
        &wrap("let x := try r() else e { \"no\" }; x"),
        "TE013",
        "`try` handler must produce u32 or exit",
    );
    rejects(
        &f,
        &wrap("let x := try r() else e { e }; x"),
        "TE013",
        "`try` handler must produce u32 or exit",
    );
    rejects(
        &f,
        &wrap("let x := try o() else e { 0 }; x"),
        "TE030",
        "has no error to bind",
    );
    rejects(
        &f,
        &wrap("let x := try 5 else { 0 }; x"),
        "TE029",
        "`try` requires a `T ! E` or `T?` value, found i32",
    );
    rejects(
        &f,
        "type S [A, B]\nfn g(s: S) -> u32 { let x := try s else { 0 }; x }\nfn main() -> u32 { 0 }\n",
        "TE029",
        "`try` requires a `T ! E` or `T?` value, found S",
    );
    rejects(
        &f,
        &wrap("let x := try r(); x"),
        "SE002",
        "`try` needs `else`",
    );
    rejects(&f, &wrap("try r()"), "SE002", "`try` needs `else`");
    rejects(
        &f,
        &wrap("if try r() { 1 } else { 2 }"),
        "SE002",
        "`try` needs `else`",
    );
    rejects(
        &f,
        &wrap("var x: u32 = 0; x += try r(); x"),
        "SE002",
        "supports only plain `=` assignment",
    );
    rejects(
        &f,
        &wrap("let x := try r() else { let q := 1; }; x"),
        "TE013",
        "`try` handler must produce u32",
    );
    rejects(
        &f,
        "fn take(s: string) -> string ! Error { Ok(s) }\nfn main() -> u32 { var s := \"ab\".concat(\"\"); s = try take(s); s.len() }\n",
        "BE001",
        "unavailable after a move",
    );
    // A diverging branch joins with any type, but real mismatches remain.
    rejects(
        &f,
        &wrap("let x := if true { \"a\" } else { 1 }; 0"),
        "TE013",
        "if branches have incompatible types",
    );
    rejects(
        &f,
        &wrap("let x := match o() { Some(v) => \"a\", None => 1 }; 0"),
        "TE013",
        "match arms have incompatible types",
    );
}
