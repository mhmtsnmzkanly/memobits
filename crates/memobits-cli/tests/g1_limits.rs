//! G1 limits: `if`/`match` owner values outside `replace`, struct literals as
//! function tail expressions, and nested `List<List<T>>`.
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
            "memobits-g1-limits-{}-{}",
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

const FORMS: &str = include_str!("fixtures/g1_limits/forms.mb");
const TAIL: &str = include_str!("fixtures/g1_limits/tail.mb");
const NESTED: &str = include_str!("fixtures/g1_limits/nested.mb");

#[test]
fn if_and_match_owner_values_work_in_every_position() {
    let f = Fixture::new();
    project(&f, "g1-forms", FORMS);
    run_source_and_wasm(
        &f,
        "g1-forms.wasm",
        b"Result: u32(367)\n",
        b"Result: i32(367)\n",
    );
}

#[test]
fn struct_literal_tail_expressions_work() {
    let f = Fixture::new();
    project(&f, "g1-tail", TAIL);
    run_source_and_wasm(
        &f,
        "g1-tail.wasm",
        b"Result: u32(29)\n",
        b"Result: i32(29)\n",
    );
}

#[test]
fn nested_lists_work_in_source_and_wasm() {
    let f = Fixture::new();
    project(&f, "g1-nested", NESTED);
    run_source_and_wasm(
        &f,
        "g1-nested.wasm",
        b"Result: u32(265)\n",
        b"Result: i32(265)\n",
    );
}

#[test]
fn if_and_match_owner_values_release_exactly_under_capped_memory() {
    let f = Fixture::new();
    let text = "x".repeat(TEXT_BYTES);
    project(
        &f,
        "g1-branches-stress",
        &r#"type Label { text: string, n: u32 }
type Tok [ Word(string), Num(u32) ]
fn take(s: string) -> u32 { s.len() }
fn s_if(flag: bool, c: bool) -> u32 {
    let a := "TEXT".concat("");
    let b := "TEXT".concat("");
    let o := if c { if flag { return 9; } a } else { b };
    o.len()
}
fn s_match(t: Tok) -> u32 {
    let z := "TEXT".concat("");
    let o := match t { Word(w) => w, Num(n) => z };
    o.len()
}
fn s_tail(c: bool) -> string {
    let a := "TEXT".concat("");
    let b := "TEXT".concat("");
    if c { a } else { b }
}
fn s_arg(c: bool) -> u32 {
    let a := "TEXT".concat("");
    let b := "TEXT".concat("");
    take(if c { a } else { b })
}
fn s_label(c: bool) -> u32 {
    let t1 := "TEXT".concat("");
    let t2 := "TEXT".concat("");
    let u := Label { text: t1, n: 1 };
    let v := Label { text: t2, n: 2 };
    let l := if c { u } else { v };
    l.n + l.text.len()
}
fn s_assign(c: bool) -> u32 {
    var s := "TEXT".concat("");
    let a := "TEXT".concat("");
    let b := "TEXT".concat("");
    s = if c { a } else { b };
    s.len()
}
fn s_early_arm(t: Tok) -> u32 {
    let z := "TEXT".concat("");
    let o := match t { Word(w) => { if w.len() > 5 { return 7; } w }, Num(n) => z };
    o.len()
}
fn mk(s: string) -> Label { Label { text: s, n: 3 } }
fn mk_early(s: string, c: bool) -> Label {
    if c { return Label { text: s, n: 1 }; }
    Label { text: s, n: 2 }
}
fn s_mk() -> u32 {
    let a := "TEXT".concat("");
    let l := mk(a);
    l.n + l.text.len()
}
fn s_mk_early(c: bool) -> u32 {
    let a := "TEXT".concat("");
    let l := mk_early(a, c);
    l.n + l.text.len()
}
fn s_inline(c: bool) -> u32 {
    let l := if c { Label { text: "TEXT".concat(""), n: 1 } } else { Label { text: "TEXT".concat(""), n: 2 } };
    l.n + l.text.len()
}
fn main() -> u32 {
    var iteration: u32 = 0;
    var total: u32 = 0;
    loop {
        if iteration == ITERATIONS { break; }
        total += s_inline(true) + s_inline(false);
        total += s_if(false, true) + s_if(false, false) + s_if(true, true) + s_if(true, false);
        let w1 := "TEXT".concat("");
        total += s_match(Word(w1)) + s_match(Num(1));
        total += take(s_tail(true)) + take(s_tail(false));
        total += s_arg(true) + s_arg(false);
        total += s_label(true) + s_label(false);
        total += s_assign(true) + s_assign(false);
        let w2 := "TEXT".concat("");
        total += s_early_arm(Word(w2)) + s_early_arm(Num(1));
        total += s_mk() + s_mk_early(true) + s_mk_early(false);
        iteration += 1;
    }
    total
}
"#
        .replace("TEXT", &text)
        .replace("ITERATIONS", &ITERATIONS.to_string()),
    );
    let t = TEXT_BYTES as u64;
    // s_if 3t+9; s_match 2t; s_tail 2t; s_arg 2t; s_label 3+2t; s_assign 2t;
    // s_early_arm 7+t; s_mk 3+t; s_mk_early 3+2t; s_inline 3+2t.
    let per_iteration = 19 * t + 28;
    assert_source_wasm_and_capped(
        &f,
        "g1-branches-stress.wasm",
        per_iteration * u64::from(ITERATIONS),
    );
}

#[test]
fn nested_lists_release_exactly_under_capped_memory() {
    let f = Fixture::new();
    let text = "x".repeat(TEXT_BYTES);
    project(
        &f,
        "g1-nested-stress",
        &r#"use alloc::List;
fn build(n: u32, flag: bool) -> u32 {
    var outer: List<List<u32>> = [];
    var i: u32 = 0;
    loop {
        if i == n { break; }
        var inner: List<u32> = [];
        var j: u32 = 0;
        loop {
            if j == 64 { break; }
            inner.push(j);
            j += 1;
        }
        outer.push(inner);
        i += 1;
    }
    outer[1].push(1000);
    if flag { return outer.len(); }
    var total: u32 = 0;
    match outer.pop() {
        Some(last) => { total += last.len(); }
        None => {}
    }
    outer[0] = [1, 2];
    let old := replace(outer[2], [5]);
    total += old.len();
    outer[3].clear();
    total + outer.len() + outer[1].len() + outer[0].len() + outer[2].len()
        + outer[3].len() + outer[1][64]
}
fn words(flag: bool) -> u32 {
    var w: List<List<string>> = [];
    var k: u32 = 0;
    loop {
        if k == 3 { break; }
        var row: List<string> = [];
        let a := "TEXT".concat("");
        row.push(a);
        w.push(row);
        w[k].push("lit");
        k += 1;
    }
    let extra := "TEXT".concat("");
    w[0].push(extra);
    if flag { return w.len(); }
    var total: u32 = 0;
    match w.pop() {
        Some(last) => { total += last.len(); }
        None => {}
    }
    total + w[1][0].len() + w[0].len() + w.len()
}
fn main() -> u32 {
    var iteration: u32 = 0;
    var total: u32 = 0;
    loop {
        if iteration == ITERATIONS { break; }
        total += build(6, true) + build(6, false) + words(true) + words(false);
        iteration += 1;
    }
    total
}
"#
        .replace("TEXT", &text)
        .replace("ITERATIONS", &ITERATIONS.to_string()),
    );
    let t = TEXT_BYTES as u64;
    // build(true) 6; build(false) 64 + 64 + 5 + 65 + 2 + 1 + 0 + 1000 = 1201;
    // words(true) 3; words(false) popped row 2 + t + 3 + 2 = t + 7.
    let per_iteration = 6 + 1201 + 3 + t + 7;
    assert_source_wasm_and_capped(
        &f,
        "g1-nested-stress.wasm",
        per_iteration * u64::from(ITERATIONS),
    );
}

#[test]
fn nested_list_misuse_is_rejected() {
    let f = Fixture::new();
    project(&f, "g1-nested-negatives", "fn main() -> u32 { 0 }");
    let wrap = |body: &str| format!("use alloc::List;\nfn main() -> u32 {{ {body} }}\n");
    rejects(
        &f,
        &wrap("let outer: List<List<u32>> = [[1]]; outer[0].push(2); 0"),
        "TE017",
        "push() requires a mutable List local",
    );
    rejects(
        &f,
        &wrap("var outer: List<List<u32>> = [[1]]; let r := outer[0]; 0"),
        "TE022",
        "cannot be moved out by indexing",
    );
    rejects(
        &f,
        &wrap("var outer: List<List<u32>> = [[1]]; outer.push(outer[0]); 0"),
        "TE022",
        "cannot be moved out by indexing",
    );
    rejects(
        &f,
        &wrap("var outer: List<List<u32>> = [[1]]; loop row in outer { outer[0].push(2); } 0"),
        "BE005",
        "cannot share this value while it is borrowed",
    );
    rejects(
        &f,
        &wrap("var outer: List<List<u32>> = [[1]]; var k: List<u32> = []; outer.push(k); k.push(1); 0"),
        "BE001",
        "unavailable after a move",
    );
    rejects(
        &f,
        "use alloc::List;\nfn add(outer: borrow List<List<u32>>) { outer[0].push(1); }\nfn main() -> u32 { 0 }\n",
        "TE017",
        "push() requires a mutable List local",
    );
    // Arrays of Lists and `Some(list)` are accepted since F2 (see f2_payloads).
}
