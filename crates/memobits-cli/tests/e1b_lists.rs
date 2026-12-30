//! E1b: general `List<T>`. Primitives of every width, `string`, owner structs,
//! enums, tuples and arrays as elements; non-empty list literals; `items[i]`
//! element places; `pop`/`clear`/growth cleanup; `loop` lending; capped-memory
//! stress and the rejected neighbours.

mod common;

use common::Fixture;
use std::{fs, path::PathBuf};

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
    let build = f.run(&["build", "--core", "--output", name]);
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
        format!("[package]\nname='{name}'\n[host.cli]\nentry='main::main'\nstack_size=4096\n"),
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

#[test]
fn primitive_lists_of_every_width_work_in_source_and_wasm() {
    let f = Fixture::new("memobits-e1b-lists");
    project(
        &f,
        "e1b-primitives",
        include_str!("fixtures/e1b_lists/primitives.mb"),
    );
    // r1 = 10 + 4 + (10 + 21 + 30 + 10) = 85, r2 = 100, r3 = 1000, r4 = 4,
    // got = 2, last + 9 = 0, gone = 0, found = 10000, at = 3.
    run_source_and_wasm(
        &f,
        "e1b-primitives.wasm",
        b"Result: u32(11194)\n",
        b"Result: i32(11194)\n",
    );
}

#[test]
fn owner_element_lists_work_in_source_and_wasm() {
    let f = Fixture::new("memobits-e1b-lists");
    project(
        &f,
        "e1b-owners",
        include_str!("fixtures/e1b_lists/owners.mb"),
    );
    // words = [ppq, z, wxyz]: total_len = 8 + 3 + 3, plus size_of(words[2]) = 4
    // gives r1 = 18; r2 = 3 + 1 = 4; r3 = 1 + 1 = 2; r4 = 4 + 5 = 9; r5 = 5 + 3 = 8;
    // total = 3 + 7 = 10; r6 = 7; r7 = 1; r8 = 1000; r9 = 5.
    run_source_and_wasm(
        &f,
        "e1b-owners.wasm",
        b"Result: u32(1064)\n",
        b"Result: i32(1064)\n",
    );
}

#[test]
fn string_lists_release_on_normal_and_early_returns_under_a_memory_cap() {
    const ITERATIONS: u32 = 8_192;
    const TEXT_BYTES: usize = 512;
    let text = "x".repeat(TEXT_BYTES);
    let f = Fixture::new("memobits-e1b-lists");
    project(
        &f,
        "e1b-lists-stress",
        &format!(
            r#"use alloc::List;
type Label {{ text: string, n: u32 }}
type Tok [ Word(string), Num(u32) ]
fn consume(words: List<string>, flag: bool) -> u32 {{
    let extra := "{text}".concat("");
    if flag {{ return 1; }}
    words[0].len() + words.len() + extra.len() - extra.len()
}}
fn caller(flag: bool) -> u32 {{
    let a := "{text}".concat("");
    let b := "{text}".concat("");
    let words: List<string> = [a, b];
    if flag {{ return 7; }}
    consume(words, false)
}}
fn grow(flag: bool) -> u32 {{
    var items: List<string> = [];
    var i: u32 = 0;
    loop {{
        if i == 8 {{ break; }}
        let s := "{text}".concat("");
        items.push(s);
        if flag && i == 4 {{ return 2; }}
        i += 1;
    }}
    items.len() + items[7].len()
}}
fn popped(flag: bool) -> u32 {{
    var items: List<string> = [];
    let a := "{text}".concat("");
    let b := "{text}".concat("");
    items.push(a);
    items.push(b);
    let last := items.pop();
    if flag {{ return 3; }}
    let n: u32 = match last {{ Some(s) => s.len(), None => 0 }};
    items.clear();
    n + items.len()
}}
fn discarded() -> u32 {{
    var items: List<string> = [];
    let a := "{text}".concat("");
    items.push(a);
    let dropped := items.pop();
    5
}}
fn reassign(flag: bool) -> u32 {{
    let a := "{text}".concat("");
    var items: List<string> = [a];
    let b := "{text}".concat("");
    let c := "{text}".concat("");
    items = [b, c];
    if flag {{ return 4; }}
    items.len()
}}
fn make() -> List<string> {{
    let a := "{text}".concat("");
    let items: List<string> = [a, "lit"];
    items
}}
fn returned(flag: bool) -> u32 {{
    let made := make();
    if flag {{ return 6; }}
    made.len()
}}
fn labels(flag: bool) -> u32 {{
    var items: List<Label> = [];
    var i: u32 = 0;
    loop {{
        if i == 6 {{ break; }}
        let t := "{text}".concat("");
        items.push(Label {{ text: t, n: i }});
        i += 1;
    }}
    if flag {{ return 8; }}
    var total: u32 = 0;
    loop l in items {{
        if l.n == 3 {{ break; }}
        total += l.n;
    }}
    total + items[5].text.len()
}}
fn toks(flag: bool) -> u32 {{
    let w := "{text}".concat("");
    let toks: List<Tok> = [Tok::Word(w), Tok::Num(5)];
    if flag {{ return 9; }}
    match toks[0] {{ Tok::Word(s) => s.len(), Tok::Num(n) => n }}
}}
fn lent(flag: bool) -> u32 {{
    let a := "{text}".concat("");
    let b := "{text}".concat("");
    let words: List<string> = [a, b];
    var total: u32 = 0;
    loop w in words {{
        if flag {{ return 10; }}
        total += w.len();
    }}
    total
}}
fn main() -> u32 {{
    var iteration: u32 = 0;
    var total: u32 = 0;
    loop {{
        if iteration == 8192 {{ break; }}
        total += caller(true);
        total += caller(false);
        total += grow(true);
        total += grow(false);
        total += popped(true);
        total += popped(false);
        total += discarded();
        total += reassign(true);
        total += reassign(false);
        total += returned(true);
        total += returned(false);
        total += labels(true);
        total += labels(false);
        total += toks(true);
        total += toks(false);
        total += lent(true);
        total += lent(false);
        iteration += 1;
    }}
    total
}}"#
        ),
    );
    // Per iteration: constants 71 plus seven text lengths (see the helpers).
    let t = TEXT_BYTES as u32;
    let expected = (71 + 7 * t) * ITERATIONS;
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "source failed: {}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert_eq!(
        source.stdout,
        format!("Result: u32({expected})\n").as_bytes()
    );
    build_wasm(&f, "e1b-lists-stress.wasm");
    let wasm_path = f.0.join("e1b-lists-stress.wasm");
    let (capped, initial, maximum) = cap_memory(&fs::read(&wasm_path).unwrap());
    common::write_rewritten_wasm(&wasm_path, capped);
    let wasm = f.run(&["run", "e1b-lists-stress.wasm"]);
    assert!(
        wasm.status.success(),
        "capped Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, format!("Result: i32({expected})\n").as_bytes());
    assert_capped_memory(&wasm_path, initial, maximum);
}

#[test]
fn element_places_and_lists_reject_unsafe_forms() {
    let f = Fixture::new("memobits-e1b-lists");
    project(&f, "e1b-negatives", "fn main() -> u32 { 0 }");
    let items = "use alloc::List;\n";
    // Moving an element out of a live list is a partial move.
    for statement in ["let s := items[0];", "let n := eat(items[0]);"] {
        rejects(
            &f,
            &format!(
                "{items}fn eat(s: string) -> u32 {{ s.len() }}\nfn main() -> u32 {{\n    var items: List<string> = [\"ab\"];\n    {statement}\n    1\n}}"
            ),
            "TE022",
            "`replace`, `swap` or `pop`",
        );
    }
    // Overwriting an owning element is an RHS-first replacement since R1 (see r1_replace_swap.rs).
    // A live element loan blocks push, pop, clear, move and reassignment.
    for (call, what) in [
        (
            "items.push(\"q\");",
            "cannot push to `items` while it is borrowed",
        ),
        (
            "let p := items.pop();",
            "cannot pop from `items` while it is borrowed",
        ),
        (
            "items.clear();",
            "cannot clear `items` while it is borrowed",
        ),
        (
            "items = [\"z\"];",
            "cannot assign to `items` while it is borrowed",
        ),
        (
            "let moved := items;",
            "cannot move `items` while it is borrowed",
        ),
    ] {
        rejects(
            &f,
            &format!(
                "{items}fn main() -> u32 {{\n    var items: List<string> = [\"ab\"];\n    let r := items[0].borrow();\n    {call}\n    r.len()\n}}"
            ),
            "BE005",
            what,
        );
    }
    // Mutating the list inside `loop x in items` is a loan conflict.
    rejects(
        &f,
        &format!("{items}fn main() -> u32 {{\n    var items: List<string> = [\"ab\"];\n    loop w in items {{ items.push(\"q\"); }}\n    0\n}}"),
        "BE005",
        "cannot push to `items` while it is borrowed",
    );
    // `get` copies, so it needs a copyable element.
    rejects(
        &f,
        &format!("{items}fn main() -> u32 {{\n    var items: List<string> = [\"ab\"];\n    match items.get(0) {{ Some(w) => 1, None => 0 }}\n}}"),
        "TE022",
        "get() copies its element",
    );
    // Search methods stay primitive-only.
    rejects(
        &f,
        &format!("{items}fn main() -> bool {{\n    var items: List<string> = [\"ab\"];\n    items.contains(\"ab\")\n}}"),
        "TE017",
        "needs primitive elements",
    );
    // Reference elements are gated with a diagnostic (nested lists work: G1).
    rejects(
        &f,
        &format!("{items}fn main() -> u32 {{\n    var items: List<borrow string> = [];\n    0\n}}"),
        "TE017",
        "reference type arguments",
    );
    // A literal element of the wrong type.
    rejects(
        &f,
        &format!(
            "{items}fn main() -> u32 {{\n    let items: List<string> = [\"a\", 1];\n    0\n}}"
        ),
        "TE002",
        "",
    );
}

#[test]
fn list_index_out_of_bounds_traps_in_source_and_wasm() {
    let f = Fixture::new("memobits-e1b-lists");
    project(
        &f,
        "e1b-trap",
        include_str!("fixtures/e1b_lists/bounds_trap.mb"),
    );
    let source = f.run(&["run"]);
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
    build_wasm(&f, "e1b-trap.wasm");
    let wasm = f.run(&["run", "e1b-trap.wasm"]);
    assert!(String::from_utf8_lossy(&wasm.stderr).contains("array index out of bounds"));
    // An empty list traps on any index, including after pop.
    f.write(
        "src/main.mb",
        include_str!("fixtures/e1b_lists/pop_empty_trap.mb"),
    );
    let source = f.run(&["run"]);
    assert!(String::from_utf8_lossy(&source.stderr).contains("RE007"));
}

#[test]
fn lists_of_static_strings_work_in_fixed_memory() {
    let f = Fixture::new("memobits-e1b-lists");
    f.write(
        "project.toml",
        "[package]\nname='e1b-no-alloc'\n[host.cli]\nentry='main::main'\nallocator='fixed'\n",
    );
    f.write(
        "src/main.mb",
        include_str!("fixtures/e1b_lists/allocation_disabled.mb"),
    );
    let run = f.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: u32(1)\n");
}

#[test]
fn list_insert_and_remove_ignored_owners_do_not_leak_under_a_memory_cap() {
    let f = Fixture::new("memobits-e1b-lists");
    project(
        &f,
        "e1b-insert-remove-cap",
        r#"use alloc::List;

fn main() -> i32 {
    var items: List<string> = [];
    var i: u32 = 0;
    loop {
        if i == 4096 { break; }
        let chunk := "0123456789abcdef0123456789abcdef".concat("0123456789abcdef");
        items.insert(0, chunk);
        let second := "fedcba9876543210fedcba9876543210".concat("fedcba9876543210");
        items.insert(1, second);
        // Ignore one removed heap string and bind+drop the other.
        items.remove(0);
        let taken := items.remove(0);
        assert(taken.len() == 48);
        i += 1;
    }
    items.len() as i32
}
"#,
    );
    let wasm_path = build_wasm(&f, "insert-remove-cap.wasm");
    let (capped, initial, maximum) = cap_memory(&fs::read(&wasm_path).unwrap());
    common::write_rewritten_wasm(&wasm_path, capped);
    assert_capped_memory(&wasm_path, initial, maximum);

    let run = f.run(&["run", "insert-remove-cap.wasm"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: i32(0)\n");
}

#[test]
fn moved_tail_survives_growth_and_all_insertion_positions() {
    let f = Fixture::new("list-shift");
    project(
        &f,
        "list-shift",
        r#"fn main() -> i32 {
    var items: List<u32> = [];
    loop i in 0..64u32 { items.insert(0, i); }
    loop i in 0..65u32 {
        items.insert(i, 999);
        assert(items.remove(i) == 999);
        assert(items.len() == 64);
        loop j in 0..64u32 { assert(items[j] == 63u32 - j); }
    }
    42
}"#,
    );
    run_source_and_wasm(
        &f,
        "list-shift.wasm",
        b"Result: i32(42)\n",
        b"Result: i32(42)\n",
    );
}
