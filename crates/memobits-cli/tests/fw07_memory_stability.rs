//! FW-07 ownership fixes under a Wasm memory cap: each program repeats the
//! fixed shape with 4 KiB heap strings thousands of times while the memory
//! maximum is the initial size plus one page, so any per-iteration leak traps.
//! Covered: an owned `string` parameter moved into a struct field, a derived
//! `Error` with a heap `string` field returned and propagated by value,
//! `head = f(head)` on a `Box<T>?` chain, a forwarded `share List<T>` parameter
//! that relabels and clears heap elements, and destructuring heap-owning
//! structs from `try ... else`. A control program that keeps every string
//! proves the cap traps real growth.

mod common;

use common::Fixture;
use std::fs;

const ITERATIONS: u32 = 2_048;
const TEXT_BYTES: usize = 4_096;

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

/// Run `source` from source and as a memory-capped Wasm artifact; both must
/// print `expected` (`u32` on source, `i32` through the Wasm runner).
fn assert_bounded(name: &str, source: &str, expected: u32) {
    check_capped(name, source, expected, false);
}

fn check_capped(name: &str, source: &str, expected: u32, expect_exhaustion: bool) {
    let f = Fixture::new("memobits-fw07-memory");
    f.write(
        "project.toml",
        format!("[package]\nname='{name}'\n[host.cli]\nentry='main::main'\nstack_size=4096\n"),
    );
    f.write("src/main.mb", source);
    let run = f.run(&["run"]);
    assert!(
        run.status.success(),
        "{name} source failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout),
        format!("Result: u32({expected})\n"),
        "{name} source"
    );
    let build = f.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(
        build.status.success(),
        "{name} build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );
    let path = f.0.join("app.wasm");
    let (capped, _, _) = cap_memory(&fs::read(&path).unwrap());
    common::write_rewritten_wasm(&path, capped);
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let wasm = f.run(&["run", "--engine", engine, "app.wasm"]);
        if expect_exhaustion {
            let error = String::from_utf8_lossy(&wasm.stderr);
            assert!(!wasm.status.success(), "{engine} failed to enforce cap");
            assert!(
                error.contains("error[RE007]: guest heap allocation failed"),
                "{engine}: {error}"
            );
            continue;
        }
        assert!(
            wasm.status.success(),
            "{name} capped {engine} run failed: {}",
            String::from_utf8_lossy(&wasm.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&wasm.stdout),
            format!("Result: i32({expected})\n"),
            "{name} {engine}"
        );
    }
}

fn text() -> String {
    "x".repeat(TEXT_BYTES)
}

#[test]
fn owned_string_parameters_moved_into_fields_stay_bounded() {
    let text = text();
    let source = format!(
        r#"type Label {{ text: string, size: u32 }}
fn make(text: string) -> Label {{ Label {{ text: text, size: 1 }} }}
fn width(label: borrow Label) -> u32 {{ label.text.len() + label.size }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let heap := "{text}".concat("");
        let a := make(heap);
        let b := make("lit");
        total += width(a.borrow()) - {TEXT_BYTES} + width(b.borrow());
        i += 1;
    }}
    total
}}"#
    );
    // Per iteration: 1 + (3 + 1).
    assert_bounded("owned-param-field", &source, 5 * ITERATIONS);
}

#[test]
fn derived_errors_with_heap_messages_stay_bounded() {
    let text = text();
    let source = format!(
        r#"type Failure: Error {{ message: string }}
fn failure() -> Failure {{
    let message := "{text}".concat("");
    Failure {{ code: 7, message: message }}
}}
fn attempt(fail: bool) -> u32 ! Failure {{
    if fail {{
        let error := failure();
        return Err(error);
    }}
    Ok(1)
}}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let value := try attempt(true) else {{ 2 }};
        let result := attempt(true);
        let code := match result {{ Ok(v) => v, Err(error) => error.code }};
        let kept := failure();
        total += value + code + kept.code + try attempt(false) else {{ 0 }};
        i += 1;
    }}
    total
}}"#
    );
    // Per iteration: 2 + 7 + 7 + 1.
    assert_bounded("derived-error-message", &source, 17 * ITERATIONS);
}

#[test]
fn optional_box_chains_reassigned_from_calls_stay_bounded() {
    let text = text();
    let source = format!(
        r#"use alloc::Box;
type Node {{ label: string, value: u32, prev: Box<Node>? }}
fn push(prev: Box<Node>?, value: u32) -> Box<Node>? {{
    let label := "{text}".concat("");
    Some(Box(Node {{ label: label, value: value, prev: prev }}))
}}
fn total(node: borrow Box<Node>?) -> u32 {{
    match node {{
        Some(n) => n.value + total(n.prev.borrow()),
        None => 0,
    }}
}}
fn main() -> u32 {{
    var sum: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        var head: Box<Node>? = None;
        head = push(head, 1);
        head = push(head, 2);
        head = push(head, 3);
        sum += total(head.borrow());
        i += 1;
    }}
    sum
}}"#
    );
    assert_bounded("box-chain-reassign", &source, 6 * ITERATIONS);
}

#[test]
fn forwarded_share_lists_relabelled_and_cleared_stay_bounded() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
type Label {{ text: string, size: u32 }}
fn width(label: borrow Label) -> u32 {{ label.text.len() + label.size }}
fn relabel(label: share Label) {{ label.text = "li".concat("t"); }}
fn forward_relabel(label: share Label) {{ relabel(label.share()); }}
fn forward(label: borrow Label) -> u32 {{ width(label) }}
fn drain(items: share List<Label>) -> u32 {{
    forward_relabel(items[0].share());
    let n := width(items[0].borrow()) + forward(items[1].borrow()) - {TEXT_BYTES};
    items.clear();
    n
}}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let first := "{text}".concat("");
        let second := "{text}".concat("");
        var items: List<Label> = [Label {{ text: first, size: 1 }}, Label {{ text: second, size: 2 }}];
        total += drain(items.share()) + items.len();
        i += 1;
    }}
    total
}}"#
    );
    // Per iteration: (3 + 1) + 2, then an empty list.
    assert_bounded("forwarded-share-clear", &source, 6 * ITERATIONS);
}

#[test]
fn destructured_heap_owning_structs_stay_bounded() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
type Inner {{ name: string, k: u32 }}
type Frame {{ tag: u32, rows: List<u32>, label: string, inner: Inner }}
fn frame(ok: bool) -> Frame ! Error {{
    if !ok {{ return Err(Error {{ code: 1 }}); }}
    let label := "{text}".concat("");
    let name := "{text}".concat("");
    var rows: List<u32> = [1, 2];
    rows.push(3);
    Ok(Frame {{ tag: 4, rows: rows, label: label, inner: Inner {{ name: name, k: 5 }} }})
}}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let Frame {{ tag, rows, label, inner }} := try frame(true) else {{ return 0; }};
        let Inner {{ name, k }} := inner;
        total += tag + rows.len() + k + label.len() + name.len() - 2 * {TEXT_BYTES};
        i += 1;
    }}
    total
}}"#
    );
    // Per iteration: 4 + 3 + 5.
    assert_bounded("destructure-try", &source, 12 * ITERATIONS);
}

#[test]
fn the_cap_catches_memory_that_grows_per_iteration() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
fn main() -> u32 {{
    var kept: List<string> = [];
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let heap := "{text}".concat("");
        kept.push(heap);
        i += 1;
    }}
    kept.len()
}}"#
    );
    check_capped("retained-control", &source, ITERATIONS, true);
}

#[test]
fn temporary_struct_scalar_field_reads_release_heap_owner() {
    let text = text();
    let source = format!(
        r#"type Item {{ text: string, count: u32 }}
fn make(counter: share u32) -> Item {{
    counter = counter + 1;
    let text := "{text}".concat("");
    Item {{ text: text, count: 42 }}
}}
fn main() -> u32 {{
    var i: u32 = 0;
    var calls: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += make(calls.share()).count;
        i += 1;
    }}
    total + calls
}}"#
    );
    assert_bounded("temporary-field-owner", &source, 43 * ITERATIONS);
}

#[test]
fn temporary_heap_method_receivers_release_on_calls_and_early_argument_exit() {
    let text = text();
    let source = format!(
        r#"type Item {{ text: string, n: u32 }} extend {{
    fn read(borrow self, extra: u32) -> u32 {{ self.text.len() + self.n + extra }}
    fn take(self) -> u32 {{ self.text.len() + self.n }}
}}
fn make() -> Item {{
    let text := "{text}".concat("");
    Item {{ text: text, n: 1 }}
}}
fn early() -> u32 {{ make().read({{ return 9; 0 }}) }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += make().read(0) - {TEXT_BYTES};
        total += make().take() - {TEXT_BYTES};
        total += early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-method-owner", &source, 11 * ITERATIONS);
}

#[test]
fn temporary_box_method_receivers_release_on_call_and_early_argument_exit() {
    let text = text();
    let source = format!(
        r#"use alloc::Box;
type Item {{ text: string, n: u32 }} extend {{
    fn read(borrow self, extra: u32) -> u32 {{ self.text.len() + self.n + extra }}
    fn take(self) -> u32 {{ self.text.len() + self.n }}
}}
fn make() -> Box<Item> {{
    let text := "{text}".concat("");
    Box(Item {{ text: text, n: 1 }})
}}
fn early() -> u32 {{ make().read({{ return 9; 0 }}) }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += make().read(0) - {TEXT_BYTES};
        total += make().take() - {TEXT_BYTES};
        total += early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-box-method", &source, 11 * ITERATIONS);
}

#[test]
fn temporary_boxed_builtin_reads_release_on_normal_and_early_exit() {
    let text = text();
    let source = format!(
        r#"use alloc::Box;
use alloc::List;
fn make_text() -> Box<string> {{ let text := "{text}".concat(""); Box(text) }}
fn make_list() -> Box<List<u32>> {{ let list: List<u32> = [10, 20]; Box(list) }}
fn early() -> u32 {{ let value := make_list().get({{ return 9; 0 }}); 0 }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += make_text().len() - {TEXT_BYTES};
        total += make_list().len();
        if make_list().capacity() < 2 {{ return 0; }}
        total += match make_list().get(1) {{ Some(v) => v, None => 0 }};
        total += early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-box-builtins", &source, 31 * ITERATIONS);
}

#[test]
fn temporary_aggregate_borrow_arguments_release_on_normal_and_early_exit() {
    let text = text();
    let source = format!(
        r#"type Item {{ text: string, n: u32 }}
fn make() -> Item {{ let text := "{text}".concat(""); Item {{ text: text, n: 1 }} }}
fn inspect(item: borrow Item, extra: u32) -> u32 {{ item.text.len() + item.n + extra }}
fn early() -> u32 {{ inspect(make().borrow(), {{ return 9; 0 }}) }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += inspect(make().borrow(), 0) - {TEXT_BYTES};
        total += early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-aggregate-borrow", &source, 10 * ITERATIONS);
}

#[test]
fn temporary_owner_projections_release_on_normal_and_early_exit() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
type State [Empty, Full(string)]
type Item {{ text: string, values: List<u32>, state: State }}
fn make() -> Item {{
    let text := "{text}".concat("");
    let state_text := "{text}".concat("");
    let values: List<u32> = [10, 20];
    Item {{ text: text, values: values, state: State::Full(state_text) }}
}}
fn early() -> u32 {{ let value := make().values.get({{ return 9; 0 }}); 0 }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += make().text.len() - {TEXT_BYTES};
        let joined := make().text.concat("");
        total += joined.len() - {TEXT_BYTES};
        total += make().values.len();
        total += match make().values.get(1) {{ Some(v) => v, None => 0 }};
        total += early();
        total += match make().state {{ State::Empty => 0u32, State::Full(text) => text.len() - {TEXT_BYTES} }};
        loop value in make().values {{ total += value; }}
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-owner-projections", &source, 61 * ITERATIONS);
}

#[test]
fn indexed_temporary_collections_release_on_normal_and_early_exit() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
fn make() -> List<string> {{
    let text := "{text}".concat("");
    [text]
}}
fn early() -> u32 {{ make()[{{ return 9; 0 }}].len() }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += make()[0].len() - {TEXT_BYTES};
        total += early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-index-owners", &source, 9 * ITERATIONS);
}

#[test]
fn temporary_list_mutations_release_owners_and_preserve_removed_values() {
    let text = text();
    let source = format!(
        r#"use alloc::Box;
use alloc::List;
fn words() -> Box<List<string>> {{
    let word := "{text}".concat("");
    let values: List<string> = [word];
    Box(values)
}}
fn early() -> u32 {{ words().insert(0, {{ return 9; "unused" }}); 0 }}
type Holder {{ values: List<string> }}
fn holder() -> Holder {{
    let word := "{text}".concat("");
    Holder {{ values: [word] }}
}}
fn pop_word() -> string? {{ words().pop() }}
fn remove_word() -> string {{ words().remove(0) }}
fn try_word() -> string {{ let word := try words().pop() else {{ return ""; }}; word }}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        let popped := match words().pop() {{ Some(word) => word, None => "" }};
        let removed := remove_word();
        let returned := match pop_word() {{ Some(word) => word, None => "" }};
        let tried := try_word();
        total += tried.len() - {TEXT_BYTES};
        total += returned.len() - {TEXT_BYTES};
        total += popped.len() - {TEXT_BYTES};
        total += removed.len() - {TEXT_BYTES};
        words().clear();
        words().reserve(5);
        words().shrink();
        words().push("more");
        let field := holder().values.remove(0);
        total += field.len() - {TEXT_BYTES};
        holder().values.push("more");
        total += early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-list-mutations", &source, 9 * ITERATIONS);
}

#[test]
fn forwarded_share_heap_replacement_marks_caller_owner() {
    let source = format!(
        r#"type Label {{ text: string }}
fn set(label: share Label) {{ label.text = "heap".concat(" text"); }}
fn forward(label: share Label) {{ set(label.share()); }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        var label := Label {{ text: "static" }};
        forward(label.share());
        total += label.text.len();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("forwarded-share-heap-owner", &source, 9 * ITERATIONS);
}

#[test]
fn forwarded_string_share_replacement_keeps_memory_bounded() {
    let text = text();
    let source = format!(
        r#"fn replace(text: share string) {{ text = text.concat("!"); }}
fn forward(text: share string) {{ replace(text.share()); }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        var text := "{text}";
        forward(text.share());
        total += text.len();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "forwarded-string-share",
        &source,
        (TEXT_BYTES as u32 + 1) * ITERATIONS,
    );
}

#[test]
fn forwarded_string_share_call_result_keeps_memory_bounded() {
    let text = text();
    let source = format!(
        r#"fn make() -> string {{ let result := "{text}".concat("!"); result }}
fn replace(text: share string) {{ text = make(); }}
fn forward(text: share string) {{ replace(text.share()); }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        var text := "{text}".concat("");
        forward(text.share());
        total += text.len();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "forwarded-string-share-call",
        &source,
        (TEXT_BYTES as u32 + 1) * ITERATIONS,
    );
}

#[test]
fn default_heap_result_releases_locals_and_results_on_each_exit() {
    let text = text();
    let source = format!(
        r#"fn make() -> string {{ let text := "{text}".concat(""); text }}
fn choose(early: bool) -> string defaults make() {{
    let scratch := "{text}".concat("");
    if early {{ return; }}
    scratch.len();
}}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let result := choose(i % 2 == 0);
        total += result.len();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "default-heap-result",
        &source,
        TEXT_BYTES as u32 * ITERATIONS,
    );
}

#[test]
fn temporary_struct_literal_fields_release_owned_values() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
type Item {{ text: string, n: u32, values: List<u32> }}
fn make() -> string {{ let s := "{text}".concat(""); s }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += (Item {{ text: make(), n: 3, values: [1, 2] }}).n;
        total += (Item {{ text: make(), n: 0, values: [1, 2] }}).text.len();
        (Item {{ text: make(), n: 0, values: [1, 2] }}).values.push(3);
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "temporary-literal-fields",
        &source,
        (TEXT_BYTES as u32 + 3) * ITERATIONS,
    );
}

#[test]
fn temporary_array_literals_release_each_owned_element() {
    let text = text();
    let source = format!(
        r#"fn make() -> string {{ let s := "{text}".concat(""); s }}
fn early() -> u32 {{ [make(), make()][{{ return 7; 0 }}].len() }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += [make(), make()][i % 2].len() + early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "temporary-array-literals",
        &source,
        (TEXT_BYTES as u32 + 7) * ITERATIONS,
    );
}

#[test]
fn conditional_temporary_projections_release_on_all_paths() {
    let text = text();
    let source = format!(
        r#"type Item {{ text: string, value: u32 }}
fn make(n: u32) -> Item {{ let text := "{text}".concat(""); Item {{ text: text, value: n }} }}
fn early() -> u32 {{ (if true {{ make({{ return 7; 0 }}) }} else {{ make(0) }}).value }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += (if i % 2 == 0 {{ make(2) }} else {{ make(3) }}).value;
        total += (match i % 2 {{ 0 => make(1), _ => make(2) }}).text.len();
        total += ({{ make(1) }}).value + early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "conditional-temporary-projections",
        &source,
        (TEXT_BYTES as u32 + 10) * ITERATIONS + ITERATIONS / 2,
    );
}

#[test]
fn temporary_field_moves_release_siblings_and_selected_owner() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
type Item {{ a: string, values: List<string>, b: string }}
fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn make() -> Item {{ let list: List<string> = [heap()]; Item {{ a: heap(), values: list, b: heap() }} }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let value := make().b;
        total += value.len();
        let list := (if i % 2 == 0 {{ make() }} else {{ make() }}).values;
        total += list.len();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "temporary-field-moves",
        &source,
        (TEXT_BYTES as u32 + 1) * ITERATIONS,
    );
}

#[test]
fn nested_temporary_field_moves_release_every_sibling() {
    let text = text();
    let source = format!(
        r#"type Inner {{ first: string, second: string }}
type Outer {{ label: string, inner: Inner, other: string }}
fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn make() -> Outer {{ Outer {{ label: heap(), inner: Inner {{ first: heap(), second: heap() }}, other: heap() }} }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let value := make().inner.second;
        total += value.len();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "nested-temporary-field-moves",
        &source,
        TEXT_BYTES as u32 * ITERATIONS,
    );
}

#[test]
fn field_moves_out_of_temporary_boxes_release_all_storage() {
    let text = text();
    let source = format!(
        r#"use alloc::Box;
type Item {{ first: string, second: string }}
fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn make() -> Box<Item> {{ Box(Item {{ first: heap(), second: heap() }}) }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let value := (if i % 2 == 0 {{ make() }} else {{ make() }}).second;
        total += value.len();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "temporary-box-field-move",
        &source,
        TEXT_BYTES as u32 * ITERATIONS,
    );
}

#[test]
fn temporary_list_index_moves_release_other_elements_and_early_exit() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn values() -> List<string> {{ [heap(), heap(), heap()] }}
fn early() -> u32 {{ values()[{{ return 7; 0 }}].len() }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let value := values()[i % 3];
        total += value.len() + early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "temporary-list-index-move",
        &source,
        (TEXT_BYTES as u32 + 7) * ITERATIONS,
    );
}

#[test]
fn borrowed_temporary_projection_survives_call_and_cleans_on_early_exit() {
    let text = text();
    let source = format!(
        r#"type Item {{ first: string, second: string }}
fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn make() -> Item {{ Item {{ first: heap(), second: heap() }} }}
fn inspect(text: borrow string, extra: u32) -> u32 {{ text.len() + extra }}
fn early() -> u32 {{ inspect(make().first.borrow(), {{ return 7; 0 }}) }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += inspect(make().second.borrow(), 1) + early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "temporary-projection-borrow",
        &source,
        (TEXT_BYTES as u32 + 8) * ITERATIONS,
    );
}

#[test]
fn shared_temporary_owners_cleanup_after_mutation_and_early_exit() {
    let text = text();
    let source = format!(
        r#"use alloc::List;
type Item {{ text: string, values: List<u32> }}
fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn make() -> Item {{ Item {{ text: heap(), values: [1, 2] }} }}
fn edit(item: share Item, extra: u32) -> u32 {{ item.text = heap(); {TEXT_BYTES} + extra }}
fn push(values: share List<u32>) -> u32 {{ values.push(3); values.len() }}
fn early() -> u32 {{ edit(make().share(), {{ return 7; 0 }}) }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += edit(make().share(), 1) + push(make().values.share()) + early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "shared-temporary-owners",
        &source,
        (TEXT_BYTES as u32 + 11) * ITERATIONS,
    );
}

#[test]
fn shared_string_fields_release_heap_through_temporary_and_forwarded_owners() {
    let text = text();
    let source = format!(
        r#"type Inner {{ text: string }}
type Item {{ inner: Inner, other: string }}
fn edit(text: share string) {{ text = "{text}".concat(""); }}
fn forward(item: share Item) {{ edit(item.inner.text.share()); }}
fn make() -> Item {{ Item {{ inner: Inner {{ text: "old" }}, other: "static" }} }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        var item := make();
        forward(item.share());
        total += item.inner.text.len();
        edit(make().inner.text.share());
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded(
        "shared-string-field-owners",
        &source,
        TEXT_BYTES as u32 * ITERATIONS,
    );
}

#[test]
fn temporary_tuple_destructuring_releases_on_normal_and_early_exit() {
    let text = text();
    let source = format!(
        r#"fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn pair(n: u32) -> (u32, string) {{ (n, heap()) }}
fn pick(i: u32) -> u32 {{
    let (a, b) := if i % 3 == 0 {{ pair(1) }} else {{ pair(2) }};
    let (c, _) := match i % 2 {{ 0 => pair(3), _ => pair(4) }};
    let ((d, e), f) := {{ (pair(5), heap()) }};
    let (g, h) := if i % 4 == 0 {{ (6u32, heap()) }} else {{
        return a + c + d + b.len() + e.len() + f.len() - 3 * {TEXT_BYTES};
    }};
    a + c + d + g + b.len() + e.len() + f.len() + h.len() - 4 * {TEXT_BYTES}
}}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += pick(i);
        i += 1;
    }}
    total
}}"#
    );
    let expected = (0..ITERATIONS)
        .map(|i| {
            let a = if i % 3 == 0 { 1 } else { 2 };
            let c = if i % 2 == 0 { 3 } else { 4 };
            a + c + 5 + if i % 4 == 0 { 6 } else { 0 }
        })
        .sum();
    assert_bounded("temporary-tuple-destructure", &source, expected);
}

#[test]
fn field_moves_through_temporary_list_indices_and_box_chains_stay_bounded() {
    let text = text();
    let source = format!(
        r#"type Item {{ name: string, n: u32 }}
type Bag {{ items: List<Item>, label: string }}
type Mid {{ item: Item, extra: string }}
type Deep {{ mid: Box<Mid>, other: string }}
fn heap() -> string {{ let s := "{text}".concat(""); s }}
fn items() -> List<Item> {{ [Item {{ name: heap(), n: 1 }}, Item {{ name: heap(), n: 2 }}] }}
fn bag() -> Bag {{ Bag {{ items: items(), label: heap() }} }}
fn deep() -> Box<Deep> {{ Box(Deep {{ mid: Box(Mid {{ item: Item {{ name: heap(), n: 5 }}, extra: heap() }}), other: heap() }}) }}
fn early() -> u32 {{ let s := bag().items[{{ return 7; 0 }}].name; s.len() }}
fn main() -> u32 {{
    var total: u32 = 0;
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        let a := items()[i % 2].name;
        let b := bag().items[1].name;
        let c := deep().mid.item.name;
        total += a.len() + b.len() + c.len() - 3 * {TEXT_BYTES} + early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("temporary-chain-field-moves", &source, 7 * ITERATIONS);
}

#[test]
fn block_tail_moves_local_tuple_before_cleanup() {
    let source = format!(
        r#"fn pair() -> (u32, string) {{
    let text := "a".concat("b");
    (40, text)
}}
fn main() -> u32 {{
    var total: u32 = 0;
    loop i in 0u32..{ITERATIONS}u32 {{
        let (n, text) := {{
            let x := pair();
            let other := "c".concat("d");
            x
        }};
        total += n + text.len();
    }}
    total
}}"#
    );
    assert_bounded("block-tail", &source, 42 * ITERATIONS);
}

#[test]
fn struct_owns_fixed_array_of_lists() {
    let source = format!(
        r#"type Grid {{ rows: array<List<u32>, 2> }}
fn main() -> u32 {{
    var total: u32 = 0;
    loop i in 0u32..{ITERATIONS}u32 {{
        let first: List<u32> = [40];
        let second: List<u32> = [2];
        let grid := Grid {{ rows: [first, second] }};
        total += grid.rows[0][0] + grid.rows[1][0];
    }}
    total
}}"#
    );
    assert_bounded("list-array-field", &source, 42 * ITERATIONS);
}

#[test]
fn empty_list_tail_returns_a_mutable_owner_to_the_caller() {
    let source = format!(
        r#"fn empty() -> List<u32> {{ [] }}
fn main() -> u32 {{
    var total: u32 = 0;
    loop i in 0u32..{ITERATIONS}u32 {{
        var items := empty();
        items.push(42);
        total += items[0];
    }}
    total
}}"#
    );
    assert_bounded("empty-list-tail", &source, 42 * ITERATIONS);
}

#[test]
fn temporary_list_block_discard_releases_owner() {
    let source = format!(
        r#"use alloc::List;
fn make() -> List<u32> {{ [1, 2, 3, 4, 5, 6, 7, 8] }}
fn main() -> u32 {{
    var i: u32 = 0;
    loop if i < {ITERATIONS} {{
        {{ make() }};
        i += 1;
    }}
    i
}}"#
    );
    assert_bounded("list-block-discard", &source, ITERATIONS);
}

#[test]
fn temporary_list_reads_release_on_early_index_exit() {
    let source = format!(
        r#"use alloc::List;
fn make() -> List<u32> {{ [1, 2, 3, 4, 5, 6, 7, 8] }}
fn early() -> u32 {{
    let indirect := make;
    indirect().get({{ return 7; 0 }});
    0
}}
fn main() -> u32 {{
    var i: u32 = 0;
    var total: u32 = 0;
    loop if i < {ITERATIONS} {{
        total += ({{ make() }}).len() + early();
        i += 1;
    }}
    total
}}"#
    );
    assert_bounded("list-read-early", &source, 15 * ITERATIONS);
}
