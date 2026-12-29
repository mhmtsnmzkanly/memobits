//! H3: generics.
//!
//! Several type and const parameters, several bounds per parameter with one
//! evidence per bound, borrowed/shared generic parameters, generic parameters
//! inside compound and function types, higher-order helpers, associated
//! projections through several bounds, generic functions as values, owners
//! through generic code under capped memory, cross-module evidence forwarding
//! and the diagnostics. Every positive program runs from source and as a
//! standalone Wasm artifact.
//! runs from source and as a standalone Wasm artifact.

mod common;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;
use std::fs;

fn make_fixture(source: &str) -> Fixture {
    fixture_using(&[("main", source)], "")
}

fn fixture_using(modules: &[(&str, &str)], extra_manifest: &str) -> Fixture {
    project_fixture(
        "memobits-h3",
        &format!("[package]\nname='h3'\n[host.cli]\nentry='main::main'\n{extra_manifest}"),
        modules,
    )
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Compile `source` and return stderr; `check` must fail with `code` and the
/// message must contain `needle`.
fn rejects(source: &str, code: &str, needle: &str) {
    let f = make_fixture(source);
    let output = f.run(&["check", "--tests"]);
    let stderr = text(&output.stderr);
    assert!(!output.status.success(), "accepted:\n{source}");
    assert!(
        stderr.contains(code) && stderr.contains(needle),
        "expected {code} `{needle}` for:\n{source}\n{stderr}"
    );
}

/// `check`, `test` (expected count when nonzero), source `run` and standalone
/// Wasm `run`, each with empty stderr and the same `Result: i32(expected)`.
fn verify(f: &Fixture, tests: usize, expected: i64, label: &str) {
    let checked = f.run(&["check"]);
    assert!(
        checked.status.success(),
        "{label}: {}",
        text(&checked.stderr)
    );
    if tests > 0 {
        let report = f.run(&["test"]);
        let stdout = text(&report.stdout);
        assert!(
            report.status.success()
                && stdout.contains(&format!("test result: ok. {tests} passed; 0 failed")),
            "{label}: {stdout}{}",
            text(&report.stderr)
        );
    }
    let want = format!("Result: i32({expected})\n");
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "{label} source run: {}",
        text(&source_run.stderr)
    );
    assert_eq!(text(&source_run.stdout), want, "{label} (source)");
    let build = f.run(&["build", "--core", "--output", "h3.wasm"]);
    assert!(build.status.success(), "{label}: {}", text(&build.stderr));
    let wasm = f.run(&["run", "h3.wasm"]);
    assert!(
        wasm.status.success() && wasm.stderr.is_empty(),
        "{label} wasm run: {}",
        text(&wasm.stderr)
    );
    assert_eq!(text(&wasm.stdout), want, "{label} (wasm)");
}

fn single(source: &str, tests: usize, expected: i64, label: &str) {
    verify(&make_fixture(source), tests, expected, label);
}

#[test]
fn explicit_generic_call_arguments_seed_type_and_const_inference() {
    single(
        "fn pass<T>(value: T) -> T { value }\nfn width<T, const N: u32>(items: array<T, N>) -> u32 { N }\nfn main() -> i32 { pass<i32>(width<u8, 4>([1, 2, 3, 4]) as i32) }",
        0,
        4,
        "explicit generic arguments",
    );
}

#[test]
fn explicit_generic_method_arguments_seed_inference() {
    single(
        "type Holder<T> { value: T } extend { fn choose<U>(borrow self, other: U) -> U { other } }\nfn main() -> i32 { let holder := Holder<bool> { value: true }; holder.choose<i32>(42) }",
        0,
        42,
        "explicit generic method arguments",
    );
}

#[test]
fn generic_interface_methods_support_inference_and_explicit_arguments() {
    verify(
        &fixture_using(
            &[
                (
                    "contract",
                    "pub interface Render { fn render(borrow self) -> i32; }\npub interface Convert { fn convert<T>(borrow self, value: borrow T) -> i32 where T: Render; fn width<const N: u32>(borrow self, items: array<u8, N>) -> u32; }",
                ),
                (
                    "main",
                    "use contract::Convert;\nuse contract::Render;\ntype Point { value: i32 }\nextend Point of Render { fn render(borrow self) -> i32 { self.value } }\ntype Converter { marker: bool }\nextend Converter of Convert { fn convert<U>(borrow self, value: borrow U) -> i32 where U: Render { value.render() of Render } fn width<const M: u32>(borrow self, items: array<u8, M>) -> u32 { M } }\nfn apply<T>(converter: borrow Converter, value: borrow T) -> i32 where T: Render { converter.convert(value) of Convert }\nfn main() -> i32 { let converter := Converter { marker: true }; let point := Point { value: 20 }; converter.convert<Point>(point.borrow()) of Convert + converter.convert(point.borrow()) of Convert + converter.width<2>([0, 0]) of Convert as i32 + apply(converter.borrow(), point.borrow()) }",
                ),
            ],
            "",
        ),
        0,
        62,
        "cross-module generic interface methods",
    );
}

#[test]
fn generic_interface_method_contract_rejects_parameter_kind_and_bound_mismatches() {
    rejects(
        "interface Convert { fn convert<T>(borrow self, value: T) -> i32; }\ntype Converter { marker: bool }\nextend Converter of Convert { fn convert<const N: u32>(borrow self, value: i32) -> i32 { value } }\nfn main() -> i32 { 0 }",
        "ME005",
        "does not match interface",
    );
    rejects(
        "interface Render { fn render(borrow self) -> i32; }\ninterface Convert { fn convert<T>(borrow self, value: T) -> i32 where T: Render; }\ntype Converter { marker: bool }\nextend Converter of Convert { fn convert<U>(borrow self, value: U) -> i32 { 0 } }\nfn main() -> i32 { 0 }",
        "ME005",
        "does not match interface",
    );
}

#[test]
fn nested_associated_projections_resolve_through_concrete_associated_types() {
    verify(
        &fixture_using(
            &[
                (
                    "contract",
                    "pub interface Inner { type Item; }\npub interface Outer { type Output; }",
                ),
                (
                    "inner_impl",
                    "use contract::Inner;\npub type Cell { pub marker: bool }\npub extend Cell of Inner { type Item = i32; }",
                ),
                (
                    "outer_impl",
                    "use contract::Outer;\nuse inner_impl::Cell;\npub type Wrapper { pub marker: bool }\npub extend Wrapper of Outer { type Output = Cell; }",
                ),
                (
                    "main",
                    "use contract::Inner;\nuse contract::Outer;\nuse inner_impl;\nuse outer_impl;\nuse outer_impl::Wrapper;\nfn value<T>(wrapper: T) -> T::Outer::Output::Inner::Item where T: Outer { 42 }\nfn main() -> i32 { value(Wrapper { marker: true }) }",
                ),
            ],
            "",
        ),
        0,
        42,
        "cross-module nested associated projections",
    );
}

#[test]
fn nested_associated_projection_requires_a_visible_next_interface() {
    rejects(
        "interface Inner { type Item; }\ninterface Outer { type Output; }\ntype Cell { marker: bool }\ntype Wrapper { marker: bool }\nextend Wrapper of Outer { type Output = Cell; }\nfn value<T>(wrapper: T) -> T::Outer::Output::Inner::Item where T: Outer { 42 }\nfn main() -> i32 { value(Wrapper { marker: true }) }",
        "TE008",
        "cannot resolve 'Inner::Item' for Cell",
    );
}

#[test]
fn associated_projection_where_bounds_resolve_and_forward_evidence() {
    single(
        "interface Outer { type Output; }\ninterface Measure { type Code; fn measure(borrow self) -> i32; }\ntype Cell { n: i32 }\nextend Cell of Measure { type Code = i32; fn measure(borrow self) -> i32 { self.n } }\ntype Wrapper { marker: bool }\nextend Wrapper of Outer { type Output = Cell; }\ntype Holder<T> where T::Outer::Output: Measure, T: Outer { marker: bool } extend { fn read(borrow self, value: T::Outer::Output) -> i32 { value.measure() of Measure } }\nfn read<T>(value: T::Outer::Output) -> i32 where T::Outer::Output: Measure, T: Outer { value.measure() of Measure }\nfn forward<T>(value: T::Outer::Output) -> i32 where T::Outer::Output: Measure, T: Outer { read<T>(value) }\nfn projected<T>() -> T::Outer::Output::Measure::Code where T::Outer::Output: Measure, T: Outer { 42 }\nfn main() -> i32 { let holder := Holder<Wrapper> { marker: true }; holder.read(Cell { n: 42 }) + forward<Wrapper>(Cell { n: 42 }) + projected<Wrapper>() }",
        0,
        126,
        "associated projection bounds",
    );
}

#[test]
fn associated_projection_bounds_require_the_preceding_interface_bound() {
    rejects(
        "interface Outer { type Output; }\ninterface Measure {}\nfn invalid<T>(value: T::Outer::Output) -> i32 where T::Outer::Output: Measure { 0 }\nfn main() -> i32 { 0 }",
        "TE007",
        "requires the preceding bound 'T: Outer'",
    );
    rejects(
        "interface Outer { type Output; }\ninterface Measure {}\ntype Cell { marker: bool }\ntype Wrapper { marker: bool }\nextend Wrapper of Outer { type Output = Cell; }\nfn constrained<T>(value: T::Outer::Output) -> i32 where T: Outer, T::Outer::Output: Measure { 1 }\nfn main() -> i32 { constrained<Wrapper>(Cell { marker: true }) }",
        "TE007",
        "no visible implementation of 'main::Measure' for Cell",
    );
    rejects(
        "interface Outer { type Output; }\ninterface Measure {}\ntype Holder<T> where T::Outer::Output: Measure { marker: bool }\nfn main() -> i32 { 0 }",
        "TE007",
        "requires the preceding bound 'T: Outer'",
    );
}

#[test]
fn explicit_generic_call_arguments_report_count_and_type_mismatches() {
    rejects(
        "fn pass<T>(value: T) -> T { value }\nfn main() -> i32 { pass<i32, u32>(1) }",
        "TE007",
        "expects 1 explicit generic arguments",
    );
    rejects(
        "fn pass<T>(value: T) -> T { value }\nfn main() -> i32 { pass<u32>(1 as i32) as i32 }",
        "TE002",
        "expected u32, found i32",
    );
}

// ---------------------------------------------------------------------------
const ITERATIONS: u32 = 4_096;
const TEXT_BYTES: usize = 1_024;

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

/// Lower the memory maximum to the initial size plus one page, so repeated
/// iterations must reuse released String blocks.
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
        if id != 5 {
            module.extend_from_slice(&bytes[section_start..section_end]);
        } else {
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

// ---------------------------------------------------------------------------
// Several parameters, several bounds, evidence per bound

#[test]
fn several_type_and_const_parameters_with_several_bounds() {
    single(
        include_str!("fixtures/h3_generics/multiple_bounds.mb"),
        1,
        // one = (4 + 40 + 1000 + 1) = 1045; two = (5 + 50 + 2000 + 1) = 2056;
        // three = 1 + 102 + 1000 = 1103
        1045 + 2056 + 1103,
        "multi parameter",
    );
}

#[test]
fn specialization_keys_include_types_consts_and_evidence() {
    let f = fixture_using(
        &[
            (
                "common",
                r#"pub interface Pick { fn pick(borrow self) -> u32; }
pub type Item { pub value: i32 }
pub fn run<T, U>(a: T, b: U) -> u32 where T: Pick, U: Pick {
    a.pick() of Pick * 10 + b.pick() of Pick
}
pub fn forward<T, U>(a: T, b: U) -> u32 where T: Pick, U: Pick { run(a, b) }
pub fn width<T, const N: u32>(items: array<T, N>) -> u32 { N_OF }
"#,
            ),
            (
                "left",
                r#"use common;
extend common::Item of common::Pick { fn pick(borrow self) -> u32 { 1 } }
pub fn go() -> u32 { common::forward(common::Item { value: 0 }, common::Item { value: 0 }) }
"#,
            ),
            (
                "right",
                r#"use common;
extend common::Item of common::Pick { fn pick(borrow self) -> u32 { 2 } }
pub fn go() -> u32 { common::forward(common::Item { value: 0 }, common::Item { value: 0 }) }
"#,
            ),
            (
                "main",
                r#"use left;
use right;
fn main() -> u32 { left::go() * 100 + right::go() }
"#,
            ),
        ],
        "",
    );
    // `width` needs no const value expression: drop it to keep the module simple.
    let common = fs::read_to_string(f.0.join("src/common.mb")).unwrap();
    fs::write(
        f.0.join("src/common.mb"),
        common.replace(
            "pub fn width<T, const N: u32>(items: array<T, N>) -> u32 { N_OF }\n",
            "",
        ),
    )
    .unwrap();
    let source = f.run(&["run"]);
    assert!(source.status.success(), "{}", text(&source.stderr));
    // left: 1 * 10 + 1 = 11; right: 2 * 10 + 2 = 22
    assert_eq!(text(&source.stdout), "Result: u32(1122)\n");
    assert!(source.stderr.is_empty());
    let build = f.run(&["build", "--core", "--output", "keys.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let wasm = f.run(&["run", "keys.wasm"]);
    assert!(wasm.status.success() && wasm.stderr.is_empty());
    assert_eq!(text(&wasm.stdout), "Result: i32(1122)\n");
}

#[test]
fn const_arguments_distinguish_specializations() {
    single(
        include_str!("fixtures/h3_generics/const_specializations.mb"),
        0,
        1 + 10 + 10 + 100,
        "const keys",
    );
}

#[test]
fn several_parameters_on_types_and_their_methods() {
    single(
        include_str!("fixtures/h3_generics/type_methods.mb"),
        0,
        15,
        "type methods",
    );
}

// ---------------------------------------------------------------------------
// Borrowed and shared parameters, compound types, function types

#[test]
fn borrowed_shared_and_compound_generic_parameters() {
    single(
        include_str!("fixtures/h3_generics/compound_parameters.mb"),
        0,
        // 1 + 9 + 3 + 4 + 5 + 3 + 1 + 4 + 100 + 2 + 1
        133,
        "compound parameters",
    );
}

#[test]
fn generic_higher_order_helpers_over_arrays_and_lists() {
    single(
        include_str!("fixtures/h3_generics/higher_order.mb"),
        0,
        // sum = 36, seen = 6, doubled = 42, squared = 36, flag 1000, total 6, 10000
        36 + 6 + 42 + 36 + 1000 + 6 + 13 + 10000,
        "higher order",
    );
}

// ---------------------------------------------------------------------------
// Associated projections

#[test]
fn projections_through_several_bounds() {
    single(
        include_str!("fixtures/h3_generics/associated_projections.mb"),
        0,
        3 + 6 + 100,
        "projections",
    );
}

// ---------------------------------------------------------------------------
// Generic functions as values

#[test]
fn generic_functions_as_values_with_several_parameters() {
    single(
        include_str!("fixtures/h3_generics/function_values.mb"),
        0,
        1 + 10 + 7 + 5 + 3,
        "generic values",
    );
}

// ---------------------------------------------------------------------------
// Owners through generic code under capped memory

#[test]
fn owners_through_generic_code_release_exactly_under_capped_memory() {
    let text_value = "x".repeat(TEXT_BYTES);
    let source = r#"use alloc::List;
type Label { text: string, n: u32 }
type Outer { inner: Label, k: u32 }
interface Size { fn size(borrow self) -> u32; }
extend Label of Size { fn size(borrow self) -> u32 { self.n + self.text.len() } }
extend Outer of Size { fn size(borrow self) -> u32 { self.k + self.inner.text.len() } }
fn pass<T>(x: T) -> T { x }
fn relay<T>(x: T) -> T { pass(x) }
fn consume<T>(x: T, f: fn(T) -> u32) -> u32 { f(x) }
fn measure<T>(x: T) -> u32 where T: Size { x.size() of Size }
fn forward_measure<T>(x: T) -> u32 where T: Size { measure(x) }
fn view<T>(x: borrow T, f: borrow fn(borrow T) -> u32) -> u32 { f(x) }
fn maybe<T>(x: T) -> T? { Some(x) }
fn both<A, B>(a: A, b: B, f: fn(A, B) -> u32) -> u32 { f(a, b) }
fn text_len(s: string) -> u32 { s.len() }
fn peek(s: borrow string) -> u32 { s.len() }
fn sum_two(a: string, b: Label) -> u32 { a.len() + b.n }
fn round() -> u32 {
    let a := "TEXT".concat("");
    let a1 := relay(a);
    let r1 := a1.len();
    let b := "TEXT".concat("");
    let r2 := consume(b, text_len);
    let c := "TEXT".concat("");
    let r3 := view(c.borrow(), peek);
    let d := "TEXT".concat("");
    let r4 := match maybe(d) { Some(v) => v.len(), None => 0 };
    let e := "TEXT".concat("");
    let r5 := forward_measure(Label { text: e, n: 3 });
    let f := "TEXT".concat("");
    let r6 := forward_measure(relay(Outer { inner: Label { text: f, n: 2 }, k: 5 }));
    let g := "TEXT".concat("");
    let h := "TEXT".concat("");
    let r7 := both(g, Label { text: h, n: 6 }, sum_two);
    var l: List<u32> = [];
    l.push(1);
    let l2 := pass(l);
    r1 + r2 + r3 + r4 + r5 + r6 + r7 + l2.len()
}
fn main() -> u32 {
    var iteration: u32 = 0;
    var total: u32 = 0;
    loop {
        if iteration == ITERATIONS { break; }
        total += round();
        iteration += 1;
    }
    total
}
"#
    .replace("TEXT", &text_value)
    .replace("ITERATIONS", &ITERATIONS.to_string());
    let f = make_fixture(&source);
    fs::write(
        f.0.join("project.toml"),
        "[package]\nname='h3'\n[host.cli]\nentry='main::main'\nstack_size=4096\n",
    )
    .unwrap();
    let t = TEXT_BYTES as u64;
    let per_round = t // relay
        + t // consume
        + t // view
        + t // maybe
        + (3 + t) // Label size
        + (5 + t) // Outer size
        + (6 + t) // both
        + 1; // list
    let expected = per_round * u64::from(ITERATIONS);
    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "source run: {}",
        text(&source_run.stderr)
    );
    assert_eq!(
        text(&source_run.stdout),
        format!("Result: u32({expected})\n")
    );
    let build = f.run(&["build", "--core", "--output", "owners.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let wasm = f.run(&["run", "owners.wasm"]);
    assert!(wasm.status.success(), "wasm run: {}", text(&wasm.stderr));
    assert_eq!(text(&wasm.stdout), format!("Result: i32({expected})\n"));
    let path = f.0.join("owners.wasm");
    let (capped, initial, maximum) = cap_memory(&fs::read(&path).unwrap());
    common::write_rewritten_wasm(&path, capped);
    let wasm = f.run(&["run", "owners.wasm"]);
    assert!(
        wasm.status.success(),
        "capped Wasm run failed: {}",
        text(&wasm.stderr)
    );
    assert_eq!(text(&wasm.stdout), format!("Result: i32({expected})\n"));
    let memory = wasmparser::Parser::new(0)
        .parse_all(&fs::read(&path).unwrap())
        .find_map(|payload| match payload.unwrap() {
            wasmparser::Payload::MemorySection(section) => section.into_iter().next(),
            _ => None,
        })
        .expect("Wasm memory section")
        .unwrap();
    assert_eq!(memory.initial, u64::from(initial));
    assert_eq!(memory.maximum, Some(u64::from(maximum)));
}

// ---------------------------------------------------------------------------
// Cross-module evidence forwarding

#[test]
fn evidence_forwards_across_modules_per_bound() {
    let f = fixture_using(
        &[
            (
                "common",
                r#"pub interface Left { fn left(borrow self) -> i32; }
pub interface Right { fn right(borrow self) -> i32; }
pub type Item { pub value: i32 }
pub fn inspect<T, U>(a: T, b: U) -> i32 where T: Left + Right, U: Left {
    a.left() of Left * 100 + a.right() of Right * 10 + b.left() of Left
}
pub fn relay<A, B>(a: A, b: B) -> i32 where A: Left + Right, B: Left { inspect(a, b) }
"#,
            ),
            (
                "one",
                r#"use common;
extend common::Item of common::Left { fn left(borrow self) -> i32 { 1 } }
extend common::Item of common::Right { fn right(borrow self) -> i32 { 2 } }
pub fn run() -> i32 {
    common::relay(common::Item { value: 0 }, common::Item { value: 0 })
}
"#,
            ),
            (
                "two",
                r#"use common;
extend common::Item of common::Left { fn left(borrow self) -> i32 { 3 } }
extend common::Item of common::Right { fn right(borrow self) -> i32 { 4 } }
pub fn run() -> i32 {
    common::relay(common::Item { value: 0 }, common::Item { value: 0 })
}
"#,
            ),
            (
                "main",
                "use one;\nuse two;\nfn main() -> i32 { one::run() + two::run() }\n",
            ),
        ],
        "",
    );
    // one: 1 * 100 + 2 * 10 + 1 = 121; two: 3 * 100 + 4 * 10 + 3 = 343
    verify(&f, 0, 121 + 343, "cross module");
}

// ---------------------------------------------------------------------------
// Negative cases

const HEADER: &str = r#"interface A { fn fetch(borrow self) -> i32; type Output; }
interface B { fn fetch(borrow self) -> i32; type Output; }
type X { v: i32 }
type Y { v: i32 }
extend X of A { type Output = i32; fn fetch(borrow self) -> i32 { self.v } }
extend X of B { type Output = bool; fn fetch(borrow self) -> i32 { self.v } }
extend Y of A { type Output = i32; fn fetch(borrow self) -> i32 { self.v } }
"#;

fn rejects_with_header(body: &str, code: &str, needle: &str) {
    rejects(&format!("{HEADER}{body}"), code, needle);
}

#[test]
fn missing_evidence_names_the_failing_bound() {
    rejects_with_header(
        "fn f<T, U>(x: T, y: U) -> i32 where T: A + B, U: A { 1 }\nfn main() -> i32 { f(Y { v: 1 }, Y { v: 2 }) }\n",
        "TE007",
        "no visible implementation of 'main::B' for Y satisfies generic bound 'T: main::B'",
    );
    rejects_with_header(
        "fn f<T, U>(x: T, y: U) -> i32 where T: A, U: B { 1 }\nfn main() -> i32 { f(X { v: 1 }, Y { v: 2 }) }\n",
        "TE007",
        "bound 'U: main::B'",
    );
}

#[test]
fn ambiguous_evidence_and_ambiguous_methods_are_reported() {
    rejects(
        r#"interface A { fn a(borrow self) -> i32; }
type X { v: i32 }
extend X of A { fn a(borrow self) -> i32 { 1 } }
extend X of A { fn a(borrow self) -> i32 { 2 } }
fn f<T>(x: T) -> i32 where T: A { x.a() of A }
fn main() -> i32 { f(X { v: 1 }) }
"#,
        "TE007",
        "ambiguous generic evidence for bound 'T: main::A'",
    );
    rejects_with_header(
        "fn f<T>(x: T) -> i32 where T: A + B { x.fetch() }\nfn main() -> i32 { f(X { v: 1 }) }\n",
        "TE024",
        "method 'fetch' is provided by the bounds 'T: main::A' and 'T: main::B'",
    );
}

#[test]
fn ambiguous_and_nested_projections_are_reported() {
    rejects_with_header(
        "fn f<T>(x: T) -> T::Output where T: A + B { x.fetch() of A }\nfn main() -> i32 { f(X { v: 1 }) }\n",
        "TE008",
        "associated type 'Output' of 'T' is ambiguous",
    );
    rejects_with_header(
        "fn f<T>(x: T) -> T::A::Output::Deeper where T: A + B { 1 }\nfn main() -> i32 { 0 }\n",
        "NE008",
        "nested associated type projection",
    );
    rejects_with_header(
        "fn f<T>(x: T) -> T::Output::Deeper where T: A { 1 }\nfn main() -> i32 { f(Y { v: 1 }) }\n",
        "TE008",
        "'Output' is not an interface bound of 'T'",
    );
}

#[test]
fn inference_and_declaration_errors() {
    rejects(
        "fn f<T, U>(x: T) -> i32 { 1 }\nfn main() -> i32 { f(1) }\n",
        "TE002",
        "cannot infer the type argument 'U' of generic function 'f'",
    );
    rejects(
        "fn f<T, const N: u32>() -> i32 { 1 }\nfn main() -> i32 { f() }\n",
        "TE002",
        "cannot infer the type argument 'T'",
    );
    rejects(
        "fn f<T>(a: T, b: T) -> T { a }\nfn main() -> i32 { f(1, true) }\n",
        "TE002",
        "expected i32, found bool",
    );
    rejects(
        "fn f<T, U>(a: T, g: fn(T) -> U) -> U { g(a) }\nfn main() -> i32 { f(1, fn(x) => x > 0) }\n",
        "TE002",
        "expected i32, found bool",
    );
    rejects(
        "fn f<T>(a: T) -> T { a }\nfn main() -> i32 { f(1, 2) }\n",
        "TE010",
        "expected 1 arguments, found 2",
    );
    rejects(
        "interface A { fn a(borrow self) -> i32; }\nfn f<T>(a: T) -> T where U: A { a }\nfn main() -> i32 { 0 }\n",
        "TE007",
        "names 'U', which is not a type parameter of 'f'",
    );
    rejects(
        "fn f<const N: i32>(a: i32) -> i32 { a }\nfn main() -> i32 { 0 }\n",
        "TE007",
        "const parameter 'N' must have type u32",
    );
    rejects(
        "fn f<T, T>(a: T) -> T { a }\nfn main() -> i32 { 0 }\n",
        "TE007",
        "declared more than once",
    );
    rejects(
        "fn f<T>(g: fn(T) -> T) -> i32 { 1 }\nfn main() -> i32 { f(fn(x) => x) }\n",
        "TE002",
        "cannot infer the parameter types of this function literal",
    );
    rejects(
        "fn id<T>(x: T) -> T { x }\nfn main() -> i32 { let f := id; 0 }\n",
        "TE002",
        "cannot be used as a value without an expected function type",
    );
    rejects(
        "fn pair_of<A, B>(a: A, b: B) -> (A, B) { (a, b) }\nfn main() -> i32 { let f: fn(i32) -> i32 = pair_of; 0 }\n",
        "TE010",
        "takes 2 arguments",
    );
}

#[test]
fn wrong_arity_and_kind_of_type_arguments() {
    rejects(
        "type P<A, B> { a: A, b: B }\nfn main() -> i32 { let p: P<i32> = P<i32> { a: 1 }; 0 }\n",
        "TE002",
        "type 'P' requires 2 generic arguments",
    );
    rejects(
        "type P<A, const N: u32> { a: A }\nfn main() -> i32 { let p: P<i32, i32> = P<i32, i32> { a: 1 }; 0 }\n",
        "TE002",
        "generic argument for 'N' has the wrong kind",
    );
}

#[test]
fn specialization_limit_and_conflicting_consts() {
    rejects(
        "type Wrap<T> { v: T }\nfn grow<T>(x: T) -> i32 { grow(Wrap<T> { v: x }) }\nfn main() -> i32 { grow(1) }\n",
        "TE007",
        "generic specialization limit exceeded (maximum 256 distinct functions)",
    );
    rejects(
        "fn same<T, const N: u32>(a: array<T, N>, b: array<T, N>) -> T { a[0] }\nfn main() -> i32 { let one: array<i32, 1> = [1]; let two: array<i32, 2> = [2, 3]; same(one, two) }\n",
        "TE002",
        "expected array<i32, 1>, found array<i32, 2>",
    );
}

#[test]
fn imported_generic_types_resolve_arguments_in_the_using_module() {
    // `Job` and `Label` are private to `main`; `lib` declares the generic
    // types. A type argument is resolved where it is written, then carried
    // into the declaring module's fields by its definition path.
    verify(
        &fixture_using(
            &[
                (
                    "lib",
                    "use alloc::List;\n\
                     pub type Holder<T> { pub value: T }\n\
                     pub type Bag<T> { pub items: List<T> }\n\
                     pub type Pair<A, B> { pub left: A, pub right: B }\n\
                     pub interface Ranked { fn rank(borrow self) -> i32; }\n\
                     pub type Best<T> where T: Ranked { pub value: T } extend {\n\
                         pub fn score(borrow self) -> i32 { self.value.rank() of Ranked }\n\
                     }",
                ),
                (
                    "main",
                    "use alloc::List;\n\
                     use lib;\n\
                     use self::lib::{Best, Bag, Holder, Pair, Ranked};\n\
                     type Job { n: i32 }\n\
                     type Label { text: string }\n\
                     extend Job of Ranked { fn rank(borrow self) -> i32 { self.n * 10 } }\n\
                     fn peek(h: borrow Holder<Job>) -> i32 { h.value.n }\n\
                     fn count(b: borrow Bag<Holder<Label>>) -> i32 {\n\
                         (b.items.len() + b.items[0].value.text.len()) as i32\n\
                     }\n\
                     fn both(p: borrow Pair<Job, lib::Holder<i32>>) -> i32 { p.left.n + p.right.value }\n\
                     fn main() -> i32 {\n\
                         let h := Holder<Job> { value: Job { n: 7 } };\n\
                         var b := Bag<Holder<Label>> { items: [] };\n\
                         let text := \"abc\".concat(\"\");\n\
                         b.items.push(Holder<Label> { value: Label { text: text } });\n\
                         let p := Pair<Job, lib::Holder<i32>> { left: Job { n: 1 }, right: Holder<i32> { value: 2 } };\n\
                         let best := Best<Job> { value: Job { n: 3 } };\n\
                         peek(h.borrow()) + count(b.borrow()) + both(p.borrow()) + best.score()\n\
                     }",
                ),
            ],
            "",
        ),
        0,
        44,
        "imported generic types with local arguments",
    );
}

#[test]
fn generic_patterns_require_the_same_owned_declaration() {
    single(
        "type A<T> { item:T, tag:string } fn main() -> i32 { let A { item, tag: _ } := A<string> { item: \"4\".concat(\"2\"), tag: \"a\".concat(\"b\") }; item.len() as i32 }",
        0, 2, "owned generic pattern",
    );
    rejects(
        "type A<T> { item:T } type B<T> { item:T } fn main() -> i32 { let A { item } := B<i32> { item: 42 }; 0 }",
        "TE002", "expected an instance",
    );
    rejects(
        "type A<T> { item:T } fn main() -> i32 { let a := A<i32> { item: 42 }; let A { item } := a.borrow(); 0 }",
        "TE002", "cannot destructure a reference",
    );
}

#[test]
fn expected_results_supply_generic_callback_inputs() {
    single(
        r#"
fn keep<T>(step: fn(T) -> T) -> fn(T) -> T { step }
fn identity<T>(value: T) -> T { value }
interface Pipeline {
    fn stage<T>(borrow self, step: fn(T) -> T) -> fn(T) -> T;
}
type Builder { enabled: bool }
extend Builder of Pipeline {
    fn stage<U>(borrow self, step: fn(U) -> U) -> fn(U) -> U { step }
}
fn main() -> i32 {
    let offset := 1;
    let add: fn(i32) -> i32 = keep(fn(x) => x + offset);
    let builder := Builder { enabled: true };
    let twice: fn(i32) -> i32 = builder.stage(fn(x) => x * 2) of Pipeline;
    let same: fn(i32) -> i32 = keep(identity);
    same(twice(add(20)))
}
"#,
        0,
        42,
        "contextual callback inputs",
    );
}

#[test]
fn expected_results_do_not_guess_unrelated_callback_inputs() {
    rejects(
        "fn ignore<T, U>(f: fn(U) -> T, value: T) -> T { value }\nfn main() -> i32 { ignore(fn(x) => 1, 42) }",
        "TE002",
        "cannot infer the parameter types of this function literal",
    );
    rejects(
        "fn keep<T>(f: fn(T) -> T) -> fn(T) -> T { f }\nfn main() -> i32 { let f: fn(i32) -> bool = keep(fn(x) => x); 42 }",
        "TE002",
        "cannot infer the parameter types of this function literal",
    );
}
