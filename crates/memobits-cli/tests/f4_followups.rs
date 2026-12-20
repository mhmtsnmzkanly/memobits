//! F4: whole-owner local reassignment (`x = value`), const generic parameters
//! as values, method-level type parameters and `where` bounds on type
//! declarations. Every positive program runs from source and as a standalone
//! Wasm artifact.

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

const OWNER_KINDS: &str = include_str!("fixtures/f4_followups/owner_kinds.mb");

const LOOPS: &str = include_str!("fixtures/f4_followups/loops.mb");

const EDGES: &str = include_str!("fixtures/f4_followups/edges.mb");

const CONST_VALUES: &str = include_str!("fixtures/f4_followups/const_values.mb");

const METHOD_PARAMETERS: &str = include_str!("fixtures/f4_followups/method_parameters.mb");

const TYPE_BOUNDS: &str = include_str!("fixtures/f4_followups/type_bounds.mb");

const STRESS: &str = r####"use alloc::List;
type Label { text: string, n: u32 }
type Tok [ Word(string), Num(u32) ]
fn big() -> string { let s := "@TEXT@".concat(""); s }
fn combine(acc: Label, x: u32) -> Label {
    let t := acc.text.concat("+");
    Label { text: t, n: acc.n + x }
}
fn fresh(n: u32) -> Label { let t := big(); Label { text: t, n: n } }
fn pair(a: string, n: u32) -> (string, u32) { (a, n) }
fn step(t: (string, u32)) -> (string, u32) {
    let (s, n) := t;
    let s2 := s.concat("*");
    (s2, n + 1)
}
fn push_one(xs: List<string>, s: string) -> List<string> {
    var out := xs;
    out.push(s);
    out
}
fn holder(s: string) -> fn() -> u32 { fn() -> u32 => s.len() }
fn set_label(l: share Label, v: Label) -> u32 { l = v; l.n + l.text.len() }
fn labels(flag: bool) -> u32 {
    var acc := fresh(0);
    loop j in 0..3 { acc = combine(acc, 1); }
    let next := fresh(9);
    acc = { if flag { return 1; } next };
    acc.n + acc.text.len()
}
fn tuples(flag: bool) -> u32 {
    let t0 := big();
    var tp := pair(t0, 0);
    loop j in 0..2 { tp = step(tp); }
    let t1 := big();
    let fresh_pair := pair(t1, 7);
    tp = { if flag { return 2; } fresh_pair };
    tp.1 + tp.0.len()
}
fn tokens(flag: bool) -> u32 {
    let t0 := big();
    var tok := Tok::Word(t0);
    let t1 := big();
    tok = Tok::Word(t1);
    let replacement := Tok::Num(5);
    tok = { if flag { return 3; } replacement };
    match tok { Tok::Word(s) => s.len(), Tok::Num(n) => n }
}
fn lists(flag: bool) -> u32 {
    var ls: List<string> = [];
    loop j in 0..3 {
        let s := big();
        ls = push_one(ls, s);
    }
    let a := big();
    let rebuilt: List<string> = [a];
    ls = { if flag { return 4; } rebuilt };
    ls.len() + ls[0].len()
}
fn arrays(flag: bool) -> u32 {
    let a := big();
    let b := big();
    var words: array<string, 2> = [a, b];
    let c := big();
    let d := big();
    let other: array<string, 2> = [c, d];
    words = { if flag { return 5; } other };
    words[0].len() + words[1].len()
}
fn closures(flag: bool) -> u32 {
    let a := big();
    var f: fn() -> u32 = holder(a);
    loop j in 0..3 {
        let s := big();
        f = holder(s);
    }
    let last := big();
    let g := holder(last);
    f = { if flag { return 6; } g };
    f()
}
fn shared(flag: bool) -> u32 {
    var m := fresh(1);
    let r := set_label(m.share(), fresh(2));
    let more := fresh(3);
    let r2 := set_label(m.share(), more);
    if flag { return 7; }
    r + r2 + m.n
}
fn main() -> u32 {
    var iteration: u32 = 0;
    var total: u32 = 0;
    loop {
        if iteration == 4096 { break; }
        total += labels(true);
        total += labels(false);
        total += tuples(true);
        total += tuples(false);
        total += tokens(true);
        total += tokens(false);
        total += lists(true);
        total += lists(false);
        total += arrays(true);
        total += arrays(false);
        total += closures(true);
        total += closures(false);
        total += shared(true);
        total += shared(false);
        iteration += 1;
    }
    total
}
"####;

fn expect(f: &Fixture, artifact: &str, value: u32) {
    run_source_and_wasm(
        f,
        artifact,
        format!("Result: u32({value})\n").as_bytes(),
        format!("Result: i32({value})\n").as_bytes(),
    );
}

#[test]
fn whole_owner_reassignment_works_for_every_owner_kind() {
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-kinds", OWNER_KINDS);
    // struct 5, record 4, tuple 8, enum 4 + 2, tree 5, array 7, List<string> 4,
    // Box 6, List<u32> 3, plain closure 11, var fn 201, share Label 43, share List 3.
    expect(&f, "f4-kinds.wasm", 306);
}

#[test]
fn reassignment_in_loops_and_early_exits_finishes_the_rhs_first() {
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-loops", LOOPS);
    // acc 17, borrowed-old 8, tuple 10, List 3, composed closures 13,
    // early exit keeps the old value 2, full run 99.
    expect(&f, "f4-loops.wasm", 152);
}

#[test]
fn reassignment_edge_cases_reinitialize_after_moves_and_self_assignment() {
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-edges", EDGES);
    // moved-out then reassigned 1 + 5, `s = s` 7 + 2, literal text struct
    // replaced by a heap one 10 + 4, `xs = xs` 0.
    expect(&f, "f4-edges.wasm", 29);
}

#[test]
fn reassignment_loops_release_every_value_under_capped_memory() {
    const ITERATIONS: u32 = 4_096;
    const TEXT_BYTES: usize = 4_096;
    let text = "x".repeat(TEXT_BYTES);
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-stress", &STRESS.replace("@TEXT@", &text));
    let t = TEXT_BYTES as u32;
    // labels 1 + (9 + T), tuples 2 + (7 + T), tokens 3 + 5, lists 4 + (1 + T),
    // arrays 5 + 2T, closures 6 + T, shared 7 + ((2 + T) + (3 + T) + 3).
    let per_iteration = (1 + 9 + t)
        + (2 + 7 + t)
        + (3 + 5)
        + (4 + 1 + t)
        + (5 + 2 * t)
        + (6 + t)
        + (7 + (2 + t) + (3 + t) + 3);
    let expected = per_iteration * ITERATIONS;
    run_source_and_wasm(
        &f,
        "f4-stress.wasm",
        format!("Result: u32({expected})\n").as_bytes(),
        format!("Result: i32({expected})\n").as_bytes(),
    );
    let wasm_path = f.0.join("f4-stress.wasm");
    let (capped, initial, maximum) = cap_memory(&fs::read(&wasm_path).unwrap());
    common::write_rewritten_wasm(&wasm_path, capped);
    let wasm = f.run(&["run", "f4-stress.wasm"]);
    assert!(
        wasm.status.success(),
        "capped Wasm run failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, format!("Result: i32({expected})\n").as_bytes());
    assert_capped_memory(&wasm_path, initial, maximum);
}

#[test]
fn reassignment_rejects_loans_types_immutable_targets_and_lent_functions() {
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-negatives", "fn main() -> u32 { 0 }");
    let prelude = "use alloc::List;\ntype Label { text: string, n: u32 }\nfn mk(n: u32) -> Label { let t := \"t\".concat(\"!\"); Label { text: t, n: n } }\nfn eat(l: Label) -> u32 { l.n }\n";
    for (body, code, text) in [
        // Live loans on the target block the assignment.
        (
            "fn main() -> u32 { var l := mk(1); let r := l.borrow(); l = mk(2); r.n }",
            "BE005",
            "cannot assign to `l` while it is borrowed",
        ),
        (
            "fn main() -> u32 { var l := mk(1); let r := l.share(); l = mk(2); r.n }",
            "BE005",
            "cannot assign to `l` while it is shared",
        ),
        (
            "fn main() -> u32 { var xs: List<string> = []; let r := xs.borrow(); xs = []; r.len() }",
            "BE005",
            "cannot assign to `xs` while it is borrowed",
        ),
        (
            "fn bad(l: share Label) -> u32 { let r := l.borrow(); l = mk(2); r.n }\nfn main() -> u32 { 0 }",
            "BE005",
            "while it is borrowed",
        ),
        // Types, mutability, moves.
        (
            "fn main() -> u32 { var l := mk(1); l = 5; 0 }",
            "TE002",
            "expected Label",
        ),
        (
            "fn main() -> u32 { let l := mk(1); l = mk(2); l.n }",
            "TE004",
            "cannot assign to immutable binding 'l'",
        ),
        (
            "fn bad(l: Label) -> u32 { l = mk(2); l.n }\nfn main() -> u32 { 0 }",
            "TE004",
            "cannot assign to immutable binding 'l'",
        ),
        (
            "fn main() -> u32 { var l := mk(1); let n := eat(l); l.n + n }",
            "BE001",
            "unavailable after a move",
        ),
    ] {
        rejects(&f, &format!("{prelude}{body}\n"), code, text);
    }
}

#[test]
fn const_generic_parameters_are_u32_values_per_specialization() {
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-const-values", CONST_VALUES);
    // sum<3> 10, sum<5> 11, shape<3> 128, shape<5> 154, Grid<_, 2, 3>: 6 + 102 + 3, fill 9.
    expect(&f, "f4-const-values.wasm", 10_123_074);
    let prelude = "fn f<const N: u32>(a: array<u32, N>) -> u32 {\n";
    let call = "fn main() -> u32 { let a: array<u32, 2> = [1, 2]; f(a) }\n";
    for (body, code, text) in [
        (
            "    let x: i32 = N;\n    0\n}\n",
            "TE002",
            "expected i32, found u32",
        ),
        (
            "    N = 3;\n    0\n}\n",
            "TE004",
            "cannot assign to const generic parameter 'N'",
        ),
        (
            "    let r := N.share();\n    0\n}\n",
            "TE017",
            "requires a named local owner",
        ),
        (
            "    [0; M].len()\n}\n",
            "NE001",
            "unknown constant 'M' in an array repeat count",
        ),
        // A local named like the parameter wins.
        (
            "    let N := 7;\n    N\n}\n",
            "TE002",
            "expected u32, found i32",
        ),
    ] {
        rejects(&f, &format!("{prelude}{body}{call}"), code, text);
    }
    rejects(
        &f,
        "fn f<const N: u32>() -> u32 { N }\nfn main() -> u32 { N }\n",
        "NE001",
        "unknown name 'N'",
    );
    // The parameter shadows a module constant of the same name.
    f.write(
        "src/main.mb",
        "const N: u32 = 9;\nfn f<const N: u32>(a: array<u32, N>) -> u32 { N }\nfn main() -> u32 { let a: array<u32, 2> = [1, 2]; f(a) + N }\n",
    );
    expect(&f, "f4-const-shadow.wasm", 11);
}

#[test]
fn methods_take_their_own_type_and_const_parameters() {
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-methods", METHOD_PARAMETERS);
    expect(&f, "f4-methods.wasm", 216);
    let prelude = "interface Weigh { fn weigh(borrow self) -> u32; }\ntype Crate { n: u32 }\nextend Crate of Weigh { fn weigh(borrow self) -> u32 { self.n } }\ntype Plain { k: u32 }\n";
    for (body, code, text) in [
        (
            "type W<T> { v: T } extend { fn total<U>(borrow self, o: borrow U) -> u32 where U: Weigh { o.weigh() of Weigh } }\nfn main() -> u32 { let w := W<u32> { v: 1 }; let p := Plain { k: 1 }; w.total(p.borrow()) }",
            "TE007",
            "no visible implementation of 'main::Weigh' for Plain satisfies generic bound 'U: main::Weigh' of 'total'",
        ),
        (
            "type W { v: u32 } extend { fn make<U>(borrow self) -> u32 { 1 } }\nfn main() -> u32 { let w := W { v: 1 }; w.make() }",
            "TE002",
            "cannot infer the type argument 'U'",
        ),
        (
            "type W<T> { v: T } extend { fn dup<T>(borrow self, x: T) -> u32 { 1 } }\nfn main() -> u32 { let w := W<u32> { v: 1 }; w.dup(true) }",
            "TE007",
            "generic parameter 'T' of method 'dup' repeats a parameter of its type",
        ),
        (
            "type W { v: u32 } extend { fn bad<U>(borrow self, o: borrow U) -> u32 where V: Weigh { 1 } }\nfn main() -> u32 { let w := W { v: 1 }; let p := Plain { k: 1 }; w.bad(p.borrow()) }",
            "TE007",
            "bound 'V: ...' names 'V', which is not a type parameter of 'bad'",
        ),
        (
            "type W { v: u32 } extend { fn id<T>(self, x: T) -> T { x } }\nfn main() -> u32 { let w := W { v: 1 }; let r: bool = w.id(1); 0 }",
            "TE002",
            "expected bool",
        ),
    ] {
        rejects(&f, &format!("{prelude}{body}\n"), code, text);
    }
}

#[test]
fn type_declarations_check_where_bounds_at_each_instantiation() {
    let f = Fixture::new("memobits-f4");
    project(&f, "f4-bounds", TYPE_BOUNDS);
    // plus 30 + heavy of `build` 300 + heavy 11 + twice 2 + Scale<Gram> 30
    // + Scale<Money> 4 + `with` 31 + Crate<Gram> 20.
    expect(&f, "f4-bounds.wasm", 428);
    let prelude = "interface Weigh { fn weigh(borrow self) -> u32; }\ntype Crate { n: u32 }\nextend Crate of Weigh { fn weigh(borrow self) -> u32 { self.n } }\ntype Plain { k: u32 }\ntype X<T> where T: Weigh { v: T }\n";
    let missing = "no visible implementation of 'main::Weigh' for Plain satisfies bound 'T: main::Weigh' of type 'X'";
    for body in [
        // Annotations, signatures, fields, payloads and nested instances.
        "fn main() -> u32 { let x: X<Plain> = X<Crate> { v: Crate { n: 1 } }; 0 }",
        "fn take(x: X<Plain>) -> u32 { 0 }\nfn main() -> u32 { 0 }",
        "fn give() -> X<Plain> { X<Plain> { v: Plain { k: 1 } } }\nfn main() -> u32 { 0 }",
        "type Holder { x: X<Plain> }\nfn main() -> u32 { 0 }",
        "type Slot [Empty, Full(X<Plain>)]\nfn main() -> u32 { 0 }",
        "type Z<T> { x: X<T> }\nfn f(z: Z<Plain>) -> u32 { 0 }\nfn main() -> u32 { 0 }",
        // A generic function instantiating the bounded type with a bad argument.
        "fn mk<U>(u: U) -> X<U> { X<U> { v: u } }\nfn main() -> u32 { let p := Plain { k: 1 }; let x := mk(p); 0 }",
    ] {
        rejects(&f, &format!("{prelude}{body}\n"), "TE007", missing);
    }
    for (body, code, text) in [
        (
            "type Y<T> where U: Weigh { v: T }\nfn main() -> u32 { 0 }",
            "TE007",
            "bound 'U: ...' names 'U', which is not a type parameter of 'Y'",
        ),
        (
            "type Y<T> where T: Weigh<u32> { v: T }\nfn main() -> u32 { 0 }",
            "ME005",
            "interface 'Weigh' expects 0 type argument(s)",
        ),
        (
            "type Y where T: Weigh { v: u32 }\nfn main() -> u32 { 0 }",
            "TE002",
            "where-constraints require generic parameters",
        ),
    ] {
        rejects(&f, &format!("{prelude}{body}\n"), code, text);
    }
}

#[test]
fn consuming_self_can_move_an_owner_field_and_releases_the_rest() {
    let f = Fixture::new("memobits-f4");
    let text = "x".repeat(1024);
    let source = format!(
        "type Parts {{ text: string, discarded: string, code: u32 }}\n\
         extend Parts {{ fn into_text(self) -> string {{ self.text }} }}\n\
         fn big() -> string {{ let s := \"{text}\".concat(\"\"); s }}\n\
         fn main() -> u32 {{ var total: u32 = 0; loop _ in 0..4096 {{\n\
             let parts := Parts {{ text: big(), discarded: big(), code: 1 }};\n\
             total = total + parts.into_text().len();\n\
         }} total }}\n"
    );
    project(&f, "f4-consuming-self", &source);
    run_source_and_wasm(
        &f,
        "f4-consuming-self.wasm",
        b"Result: u32(4194304)\n",
        b"Result: i32(4194304)\n",
    );

    let wasm_path = f.0.join("f4-consuming-self.wasm");
    let (capped, initial, maximum) = cap_memory(&fs::read(&wasm_path).unwrap());
    common::write_rewritten_wasm(&wasm_path, capped);
    assert_capped_memory(&wasm_path, initial, maximum);
    let wasm = f.run(&["run", "f4-consuming-self.wasm"]);
    assert!(
        wasm.status.success(),
        "capped-memory Wasm failed: {}",
        String::from_utf8_lossy(&wasm.stderr)
    );
    assert_eq!(wasm.stdout, b"Result: i32(4194304)\n");

    rejects(
        &f,
        "type Parts { text: string }\nextend Parts { fn read(borrow self) -> string { self.text } }\nfn main() -> u32 { let p := Parts { text: \"owned\" }; p.read().len() }\n",
        "TE022",
        "partial moves are deferred",
    );
}
