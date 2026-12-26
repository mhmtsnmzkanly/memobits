//! G6: numeric APIs for every integer width.
//!
//! Bitwise operators and shifts, `checked_*`, `wrapping_*`, `saturating_*`,
//! `overflowing_*` and `pow` are exercised over boundary values. Expectations are computed with Rust's
//! own integer methods at test time: each Memobits program folds its results
//! into a 64-bit hash with the same mixing step as the Rust side, so a whole
//! table of cases is checked by one `assert` per operation. The same programs
//! run from source (`mb test`, `mb run`) and as a standalone Wasm artifact.
//! Constant evaluation (static checks and `const` items) is compared with the
//! same Rust results, and constant shift counts and type errors are rejected.

mod common;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;

fn make_fixture(source: &str) -> Fixture {
    project_fixture(
        "memobits-g6",
        "[package]\nname='g6'\n[host.cli]\nentry='main::main'\n",
        &[("main", source)],
    )
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// Compile `source` and return stderr; the build must fail with `code`.
fn rejects(source: &str, code: &str) -> String {
    let f = make_fixture(source);
    let output = f.run(&["check"]);
    let stderr = text(&output.stderr);
    assert!(!output.status.success(), "accepted:\n{source}");
    assert!(
        stderr.contains(code),
        "expected {code} for:\n{source}\n{stderr}"
    );
    stderr
}

fn accepts(source: &str) {
    let f = make_fixture(source);
    let output = f.run(&["check"]);
    assert!(
        output.status.success(),
        "{source}\n{}",
        text(&output.stderr)
    );
}

// ---------------------------------------------------------------------------
// Rust-side reference semantics

trait Int: Copy {
    const NAME: &'static str;
    const BITS: u32;
    const SIGNED: bool;
    fn from_i128(value: i128) -> Self;
    fn to_i128(self) -> i128;
    fn add_wrapping(self, o: Self) -> Self;
    fn sub_wrapping(self, o: Self) -> Self;
    fn mul_wrapping(self, o: Self) -> Self;
    fn neg_wrapping(self) -> Self;
    fn add_saturating(self, o: Self) -> Self;
    fn sub_saturating(self, o: Self) -> Self;
    fn mul_saturating(self, o: Self) -> Self;
    fn add_checked(self, o: Self) -> Option<Self>;
    fn sub_checked(self, o: Self) -> Option<Self>;
    fn mul_checked(self, o: Self) -> Option<Self>;
    fn div_checked(self, o: Self) -> Option<Self>;
    fn rem_checked(self, o: Self) -> Option<Self>;
    fn neg_checked(self) -> Option<Self>;
    fn shl_checked(self, n: u32) -> Option<Self>;
    fn shr_checked(self, n: u32) -> Option<Self>;
    fn shl_wrapping(self, n: u32) -> Self;
    fn shr_wrapping(self, n: u32) -> Self;
    fn shl_plain(self, n: u32) -> Self;
    fn shr_plain(self, n: u32) -> Self;
    fn and(self, o: Self) -> Self;
    fn or(self, o: Self) -> Self;
    fn xor(self, o: Self) -> Self;
}

macro_rules! int_impl {
    ($t:ty, $name:expr, $signed:expr) => {
        impl Int for $t {
            const NAME: &'static str = $name;
            const BITS: u32 = <$t>::BITS;
            const SIGNED: bool = $signed;
            fn from_i128(value: i128) -> Self {
                value as $t
            }
            fn to_i128(self) -> i128 {
                self as i128
            }
            fn add_wrapping(self, o: Self) -> Self {
                <$t>::wrapping_add(self, o)
            }
            fn sub_wrapping(self, o: Self) -> Self {
                <$t>::wrapping_sub(self, o)
            }
            fn mul_wrapping(self, o: Self) -> Self {
                <$t>::wrapping_mul(self, o)
            }
            fn neg_wrapping(self) -> Self {
                <$t>::wrapping_neg(self)
            }
            fn add_saturating(self, o: Self) -> Self {
                <$t>::saturating_add(self, o)
            }
            fn sub_saturating(self, o: Self) -> Self {
                <$t>::saturating_sub(self, o)
            }
            fn mul_saturating(self, o: Self) -> Self {
                <$t>::saturating_mul(self, o)
            }
            fn add_checked(self, o: Self) -> Option<Self> {
                <$t>::checked_add(self, o)
            }
            fn sub_checked(self, o: Self) -> Option<Self> {
                <$t>::checked_sub(self, o)
            }
            fn mul_checked(self, o: Self) -> Option<Self> {
                <$t>::checked_mul(self, o)
            }
            fn div_checked(self, o: Self) -> Option<Self> {
                <$t>::checked_div(self, o)
            }
            fn rem_checked(self, o: Self) -> Option<Self> {
                // Rust reports `MIN % -1` as an overflow; Memobits (NUM-01)
                // defines it as zero, distinct from the division overflow.
                if o == 0 {
                    None
                } else {
                    Some(<$t>::wrapping_rem(self, o))
                }
            }
            fn neg_checked(self) -> Option<Self> {
                <$t>::checked_neg(self)
            }
            fn shl_checked(self, n: u32) -> Option<Self> {
                <$t>::checked_shl(self, n)
            }
            fn shr_checked(self, n: u32) -> Option<Self> {
                <$t>::checked_shr(self, n)
            }
            fn shl_wrapping(self, n: u32) -> Self {
                <$t>::wrapping_shl(self, n)
            }
            fn shr_wrapping(self, n: u32) -> Self {
                <$t>::wrapping_shr(self, n)
            }
            fn shl_plain(self, n: u32) -> Self {
                self << n
            }
            fn shr_plain(self, n: u32) -> Self {
                self >> n
            }
            fn and(self, o: Self) -> Self {
                self & o
            }
            fn or(self, o: Self) -> Self {
                self | o
            }
            fn xor(self, o: Self) -> Self {
                self ^ o
            }
        }
    };
}

int_impl!(i8, "i8", true);
int_impl!(i16, "i16", true);
int_impl!(i32, "i32", true);
int_impl!(i64, "i64", true);
int_impl!(u8, "u8", false);
int_impl!(u16, "u16", false);
int_impl!(u32, "u32", false);
int_impl!(u64, "u64", false);

fn min_of<T: Int>() -> i128 {
    if T::SIGNED {
        -(1i128 << (T::BITS - 1))
    } else {
        0
    }
}

fn max_of<T: Int>() -> i128 {
    if T::SIGNED {
        (1i128 << (T::BITS - 1)) - 1
    } else {
        (1i128 << T::BITS) - 1
    }
}

/// Boundary values: 0, 1, -1, MIN, MAX, MIN+1, MAX-1, powers of two and a few
/// small multipliers.
fn values<T: Int>() -> Vec<T> {
    let (min, max) = (min_of::<T>(), max_of::<T>());
    let mut all = vec![0, 1, 2, 3, 17, min, min + 1, max, max - 1];
    if T::SIGNED {
        all.extend([-1, -2, -3]);
    }
    for power in [T::BITS / 2, T::BITS - 2, T::BITS - 1] {
        all.push(1i128 << power);
    }
    all.push(max / 2 + 1);
    all.push(max / 3);
    all.retain(|v| (min..=max).contains(v));
    all.sort_unstable();
    all.dedup();
    all.into_iter().map(T::from_i128).collect()
}

/// Shift counts: 0, 1, width-1, width, width+1, 31, 32, 63, 64, large.
fn counts<T: Int>() -> Vec<u32> {
    let w = T::BITS;
    let mut all = vec![
        0,
        1,
        2,
        w / 2,
        w - 1,
        w,
        w + 1,
        31,
        32,
        33,
        63,
        64,
        100,
        255,
        u32::MAX,
    ];
    all.sort_unstable();
    all.dedup();
    all
}

fn mix(hash: u64, value: u64) -> u64 {
    (hash ^ value).wrapping_mul(1_099_511_628_211)
}

const SEED: u64 = 14_695_981_039_346_656_037;

fn as_u64<T: Int>(value: T) -> u64 {
    value.to_i128() as u64
}

fn option_u64<T: Int>(value: Option<T>) -> u64 {
    match value {
        Some(v) => as_u64(v).wrapping_add(7),
        None => 3,
    }
}

fn literal(value: i128) -> String {
    if value < 0 {
        format!("({value})")
    } else {
        value.to_string()
    }
}

// ---------------------------------------------------------------------------
// Program generation

const PRELUDE: &str = "fn mix(h: u64, x: u64) -> u64 { (h ^ x).wrapping_mul(1099511628211) }\n";

struct Table {
    /// (function name, expected hash)
    entries: Vec<(String, u64)>,
    source: String,
}

impl Table {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            source: PRELUDE.to_owned(),
        }
    }

    /// A function folding `body` over all value pairs `(x, y)`.
    fn pairs<T: Int>(&mut self, name: &str, body: &str, rust: impl Fn(T, T) -> Vec<u64>) {
        let vals = values::<T>();
        let list = vals
            .iter()
            .map(|v| literal(v.to_i128()))
            .collect::<Vec<_>>()
            .join(", ");
        let n = vals.len();
        let mut expected = SEED;
        for &x in &vals {
            for &y in &vals {
                for item in rust(x, y) {
                    expected = mix(expected, item);
                }
            }
        }
        self.source.push_str(&format!(
            "fn {name}() -> u64 {{\n    let a: array<{ty}, {n}> = [{list}];\n    let n: u32 = {n};\n    var h: u64 = {SEED};\n    loop i in 0..n {{\n        loop j in 0..n {{\n            let x := a[i];\n            let y := a[j];\n{body}\n        }}\n    }}\n    h\n}}\n",
            ty = T::NAME
        ));
        self.entries.push((name.to_owned(), expected));
    }

    /// A function folding `body` over all values `x` and shift counts `s`.
    fn shifts<T: Int>(&mut self, name: &str, body: &str, rust: impl Fn(T, u32) -> Vec<u64>) {
        let vals = values::<T>();
        let list = vals
            .iter()
            .map(|v| literal(v.to_i128()))
            .collect::<Vec<_>>()
            .join(", ");
        let cs = counts::<T>();
        let clist = cs.iter().map(u32::to_string).collect::<Vec<_>>().join(", ");
        let mut expected = SEED;
        for &x in &vals {
            for &s in &cs {
                for item in rust(x, s) {
                    expected = mix(expected, item);
                }
            }
        }
        self.source.push_str(&format!(
            "fn {name}() -> u64 {{\n    let a: array<{ty}, {n}> = [{list}];\n    let c: array<u32, {m}> = [{clist}];\n    let n: u32 = {n};\n    let m: u32 = {m};\n    var h: u64 = {SEED};\n    loop i in 0..n {{\n        loop k in 0..m {{\n            let x := a[i];\n            let s := c[k];\n{body}\n        }}\n    }}\n    h\n}}\n",
            ty = T::NAME,
            n = vals.len(),
            m = cs.len()
        ));
        self.entries.push((name.to_owned(), expected));
    }

    /// Append `test fn`s asserting every entry and a `main` that checks the
    /// same entries, so source tests, source run and Wasm run agree.
    fn finish(mut self) -> (String, usize) {
        for (name, expected) in self.entries.clone() {
            self.source.push_str(&format!(
                "test fn t_{name}() {{ assert({name}() == {expected}); }}\n"
            ));
        }
        self.source.push_str("fn main() -> i32 ! Error {\n");
        for (index, (name, expected)) in self.entries.iter().enumerate() {
            self.source.push_str(&format!(
                "    if {name}() != {expected} {{ return Err(Error {{ code: {} }}); }}\n",
                index + 1
            ));
        }
        self.source.push_str("    Ok(42)\n}\n");
        let count = self.entries.len();
        (self.source, count)
    }
}

fn build_table<T: Int>() -> (String, usize) {
    let mut t = Table::new();
    let w = T::BITS;
    // Bitwise operators, methods and compound assignment.
    t.pairs::<T>(
        "bitwise",
        "            h = mix(h, (x & y) as u64);\n            h = mix(h, (x | y) as u64);\n            h = mix(h, (x ^ y) as u64);\n            h = mix(h, x.bit_and(y) as u64);\n            h = mix(h, x.bit_or(y) as u64);\n            h = mix(h, x.bit_xor(y) as u64);\n            var p := x;\n            p &= y;\n            var q := x;\n            q |= y;\n            var r := x;\n            r ^= y;\n            h = mix(h, p as u64);\n            h = mix(h, q as u64);\n            h = mix(h, r as u64);",
        |x, y| {
            let (a, o, e) = (as_u64(x.and(y)), as_u64(x.or(y)), as_u64(x.xor(y)));
            vec![a, o, e, a, o, e, a, o, e]
        },
    );
    for (name, rust) in [
        ("wrapping_add", T::add_wrapping as fn(T, T) -> T),
        ("wrapping_sub", T::sub_wrapping),
        ("wrapping_mul", T::mul_wrapping),
        ("saturating_add", T::add_saturating),
        ("saturating_sub", T::sub_saturating),
        ("saturating_mul", T::mul_saturating),
    ] {
        t.pairs::<T>(
            name,
            &format!("            h = mix(h, x.{name}(y) as u64);"),
            move |x, y| vec![as_u64(rust(x, y))],
        );
    }
    for (name, rust) in [
        ("checked_add", T::add_checked as fn(T, T) -> Option<T>),
        ("checked_sub", T::sub_checked),
        ("checked_mul", T::mul_checked),
        ("checked_div", T::div_checked),
        ("checked_rem", T::rem_checked),
    ] {
        t.pairs::<T>(
            name,
            &format!(
                "            let o := x.{name}(y);\n            let m: u64 = match o {{ Some(v) => (v as u64).wrapping_add(7), None => 3 }};\n            h = mix(h, m);"
            ),
            move |x, y| vec![option_u64(rust(x, y))],
        );
    }
    t.pairs::<T>(
        "negation",
        "            h = mix(h, x.wrapping_neg() as u64);\n            let o := x.checked_neg();\n            let m: u64 = match o { Some(v) => (v as u64).wrapping_add(7), None => 3 };\n            h = mix(h, m);",
        |x, _| vec![as_u64(x.neg_wrapping()), option_u64(x.neg_checked())],
    );
    t.shifts::<T>(
        "shifts",
        &format!(
            "            if s < {w} {{\n                h = mix(h, (x << s) as u64);\n                h = mix(h, (x >> s) as u64);\n                var p := x;\n                p <<= s;\n                var q := x;\n                q >>= s;\n                h = mix(h, p as u64);\n                h = mix(h, q as u64);\n            }}"
        ),
        move |x, s| {
            if s < w {
                let (l, r) = (as_u64(x.shl_plain(s)), as_u64(x.shr_plain(s)));
                vec![l, r, l, r]
            } else {
                vec![]
            }
        },
    );
    t.shifts::<T>(
        "wrapping_shifts",
        "            h = mix(h, x.wrapping_shl(s) as u64);\n            h = mix(h, x.wrapping_shr(s) as u64);",
        |x, s| vec![as_u64(x.shl_wrapping(s)), as_u64(x.shr_wrapping(s))],
    );
    t.shifts::<T>(
        "checked_shifts",
        "            let l := x.checked_shl(s);\n            let r := x.checked_shr(s);\n            let lm: u64 = match l { Some(v) => (v as u64).wrapping_add(7), None => 3 };\n            let rm: u64 = match r { Some(v) => (v as u64).wrapping_add(7), None => 3 };\n            h = mix(h, lm);\n            h = mix(h, rm);",
        |x, s| vec![option_u64(x.shl_checked(s)), option_u64(x.shr_checked(s))],
    );
    t.finish()
}

fn check_type<T: Int>() {
    let (source, tests) = build_table::<T>();
    let f = make_fixture(&source);
    let name = T::NAME;

    let checked = f.run(&["check"]);
    assert!(
        checked.status.success(),
        "{name}: {}",
        text(&checked.stderr)
    );

    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    assert!(
        report.status.success()
            && stdout.contains(&format!("test result: ok. {tests} passed; 0 failed")),
        "{name}: {stdout}{}",
        text(&report.stderr)
    );

    let source_run = f.run(&["run"]);
    assert!(
        source_run.status.success() && source_run.stderr.is_empty(),
        "{name} source run: {}",
        text(&source_run.stderr)
    );
    assert_eq!(text(&source_run.stdout), "Result: Ok(i32(42))\n", "{name}");

    let build = f.run(&["build", "--core", "--output", "g6.wasm"]);
    assert!(build.status.success(), "{name}: {}", text(&build.stderr));
    let wasm = f.run(&["run", "g6.wasm"]);
    assert!(
        wasm.status.success() && wasm.stderr.is_empty(),
        "{name} wasm run: {}",
        text(&wasm.stderr)
    );
    assert_eq!(text(&wasm.stdout), "Result: Ok(i32(42))\n", "{name}");
}

#[test]
fn numeric_tables_match_rust_for_i8() {
    check_type::<i8>();
}

#[test]
fn numeric_tables_match_rust_for_i16() {
    check_type::<i16>();
}

#[test]
fn numeric_tables_match_rust_for_i32() {
    check_type::<i32>();
}

#[test]
fn numeric_tables_match_rust_for_i64() {
    check_type::<i64>();
}

#[test]
fn numeric_tables_match_rust_for_u8() {
    check_type::<u8>();
}

#[test]
fn numeric_tables_match_rust_for_u16() {
    check_type::<u16>();
}

#[test]
fn numeric_tables_match_rust_for_u32() {
    check_type::<u32>();
}

#[test]
fn numeric_tables_match_rust_for_u64() {
    check_type::<u64>();
}

// ---------------------------------------------------------------------------
// Constant evaluation parity

/// Constant operand pairs: every operation below is applied to literals.
fn const_values<T: Int>() -> Vec<T> {
    let (min, max) = (min_of::<T>(), max_of::<T>());
    let mut all = vec![0, 1, 3, min, min + 1, max, max - 1, max / 2 + 1];
    if T::SIGNED {
        all.extend([-1, -3]);
    }
    all.retain(|v| (min..=max).contains(v));
    all.sort_unstable();
    all.dedup();
    all.into_iter().map(T::from_i128).collect()
}

/// Statements `1 / ((EXPR) - (R))` (a division by zero exactly when the static
/// fold of EXPR is R) and the off-by-one twins that must stay silent.
fn fold_lines<T: Int>() -> (String, String, usize) {
    let ty = T::NAME;
    let (mut equal, mut different) = (String::new(), String::new());
    let mut count = 0;
    let mut add = |expression: String, result: T| {
        let r = result.to_i128();
        equal.push_str(&format!(
            "    let e{count}: {ty} = 1 / (({expression}) - {});\n",
            literal(r)
        ));
        let shifted = if r < max_of::<T>() { r + 1 } else { r - 1 };
        different.push_str(&if shifted > r {
            format!(
                "    let d{count}: {ty} = 1 / ({} - ({expression}));\n",
                literal(shifted)
            )
        } else {
            format!(
                "    let d{count}: {ty} = 1 / (({expression}) - {});\n",
                literal(shifted)
            )
        });
        count += 1;
    };
    let vals = const_values::<T>();
    for &x in &vals {
        let a = literal(x.to_i128());
        add(format!("{a}.wrapping_neg()"), x.neg_wrapping());
        for &y in &vals {
            let b = literal(y.to_i128());
            for (name, rust) in [
                ("wrapping_add", T::add_wrapping as fn(T, T) -> T),
                ("wrapping_sub", T::sub_wrapping),
                ("wrapping_mul", T::mul_wrapping),
                ("saturating_add", T::add_saturating),
                ("saturating_sub", T::sub_saturating),
                ("saturating_mul", T::mul_saturating),
            ] {
                add(format!("{a}.{name}({b})"), rust(x, y));
            }
            add(format!("{a}.bit_and({b})"), x.and(y));
            add(format!("{a}.bit_or({b})"), x.or(y));
            add(format!("{a}.bit_xor({b})"), x.xor(y));
            add(format!("{a} & {b}"), x.and(y));
            add(format!("{a} | {b}"), x.or(y));
            add(format!("{a} ^ {b}"), x.xor(y));
            // Strict operators fold only when the result is in range.
            if let Some(v) = x.add_checked(y) {
                add(format!("{a} + {b}"), v);
            }
            if let Some(v) = x.sub_checked(y) {
                add(format!("{a} - {b}"), v);
            }
            if let Some(v) = x.mul_checked(y) {
                add(format!("{a} * {b}"), v);
            }
            if y.to_i128() != 0 {
                if let Some(v) = x.div_checked(y) {
                    add(format!("{a} / {b}"), v);
                }
                if let Some(v) = x.rem_checked(y) {
                    add(format!("{a} % {b}"), v);
                }
            }
        }
        for s in [0u32, 1, 2, T::BITS - 1, T::BITS, T::BITS + 1, 40, 100] {
            add(format!("{a}.wrapping_shl({s})"), x.shl_wrapping(s));
            add(format!("{a}.wrapping_shr({s})"), x.shr_wrapping(s));
            if s < T::BITS {
                add(format!("{a} << {s}"), x.shl_plain(s));
                add(format!("{a} >> {s}"), x.shr_plain(s));
            }
        }
    }
    (equal, different, count)
}

fn check_fold<T: Int>() {
    let (equal, different, count) = fold_lines::<T>();
    let name = T::NAME;
    // Statements are split over several functions so one diagnostic per
    // statement is reported.
    let wrap = |lines: &str| -> String {
        let mut out = String::new();
        for (index, chunk) in lines.lines().collect::<Vec<_>>().chunks(40).enumerate() {
            out.push_str(&format!("fn chunk{index}() {{\n{}\n}}\n", chunk.join("\n")));
        }
        out.push_str("fn main() -> i32 { 42 }\n");
        out
    };
    let silent = make_fixture(&wrap(&different));
    let output = silent.run(&["check"]);
    assert!(
        output.status.success(),
        "{name}: a static fold disagrees with Rust (off-by-one twin rejected): {}",
        text(&output.stderr)
            .lines()
            .take(6)
            .collect::<Vec<_>>()
            .join("\n")
    );
    let folded = make_fixture(&wrap(&equal));
    let output = folded.run(&["check"]);
    let stderr = text(&output.stderr);
    assert!(!output.status.success(), "{name}: nothing folded");
    let hits = stderr.matches("LE002").count();
    assert_eq!(
        hits,
        count,
        "{name}: only {hits} of {count} constant expressions folded to the Rust result:\n{}",
        stderr.lines().take(6).collect::<Vec<_>>().join("\n")
    );
}

#[test]
fn static_folds_match_rust_for_signed_widths() {
    check_fold::<i8>();
    check_fold::<i16>();
    check_fold::<i32>();
    check_fold::<i64>();
}

#[test]
fn static_folds_match_rust_for_unsigned_widths() {
    check_fold::<u8>();
    check_fold::<u16>();
    check_fold::<u32>();
    check_fold::<u64>();
}

/// `const` items use the resolver's evaluator; compare bitwise and shift
/// results with Rust and with the runtime result of the same operation.
fn check_const_items<T: Int>() {
    let ty = T::NAME;
    let vals = const_values::<T>();
    let mut items = String::new();
    let mut asserts = String::new();
    let mut count = 0;
    let mut add = |op: &str, a: String, b: String, expected: T| {
        items.push_str(&format!("const C{count}: {ty} = {a} {op} {b};\n"));
        asserts.push_str(&format!(
            "    assert(C{count} == {});\n",
            literal(expected.to_i128())
        ));
        count += 1;
    };
    for &x in &vals {
        for &y in &vals {
            let (a, b) = (literal(x.to_i128()), literal(y.to_i128()));
            add("&", a.clone(), b.clone(), x.and(y));
            add("|", a.clone(), b.clone(), x.or(y));
            add("^", a, b, x.xor(y));
        }
        for s in 0..T::BITS {
            let a = literal(x.to_i128());
            add("<<", a.clone(), s.to_string(), x.shl_plain(s));
            add(">>", a, s.to_string(), x.shr_plain(s));
        }
    }
    // Chunk the assertions into several test functions.
    let mut source = items;
    for (index, chunk) in asserts.lines().collect::<Vec<_>>().chunks(60).enumerate() {
        source.push_str(&format!(
            "test fn consts{index}() {{\n{}\n}}\n",
            chunk.join("\n")
        ));
    }
    source.push_str("fn main() -> i32 { 42 }\n");
    let f = make_fixture(&source);
    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    assert!(
        report.status.success() && stdout.contains(" 0 failed"),
        "{ty}: {stdout}{}",
        text(&report.stderr)
    );

    // A constant shift count at or above the width is an error in a const item.
    let mut bad = String::new();
    for (index, s) in [T::BITS, T::BITS + 1, 255].into_iter().enumerate() {
        bad.push_str(&format!(
            "const L{index}: {ty} = 1 << {s};\nconst R{index}: {ty} = 1 >> {s};\n"
        ));
    }
    bad.push_str("fn main() -> i32 { 42 }\n");
    let f = make_fixture(&bad);
    let output = f.run(&["check"]);
    let stderr = text(&output.stderr);
    assert!(!output.status.success());
    assert_eq!(stderr.matches("LE003").count(), 6, "{ty}: {stderr}");
    assert!(
        stderr.contains(&format!("{ty} shift count must be less than {}", T::BITS)),
        "{stderr}"
    );
}

#[test]
fn const_items_match_rust_for_every_width() {
    check_const_items::<i8>();
    check_const_items::<i16>();
    check_const_items::<i32>();
    check_const_items::<i64>();
    check_const_items::<u8>();
    check_const_items::<u16>();
    check_const_items::<u32>();
    check_const_items::<u64>();
}

// ---------------------------------------------------------------------------
// Shift traps and static errors

#[test]
fn constant_shift_counts_at_or_above_the_width_fail_compilation() {
    // Operators and compound assignments are reported by different passes, so
    // they are checked in separate programs.
    let mut operators = String::new();
    let mut compound = String::new();
    let mut count = 0;
    for (ty, bits) in [
        ("i8", 8),
        ("i16", 16),
        ("i32", 32),
        ("i64", 64),
        ("u8", 8),
        ("u16", 16),
        ("u32", 32),
        ("u64", 64),
    ] {
        for count_value in [bits, bits + 1, 200] {
            for op in ["<<", ">>"] {
                operators.push_str(&format!(
                    "fn f{count}(x: {ty}) -> {ty} {{ x {op} {count_value} }}\n"
                ));
                count += 1;
            }
            compound.push_str(&format!(
                "fn g{count}() {{ var v: {ty} = 1; v <<= {count_value}; v >>= {count_value}; }}\n"
            ));
            count += 1;
        }
    }
    operators.push_str("fn main() -> i32 { 42 }\n");
    compound.push_str("fn main() -> i32 { 42 }\n");
    let stderr = rejects(&operators, "LE003");
    assert_eq!(stderr.matches("LE003").count(), 8 * 3 * 2, "{stderr}");
    assert!(
        stderr.contains("i8 shift count must be less than 8"),
        "{stderr}"
    );
    assert!(
        stderr.contains("u64 shift count must be less than 64"),
        "{stderr}"
    );
    let stderr = rejects(&compound, "LE003");
    assert_eq!(stderr.matches("LE003").count(), 8 * 3 * 2, "{stderr}");
    assert!(
        stderr.contains("i16 shift count must be less than 16"),
        "{stderr}"
    );

    // Counts below the width, and wrapping/checked methods with any count,
    // are accepted.
    accepts(
        "fn main() -> i32 { let a: i8 = 1; let b: u64 = 1; \
         let r := (a << 7) as i32 + (b >> 63) as i32 + a.wrapping_shl(200) as i32; \
         let c := b.checked_shr(64); r }\n",
    );
}

#[test]
fn dynamic_shift_counts_at_or_above_the_width_trap() {
    let mut source = String::new();
    let mut tests = 0;
    for (ty, bits) in [
        ("i8", 8),
        ("i16", 16),
        ("i32", 32),
        ("i64", 64),
        ("u8", 8),
        ("u16", 16),
        ("u32", 32),
        ("u64", 64),
    ] {
        for (op, name) in [("<<", "shl"), (">>", "shr")] {
            source.push_str(&format!(
                "fn {name}_{ty}(x: {ty}, c: u32) -> {ty} {{ x {op} c }}\n\
                 test fn {name}_{ty}_ok() {{ assert({name}_{ty}(1, {}) != 2); }}\n\
                 test fn {name}_{ty}_at_width() {{ assert({name}_{ty}(1, {bits}) == 0); }}\n\
                 test fn {name}_{ty}_above_width() {{ assert({name}_{ty}(1, {}) == 0); }}\n",
                bits - 1,
                bits + 5
            ));
            tests += 3;
        }
    }
    source.push_str("fn main() -> i32 { 42 }\n");
    let f = make_fixture(&source);
    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    // The `ok` tests pass (1 shifted by width-1 never equals 2 for width > 2);
    // the other 32 trap with the shift-count reason.
    assert!(
        stdout.contains(&format!("{} passed; 32 failed", tests - 32)),
        "{stdout}"
    );
    assert_eq!(
        stdout
            .matches("shift count must be less than the bit width")
            .count(),
        32,
        "{stdout}"
    );
}

#[test]
fn operations_that_still_trap_keep_their_controlled_traps() {
    // The strict operators are unchanged for every width: overflow and
    // division failures trap, while checked_* never trap.
    let source = include_str!("fixtures/g6_numerics/arithmetic_traps.mb");
    let f = make_fixture(source);
    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    assert!(stdout.contains("1 passed; 2 failed"), "{stdout}");
    assert!(stdout.contains("integer overflow in addition"), "{stdout}");
    assert!(stdout.contains("integer overflow in division"), "{stdout}");
}

// ---------------------------------------------------------------------------
// Typing

#[test]
fn numeric_apis_reject_mismatched_and_non_integer_operands() {
    for (source, code, message) in [
        (
            "fn main() -> i32 { let a: i8 = 1; let b: i16 = 1; let c := a & b; 0 }",
            "TE002",
            "expected i8, found i16",
        ),
        (
            "fn main() -> i32 { let a: u8 = 1; let b: i8 = 1; let c := a | b; 0 }",
            "TE002",
            "expected u8, found i8",
        ),
        (
            "fn main() -> i32 { let a: i64 = 1; let n: i64 = 1; let c := a << n; 0 }",
            "TE002",
            "expected u32, found i64",
        ),
        (
            "fn main() -> i32 { var a: i16 = 1; let n: u8 = 1; a >>= n; 0 }",
            "TE002",
            "expected u32, found u8",
        ),
        (
            "fn main() -> i32 { let a: f64 = 1.0; let c := a & a; 0 }",
            "TE007",
            "bitwise operators require integers",
        ),
        (
            "fn main() -> i32 { let a: f32 = 1.0; let c := a << 1; 0 }",
            "TE007",
            "shift requires integers",
        ),
        (
            "fn main() -> i32 { let a: bool = true; let c := a ^ a; 0 }",
            "TE007",
            "bitwise operators require integers",
        ),
        (
            "fn main() -> i32 { var a: f64 = 1.0; a &= 1.0; 0 }",
            "TE007",
            "bitwise compound assignment requires an integer binding",
        ),
        (
            "fn main() -> i32 { let a: f64 = 1.0; let c := a.checked_add(a); 0 }",
            "TE007",
            "checked_add() requires an integer receiver",
        ),
        (
            "fn main() -> i32 { let a: bool = true; let c := a.wrapping_add(a); 0 }",
            "TE007",
            "wrapping_add() requires an integer receiver",
        ),
        (
            "fn main() -> i32 { let a: f32 = 1.0; let c := a.saturating_mul(a); 0 }",
            "TE007",
            "saturating_mul() requires an integer receiver",
        ),
        (
            "fn main() -> i32 { let a: u8 = 2; let c := a.abs(); 0 }",
            "TE007",
            "abs() requires a signed integer receiver",
        ),
        (
            "fn main() -> i32 { let a: f64 = -2.0; let c := a.abs(1); 0 }",
            "TE010",
            "abs() expects 0 arguments",
        ),
        (
            "fn main() -> i32 { let a: f32 = 2.0; let c := a.sqrt(1); 0 }",
            "TE010",
            "sqrt() expects 0 arguments",
        ),
        (
            "fn main() -> i32 { let a: u8 = 2; let c := a.sqrt(); 0 }",
            "TE007",
            "sqrt() requires a floating-point receiver",
        ),
        (
            "fn main() -> i32 { let a: i8 = 2; let c := a.abs(1); 0 }",
            "TE010",
            "abs() expects 0 arguments",
        ),
        (
            "fn main() -> i32 { let a: i8 = 1; let n: i8 = 1; let c := a.rotate_left(n); 0 }",
            "TE002",
            "expected u32, found i8",
        ),
        (
            "fn main() -> i32 { let a: f32 = 1.0; let c := a.rotate_right(1); 0 }",
            "TE007",
            "rotate_right() requires an integer receiver",
        ),
        (
            "fn main() -> i32 { let a: u8 = 1; let c := a.rotate_left(); 0 }",
            "TE010",
            "rotate_left() expects 1 argument",
        ),
        (
            "fn main() -> i32 { let a: u8 = 1; let c: u32 = a.rotate_right(1); 0 }",
            "TE002",
            "expected u32, found u8",
        ),
        (
            "fn main() -> i32 { let a: f64 = 1.0; let c := a.count_ones(); 0 }",
            "TE007",
            "count_ones() requires an integer receiver",
        ),
        (
            "fn main() -> i32 { let a: u8 = 1; let c := a.leading_zeros(1); 0 }",
            "TE010",
            "leading_zeros() expects 0 arguments",
        ),
        (
            "fn main() -> i32 { let a: u8 = 1; let c: u8 = a.count_zeros(); 0 }",
            "TE002",
            "expected u8, found u32",
        ),
        (
            "fn main() -> i32 { let a: i8 = 1; let b: u8 = 1; let c := a.checked_add(b); 0 }",
            "TE002",
            "expected i8, found u8",
        ),
        (
            "fn main() -> i32 { let a: u16 = 1; let b: u32 = 1; let c := a.saturating_sub(b); 0 }",
            "TE002",
            "expected u16, found u32",
        ),
        (
            "fn main() -> i32 { let a: i64 = 1; let n: i32 = 1; let c := a.wrapping_shl(n); 0 }",
            "TE002",
            "expected u32, found i32",
        ),
        (
            "fn main() -> i32 { let a: u8 = 1; let n: u8 = 1; let c := a.checked_shr(n); 0 }",
            "TE002",
            "expected u32, found u8",
        ),
        (
            "fn main() -> i32 { let a: i8 = 2; let n: i8 = 3; let c := a.pow(n); 0 }",
            "TE002",
            "expected u32, found i8",
        ),
        (
            "fn main() -> i32 { let a: f64 = 2.0; let c := a.pow(3); 0 }",
            "TE007",
            "pow() requires an integer receiver",
        ),
        (
            "fn main() -> i32 { let a: i8 = 2; let c := a.pow(); 0 }",
            "TE010",
            "pow() expects 1 argument",
        ),
        (
            "fn main() -> i32 { let a: i8 = 1; let c: i8 = a.checked_add(1); 0 }",
            "TE002",
            "expected i8",
        ),
        (
            "fn main() -> i32 { let a: i8 = 1; let c := a.checked_neg(1); 0 }",
            "TE010",
            "checked_neg() expects 0 arguments",
        ),
        (
            "fn main() -> i32 { let a: i8 = 1; let c := a.wrapping_add(); 0 }",
            "TE010",
            "wrapping_add() expects 1 argument",
        ),
    ] {
        let stderr = rejects(&format!("{source}\n"), code);
        assert!(
            stderr.contains(message),
            "{source}\nexpected `{message}`:\n{stderr}"
        );
    }
}

#[test]
fn checked_results_are_optionals_of_the_receiver_type() {
    accepts(include_str!("fixtures/g6_numerics/checked_optionals.mb"));
}

#[test]
fn overflowing_add_sub_and_neg_match_rust_boundaries() {
    let source = r#"
fn check_i8() -> bool {
    let high: i8 = 127;
    let low: i8 = -128;
    let (sum, sum_overflow) := high.overflowing_add(1);
    let (difference, sub_overflow) := low.overflowing_sub(1);
    let (negative, neg_overflow) := low.overflowing_neg();
    let (negated_one, one_overflow) := 1.overflowing_neg();
    let (negated_zero, zero_overflow) := 0.overflowing_neg();
    sum == -128 && sum_overflow
        && difference == 127 && sub_overflow
        && negative == -128 && neg_overflow
        && negated_one == -1 && !one_overflow
        && negated_zero == 0 && !zero_overflow
}
fn check_u8() -> bool {
    let high: u8 = 255;
    let zero: u8 = 0;
    let one: u8 = 1;
    let (sum, sum_overflow) := high.overflowing_add(1);
    let (difference, sub_overflow) := zero.overflowing_sub(1);
    let (negative, neg_overflow) := one.overflowing_neg();
    let (zero_negative, zero_overflow) := zero.overflowing_neg();
    sum == 0 && sum_overflow
        && difference == 255 && sub_overflow
        && negative == 255 && neg_overflow
        && zero_negative == 0 && !zero_overflow
}
fn check_i64() -> bool {
    let high: i64 = 9223372036854775807;
    let low: i64 = -9223372036854775808;
    let (sum, sum_overflow) := high.overflowing_add(1);
    let (difference, sub_overflow) := low.overflowing_sub(1);
    let (negative, neg_overflow) := low.overflowing_neg();
    sum == low && sum_overflow
        && difference == high && sub_overflow
        && negative == low && neg_overflow
}
fn check_u64() -> bool {
    let high: u64 = 18446744073709551615;
    let zero: u64 = 0;
    let one: u64 = 1;
    let (sum, sum_overflow) := high.overflowing_add(1);
    let (difference, sub_overflow) := zero.overflowing_sub(1);
    let (negative, neg_overflow) := one.overflowing_neg();
    sum == 0 && sum_overflow
        && difference == high && sub_overflow
        && negative == high && neg_overflow
}
fn main() -> i32 {
    if !check_i8() { 1 }
    else if !check_u8() { 2 }
    else if !check_i64() { 3 }
    else if !check_u64() { 4 }
    else { 42 }
}
"#;
    let f = make_fixture(source);
    let check = f.run(&["check"]);
    assert!(check.status.success(), "{}", text(&check.stderr));
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{}", text(&source_run.stderr));
    assert_eq!(text(&source_run.stdout), "Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "overflowing.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let wasm_run = f.run(&["run", "overflowing.wasm"]);
    assert!(wasm_run.status.success(), "{}", text(&wasm_run.stderr));
    assert_eq!(text(&wasm_run.stdout), "Result: i32(42)\n");
}

#[test]
fn overflowing_mul_matches_rust_boundaries_and_non_overflowing_products() {
    let source = r#"
fn check_i8() -> i32 {
    let high: i8 = 100;
    let low: i8 = -128;
    let small: i8 = -7;
    let (product, overflow) := high.overflowing_mul(2);
    let (minimum, min_overflow) := low.overflowing_mul(-1);
    let (ordinary, ordinary_overflow) := small.overflowing_mul(3);
    if product != -56 { 11 } else {
        if !overflow { 12 } else {
            if minimum != -128 { 13 } else {
                if !min_overflow { 14 } else {
                    if ordinary != -21 { 15 } else {
                        if ordinary_overflow { 16 } else { 42 }
                    }
                }
            }
        }
    }
}

fn check_u8() -> bool {
    let high: u8 = 255;
    let zero: u8 = 0;
    let dozen: u8 = 12;
    let (product, overflow) := high.overflowing_mul(2);
    let (zero_product, zero_overflow) := zero.overflowing_mul(255);
    let (ordinary, ordinary_overflow) := dozen.overflowing_mul(10);
    product == 254 && overflow
        && zero_product == 0 && !zero_overflow
        && ordinary == 120 && !ordinary_overflow
}
fn check_i64() -> bool {
    let high: i64 = 9223372036854775807;
    let low: i64 = -9223372036854775808;
    let (product, overflow) := high.overflowing_mul(2);
    let (minimum, min_overflow) := low.overflowing_mul(-1);
    product == -2 && overflow && minimum == low && min_overflow
}
fn check_i16() -> bool {
    let high: i16 = 32767;
    let (product, overflow) := high.overflowing_mul(2);
    product == -2 && overflow
}
fn check_i32() -> bool {
    let high: i32 = 2147483647;
    let low: i32 = -2147483648;
    let (product, overflow) := high.overflowing_mul(2);
    let (minimum, min_overflow) := low.overflowing_mul(-1);
    product == -2 && overflow && minimum == low && min_overflow
}
fn check_u64() -> bool {
    let high: u64 = 18446744073709551615;
    let (product, overflow) := high.overflowing_mul(2);
    product == 18446744073709551614 && overflow
}
fn check_u16() -> bool {
    let high: u16 = 65535;
    let (product, overflow) := high.overflowing_mul(2);
    product == 65534 && overflow
}
fn check_u32() -> bool {
    let high: u32 = 4294967295;
    let (product, overflow) := high.overflowing_mul(2);
    product == 4294967294 && overflow
}
fn main() -> i32 {
    if check_i8() != 42 { check_i8() }
    else if !check_u8() { 2 }
    else if !check_i64() { 3 }
    else if !check_u64() { 4 }
    else if !check_i16() { 5 }
    else if !check_i32() { 6 }
    else if !check_u16() { 7 }
    else if !check_u32() { 8 }
    else { 42 }
}
"#;
    let f = make_fixture(source);
    let check = f.run(&["check"]);
    assert!(check.status.success(), "{}", text(&check.stderr));
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{}", text(&source_run.stderr));
    assert_eq!(text(&source_run.stdout), "Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "overflowing-mul.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let wasm_run = f.run(&["run", "overflowing-mul.wasm"]);
    assert!(wasm_run.status.success(), "{}", text(&wasm_run.stderr));
    assert_eq!(text(&wasm_run.stdout), "Result: i32(42)\n");
}

#[test]
fn integer_pow_matches_rust_and_traps_on_overflow() {
    let source = r#"
fn main() -> i32 {
    let positive: i8 = 3;
    let negative: i8 = -2;
    let minus_one: i8 = -1;
    let zero: i8 = 0;
    let signed16: i16 = 3;
    let signed32: i32 = 3;
    let signed64: i64 = 3;
    let unsigned8: u8 = 5;
    let unsigned16: u16 = 5;
    let unsigned32: u32 = 5;
    let unsigned64: u64 = 5;
    let exponent: u32 = 4;
    let odd_exponent: u32 = 5;
    let huge_exponent: u32 = 4294967295;
    if positive.pow(exponent) == 81
        && negative.pow(odd_exponent) == -32
        && minus_one.pow(huge_exponent) == -1
        && zero.pow(0) == 1
        && zero.pow(odd_exponent) == 0
        && signed16.pow(5) == 243
        && signed32.pow(6) == 729
        && signed64.pow(7) == 2187
        && unsigned8.pow(2) == 25
        && unsigned16.pow(3) == 125
        && unsigned32.pow(4) == 625
        && unsigned64.pow(5) == 3125
    { 42 } else { 1 }
}
"#;
    let f = make_fixture(source);
    let check = f.run(&["check"]);
    assert!(check.status.success(), "{}", text(&check.stderr));
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{}", text(&source_run.stderr));
    assert_eq!(text(&source_run.stdout), "Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "pow.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["run", "--engine", "wasmtime", "pow.wasm"]);
        assert!(exec.status.success(), "{}", text(&exec.stderr));
        assert_eq!(text(&exec.stdout), "Result: i32(42)\n");
    }
    let wasm_run = f.run(&["run", "pow.wasm"]);
    assert!(wasm_run.status.success(), "{}", text(&wasm_run.stderr));
    assert_eq!(text(&wasm_run.stdout), "Result: i32(42)\n");

    let overflow = make_fixture(
        "fn main() -> i32 { let base: i8 = 2; let exponent: u32 = 7; base.pow(exponent) as i32 }",
    );
    let run = overflow.run(&["run"]);
    assert!(!run.status.success(), "{}", text(&run.stdout));
    assert!(
        text(&run.stderr).contains("integer overflow in multiplication"),
        "{}",
        text(&run.stderr)
    );
    let build = overflow.run(&["build", "--core", "--output", "pow-overflow.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let artifact_run = overflow.run(&["run", "pow-overflow.wasm"]);
    assert!(!artifact_run.status.success());
    assert!(
        text(&artifact_run.stderr).contains("integer overflow in multiplication"),
        "{}",
        text(&artifact_run.stderr)
    );
}

#[test]
fn integer_pow_rejects_statically_known_overflow() {
    let stderr = rejects("fn main() -> i32 { (2 as i8).pow(7) as i32 }", "LE001");
    assert!(
        stderr.contains("integer overflow in statically known expression"),
        "{stderr}"
    );
}

#[test]
fn integer_abs_matches_rust_and_traps_on_minimum() {
    let source = r#"
fn main() -> i32 {
    let neg8: i8 = -7;
    let pos16: i16 = 123;
    let neg32: i32 = -12345;
    let neg64: i64 = -9223372036854770000;
    let zero: i8 = 0;
    if neg8.abs() == 7
        && pos16.abs() == 123
        && neg32.abs() == 12345
        && neg64.abs() == 9223372036854770000
        && zero.abs() == 0
    { 42 } else { 1 }
}
"#;
    let f = make_fixture(source);
    let check = f.run(&["check"]);
    assert!(check.status.success(), "{}", text(&check.stderr));
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{}", text(&source_run.stderr));
    assert_eq!(text(&source_run.stdout), "Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "abs.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["run", "--engine", "wasmtime", "abs.wasm"]);
        assert!(exec.status.success(), "{}", text(&exec.stderr));
        assert_eq!(text(&exec.stdout), "Result: i32(42)\n");
    }
    let wasm_run = f.run(&["run", "abs.wasm"]);
    assert!(wasm_run.status.success(), "{}", text(&wasm_run.stderr));
    assert_eq!(text(&wasm_run.stdout), "Result: i32(42)\n");

    let overflow = make_fixture("fn main() -> i32 { (-128 as i8).abs() as i32 }");
    let check = overflow.run(&["check"]);
    assert!(!check.status.success());
    assert!(text(&check.stderr).contains("integer overflow in statically known expression"));

    let dynamic_overflow = make_fixture(
        "fn absolute(value: i8) -> i8 { value.abs() } fn main() -> i32 { let minimum: i8 = -128; absolute(minimum) as i32 }",
    );
    let run = dynamic_overflow.run(&["run"]);
    assert!(!run.status.success());
    assert!(
        text(&run.stderr).contains("integer overflow in negation"),
        "{}",
        text(&run.stderr)
    );
    let build = dynamic_overflow.run(&["build", "--core", "--output", "abs-overflow.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    let artifact_run = dynamic_overflow.run(&["run", "abs-overflow.wasm"]);
    assert!(!artifact_run.status.success());
    assert!(
        text(&artifact_run.stderr).contains("integer overflow in negation"),
        "{}",
        text(&artifact_run.stderr)
    );
}

#[test]
fn integer_rotations_match_rust_for_every_width_and_large_counts() {
    let source = r#"
fn main() -> i32 {
    let count: u32 = 1;
    let same_width: u32 = 8;
    let huge: u32 = 4294967295;
    let signed8: i8 = -127;
    let unsigned8: u8 = 129;
    let signed16: i16 = -32767;
    let unsigned16: u16 = 32769;
    let signed32: i32 = -2147483647;
    let unsigned32: u32 = 2147483649;
    let signed64: i64 = -9223372036854775807;
    let unsigned64: u64 = 9223372036854775809;
    if signed8.rotate_left(count) == 3
        && signed8.rotate_right(count) == -64
        && unsigned8.rotate_left(count) == 3
        && unsigned8.rotate_right(count) == 192
        && unsigned8.rotate_left(same_width) == unsigned8
        && unsigned8.rotate_left(huge) == 192
        && signed16.rotate_left(count) == 3
        && signed16.rotate_right(count) == -16384
        && unsigned16.rotate_left(count) == 3
        && unsigned16.rotate_right(count) == 49152
        && signed32.rotate_left(count) == 3
        && signed32.rotate_right(count) == -1073741824
        && unsigned32.rotate_left(count) == 3
        && unsigned32.rotate_right(count) == 3221225472
        && signed64.rotate_left(count) == 3
        && signed64.rotate_right(count) == -4611686018427387904
        && unsigned64.rotate_left(count) == 3
        && unsigned64.rotate_right(count) == 13835058055282163712
    { 42 } else { 1 }
}
"#;
    let f = make_fixture(source);
    let check = f.run(&["check"]);
    assert!(check.status.success(), "{}", text(&check.stderr));
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{}", text(&source_run.stderr));
    assert_eq!(text(&source_run.stdout), "Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "rotations.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["run", "--engine", "wasmtime", "rotations.wasm"]);
        assert!(exec.status.success(), "{}", text(&exec.stderr));
        assert_eq!(text(&exec.stdout), "Result: i32(42)\n");
    }
    let wasm_run = f.run(&["run", "rotations.wasm"]);
    assert!(wasm_run.status.success(), "{}", text(&wasm_run.stderr));
    assert_eq!(text(&wasm_run.stdout), "Result: i32(42)\n");
    accepts("fn main() -> i32 { (129 as u8).rotate_right(1) as i32 }");
}

#[test]
fn integer_bit_counts_match_rust_for_every_width() {
    let source = r#"
fn main() -> i32 {
    let signed8: i8 = -128;
    let unsigned8: u8 = 129;
    let signed16: i16 = 1;
    let unsigned16: u16 = 32769;
    let signed32: i32 = -1;
    let unsigned32: u32 = 0;
    let signed64: i64 = -9223372036854775808;
    let unsigned64: u64 = 18446744073709551615;
    if signed8.count_ones() == 1 && signed8.count_zeros() == 7
        && signed8.leading_zeros() == 0 && signed8.trailing_zeros() == 7
        && signed8.leading_ones() == 1 && signed8.trailing_ones() == 0
        && unsigned8.count_ones() == 2 && unsigned8.count_zeros() == 6
        && unsigned8.leading_zeros() == 0 && unsigned8.trailing_zeros() == 0
        && unsigned8.leading_ones() == 1 && unsigned8.trailing_ones() == 1
        && signed16.count_ones() == 1 && signed16.count_zeros() == 15
        && signed16.leading_zeros() == 15 && signed16.trailing_zeros() == 0
        && signed16.leading_ones() == 0 && signed16.trailing_ones() == 1
        && unsigned16.count_ones() == 2 && unsigned16.count_zeros() == 14
        && unsigned16.leading_zeros() == 0 && unsigned16.trailing_zeros() == 0
        && unsigned16.leading_ones() == 1 && unsigned16.trailing_ones() == 1
        && signed32.count_ones() == 32 && signed32.count_zeros() == 0
        && signed32.leading_zeros() == 0 && signed32.trailing_zeros() == 0
        && signed32.leading_ones() == 32 && signed32.trailing_ones() == 32
        && unsigned32.count_ones() == 0 && unsigned32.count_zeros() == 32
        && unsigned32.leading_zeros() == 32 && unsigned32.trailing_zeros() == 32
        && unsigned32.leading_ones() == 0 && unsigned32.trailing_ones() == 0
        && signed64.count_ones() == 1 && signed64.count_zeros() == 63
        && signed64.leading_zeros() == 0 && signed64.trailing_zeros() == 63
        && signed64.leading_ones() == 1 && signed64.trailing_ones() == 0
        && unsigned64.count_ones() == 64 && unsigned64.count_zeros() == 0
        && unsigned64.leading_zeros() == 0 && unsigned64.trailing_zeros() == 0
        && unsigned64.leading_ones() == 64 && unsigned64.trailing_ones() == 64
    { 42 } else { 1 }
}
"#;
    let f = make_fixture(source);
    let check = f.run(&["check"]);
    assert!(check.status.success(), "{}", text(&check.stderr));
    let source_run = f.run(&["run"]);
    assert!(source_run.status.success(), "{}", text(&source_run.stderr));
    assert_eq!(text(&source_run.stdout), "Result: i32(42)\n");
    let build = f.run(&["build", "--core", "--output", "bit-counts.wasm"]);
    assert!(build.status.success(), "{}", text(&build.stderr));
    #[cfg(feature = "wasmtime")]
    {
        let exec = f.run(&["run", "--engine", "wasmtime", "bit-counts.wasm"]);
        assert!(exec.status.success(), "{}", text(&exec.stderr));
        assert_eq!(text(&exec.stdout), "Result: i32(42)\n");
    }
    let wasm_run = f.run(&["run", "bit-counts.wasm"]);
    assert!(wasm_run.status.success(), "{}", text(&wasm_run.stderr));
    assert_eq!(text(&wasm_run.stdout), "Result: i32(42)\n");
    accepts("fn main() -> i32 { (1 as u8).leading_zeros() as i32 }");
}

#[test]
fn integer_bit_methods_evaluate_operands_once_in_source_order() {
    let source = r#"
fn receiver(trace: share u32) -> u8 {
    trace = trace * 10 + 1;
    129
}

fn count(trace: share u32) -> u32 {
    trace = trace * 10 + 2;
    1
}

test fn operand_order() {
    var trace: u32 = 0;
    let rotated: u8 = receiver(trace.share()).rotate_right(count(trace.share()));
    let ones: u32 = receiver(trace.share()).count_ones();
    assert(rotated == 192);
    assert(ones == 2);
    assert(trace == 121);
}

fn main() -> i32 { 42 }
"#;
    let f = make_fixture(source);
    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    assert!(
        report.status.success() && stdout.contains("1 passed; 0 failed"),
        "{stdout}{}",
        text(&report.stderr)
    );
}

#[test]
fn untyped_literal_operands_take_their_context_type() {
    let source = include_str!("fixtures/g6_numerics/literal_context_types.mb");
    let f = make_fixture(source);
    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    assert!(
        report.status.success() && stdout.contains("1 passed; 0 failed"),
        "{stdout}{}",
        text(&report.stderr)
    );
}

#[test]
fn nominal_operator_dispatch_is_unchanged() {
    // User-defined `&`, `<<` and `&=` still select the extension methods.
    let source = include_str!("fixtures/g6_numerics/user_defined_bit_ops.mb");
    let f = make_fixture(source);
    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    assert!(
        report.status.success() && stdout.contains("1 passed; 0 failed"),
        "{stdout}{}",
        text(&report.stderr)
    );
}

#[test]
fn static_bit_counts_use_receiver_width_before_division_checks() {
    accepts("fn main() -> u32 { 24u32 / (31u32 - (1u8).leading_zeros()) }");
    for (ty, width) in [("u8", 8), ("i16", 16), ("u32", 32), ("i64", 64)] {
        let source = format!("fn main() -> u32 {{ 1u32 / ({width}u32 - (0{ty}).count_zeros()) }}");
        rejects(&source, "LE002");
    }
}

#[test]
fn float_absolute_and_sqrt_preserve_ieee_zero_signs() {
    let source = r#"
test fn float_absolute_and_sqrt() {
    assert((-2.0f64).abs() == 2.0f64);
    let negative_zero := -0.0f64;
    assert(1.0f64 / negative_zero.sqrt() < 0.0f64);
    assert(1.0f64 / negative_zero.abs() > 0.0f64);
}
fn main() -> i32 { 0 }
"#;
    let f = make_fixture(source);
    let report = f.run(&["test"]);
    let stdout = text(&report.stdout);
    assert!(
        report.status.success() && stdout.contains("1 passed; 0 failed"),
        "{stdout}{}",
        text(&report.stderr)
    );
}
