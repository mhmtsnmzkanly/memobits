//! Exercise numeric lowering with independently calculated boundary results.
mod common;
use common::Fixture;
use std::fmt::Write;

#[derive(Clone, Copy)]
struct Integer {
    signed: bool,
    bits: u32,
}

impl Integer {
    fn name(self) -> String {
        format!("{}{}", if self.signed { "i" } else { "u" }, self.bits)
    }

    fn bounds(self) -> (i128, i128) {
        if self.signed {
            (-(1i128 << (self.bits - 1)), (1i128 << (self.bits - 1)) - 1)
        } else {
            (0, (1i128 << self.bits) - 1)
        }
    }

    fn cast(self, value: i128) -> i128 {
        let modulus = 1i128 << self.bits;
        let residue = value.rem_euclid(modulus);
        if self.signed && residue >= modulus / 2 {
            residue - modulus
        } else {
            residue
        }
    }

    fn literal(self, value: i128) -> String {
        format!("{value}{}", self.name())
    }
}

fn types() -> Vec<Integer> {
    [8, 16, 32, 64]
        .into_iter()
        .flat_map(|bits| [false, true].map(|signed| Integer { signed, bits }))
        .collect()
}

fn run_modes(f: &Fixture, source: &str) {
    f.write("src/app.mb", source);
    let direct = f.run(&["run"]);
    assert!(direct.status.success(), "{direct:?}\n{source}");
    assert_eq!(
        String::from_utf8_lossy(&direct.stdout).trim(),
        "Result: i32(42)"
    );
    assert!(direct.stderr.is_empty());
    for flags in [
        &["build", "--core"][..],
        &["build", "--core", "--fold-constants", "--dead-code"][..],
    ] {
        let build = f.run(flags);
        assert!(build.status.success(), "{build:?}\n{source}");
        let run = f.run(&["run", &f.app_path()]);
        assert!(run.status.success(), "{run:?}\n{source}");
        assert_eq!(run.stdout, direct.stdout);
        assert_eq!(run.stderr, direct.stderr);
    }
}

fn fixture(name: &str) -> Fixture {
    let f = Fixture::new(name);
    f.write(
        "project.toml",
        "[package]\nname='numeric-matrix'\n[host.cli]\nentry='app::main'\n",
    );
    f
}

#[test]
fn cross_width_casts_match_low_bit_reference() {
    let f = fixture("numeric-casts");
    for source in types() {
        let mut program = String::new();
        for target in types() {
            let s = source.name();
            let t = target.name();
            writeln!(program, "fn cast_{t}(x: {s}) -> {t} {{ x as {t} }}").unwrap();
        }
        program.push_str("fn main() -> i32 {\n");
        let (min, max) = source.bounds();
        let values = if source.signed {
            [min, min + 1, 0, 1, max / 2, max - 1, max]
        } else {
            let midpoint = 1i128 << (source.bits - 1);
            [0, 1, 2, midpoint, midpoint + 1, max - 1, max]
        };
        let unique: std::collections::HashSet<_> = values.iter().collect();
        assert_eq!(unique.len(), values.len());
        for value in values {
            for target in types() {
                let t = target.name();
                writeln!(
                    program,
                    "assert(cast_{t}({}) == {});",
                    source.literal(value),
                    target.literal(target.cast(value))
                )
                .unwrap();
            }
        }
        program.push_str("42\n}");
        run_modes(&f, &program);
    }
}

#[test]
fn dynamic_division_remainder_and_shifts_match_reference() {
    let f = fixture("numeric-operators");
    for ty in types() {
        let name = ty.name();
        let mut program = format!(
            "fn div(x: {name}, y: {name}) -> {name} {{ x / y }}\n\
             fn rem(x: {name}, y: {name}) -> {name} {{ x % y }}\n\
             fn shl(x: {name}, n: u32) -> {name} {{ x << n }}\n\
             fn shr(x: {name}, n: u32) -> {name} {{ x >> n }}\n\
             fn main() -> i32 {{\n"
        );
        let (min, max) = ty.bounds();
        for x in [min, min + 1, 0, 1, max] {
            for y in [min, -1, 1, 2, max] {
                if y < min || y > max || y == 0 {
                    continue;
                }
                let a = ty.literal(x);
                let b = ty.literal(y);
                if !(x == min && y == -1) {
                    writeln!(program, "assert(div({a}, {b}) == {});", ty.literal(x / y)).unwrap();
                }
                writeln!(program, "assert(rem({a}, {b}) == {});", ty.literal(x % y)).unwrap();
            }
            for count in [0, 1, ty.bits - 1] {
                let a = ty.literal(x);
                writeln!(
                    program,
                    "assert(shl({a}, {count}u32) == {});",
                    ty.literal(ty.cast(x << count))
                )
                .unwrap();
                writeln!(
                    program,
                    "assert(shr({a}, {count}u32) == {});",
                    ty.literal(x >> count)
                )
                .unwrap();
            }
        }
        program.push_str("42\n}");
        run_modes(&f, &program);
    }
}

#[test]
fn static_errors_and_dynamic_traps_cover_all_integer_widths() {
    let f = fixture("numeric-failures");
    for ty in types() {
        let name = ty.name();
        let (_, max) = ty.bounds();
        for (expression, code, reason) in [
            (
                format!("{} + 1{name}", ty.literal(max)),
                "LE001",
                "integer overflow in addition",
            ),
            (format!("1{name} / 0{name}"), "LE002", "division by zero"),
            (format!("1{name} % 0{name}"), "LE002", "division by zero"),
            (
                format!("1{name} << {}u32", ty.bits),
                "LE003",
                "shift count must be less",
            ),
        ] {
            f.write(
                "src/app.mb",
                format!("fn main() -> i32 {{ ({expression}) as i32 }}"),
            );
            let check = f.run(&["check"]);
            assert!(!check.status.success(), "{expression}: {check:?}");
            assert!(
                String::from_utf8_lossy(&check.stderr).contains(&format!("error[{code}]")),
                "{check:?}"
            );
            let static_reason = match code {
                "LE001" => "integer overflow in statically known expression".to_owned(),
                "LE002" => {
                    "division or remainder by zero in statically known expression".to_owned()
                }
                _ => format!("{name} shift count must be less than {}", ty.bits),
            };
            assert!(
                String::from_utf8_lossy(&check.stderr).contains(&static_reason),
                "{check:?}"
            );
            let operator = if expression.contains("<<") {
                "x << y"
            } else if expression.contains('%') {
                "x % (y as TYPE)"
            } else if expression.contains('/') {
                "x / (y as TYPE)"
            } else {
                "x + (y as TYPE)"
            };
            let operator = operator.replace("TYPE", &name);
            let lhs = if reason == "integer overflow in addition" {
                max
            } else {
                1
            };
            let rhs = if reason == "shift count must be less" {
                format!("{}u32", ty.bits)
            } else if reason == "integer overflow in addition" {
                "1u32".to_owned()
            } else {
                "0u32".to_owned()
            };
            let source = format!("fn op(x: {name}, y: u32) -> {name} {{ {operator} }} fn main() -> i32 {{ op({}, {rhs}) as i32 }}", ty.literal(lhs));
            f.write("src/app.mb", source);
            let run = f.run(&["run"]);
            assert!(!run.status.success(), "{run:?}");
            let stderr = String::from_utf8_lossy(&run.stderr);
            let runtime_reason = if expression.contains('%') {
                "remainder by zero"
            } else {
                reason
            };
            assert!(
                stderr.contains("error[RE007]") && stderr.contains(runtime_reason),
                "{stderr}"
            );
        }
    }
}
