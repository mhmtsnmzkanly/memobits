pub const DECLARATIONS: &str = "type Choice [Left(i32), Right(i32)]\nfn id(x: i32) -> i32 { x }\n";

pub fn case(seed: i32) -> (String, i32) {
    let a = seed % 7 + 1;
    let b = seed % 5 + 2;
    match seed % 4 {
        0 => (
            format!(
                r#"
    let pair := (Box({a}), {b});
    let (owner, factor) := pair;
    let n := unbox(owner);
    let choice := Choice::Left(n);
    let value := match choice {{ Choice::Left(x) => x * factor, Choice::Right(x) => x * x }};
    let get := fn() -> i32 {{ id(n) }};
    value + get()
"#
            ),
            a * b + a,
        ),
        1 => (
            format!(
                r#"
    let owner := Box(Box(Choice::Right({b})));
    let n := match owner.borrow() {{ Choice::Left(x) => x, Choice::Right(x) => x }};
    n + {a}
"#
            ),
            b + a,
        ),
        2 => (
            format!(
                r#"
    var values: List<i32> = [{a}, {b}];
    let n := values.pop() ?? 0;
    if n > {a} {{ return n - {a}; }}
    {a} - n
"#
            ),
            (b - a).abs(),
        ),
        _ => (
            format!(
                r#"
    let choice := Choice::Left({a});
    match choice {{ Choice::Left(x) if x > {b} => x + {b}, Choice::Left(x) => x - {b}, Choice::Right(x) => x }}
"#
            ),
            if a > b { a + b } else { a - b },
        ),
    }
}
