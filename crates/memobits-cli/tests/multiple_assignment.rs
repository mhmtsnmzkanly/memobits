#[path = "common/app.rs"]
mod app_support;
mod common;

use app_support::app_fixture;

#[test]
fn multiple_assignment_stages_values_before_writing_disjoint_places() {
    let f = app_fixture("memobits-multiple", "multiple");
    assert_eq!(
        f.result(
            r#"
type Pair { left: i32, right: i32 }
fn step(n: share i32) -> i32 { n += 1; n }
fn exchange(a: share i32, b: share i32) { a, b = b.copy(), a.copy(); }
fn main() -> i32 {
    var n := 0, a := 11, b := 22;
    a, b, n = step(n.share()), step(n.share()), a + b;
    assert(a == 1 && b == 2 && n == 33);
    exchange(a.share(), b.share());
    assert(a == 2 && b == 1);
    var t: (x: i32, y: i32) = (1, 2);
    t.x, t.1 = 3, 4;
    assert(t.0 == 3 && t.y == 4);
    var p := Pair { left: 3, right: 4 };
    p.left, p.right = p.right, p.left;
    assert(p.left == 4 && p.right == 3);
    var rows: array<Pair, 2> = [Pair { left: 1, right: 2 }, Pair { left: 3, right: 4 }];
    var index := 0;
    rows[index].left, rows[index].right = 3, 4;
    assert(rows[0].left == 3 && rows[0].right == 4);
    var numbers: array<u32, 2> = [2, 3];
    numbers[0], numbers[1] = numbers[1], 42;
    assert(numbers[0] == 3);
    var i := 0;
    i, numbers[i] = 1, 4;
    assert(numbers[0] == 4);
    numbers[1] as i32
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn multiple_assignment_moves_owners_and_cleans_up_on_early_return() {
    let f = app_fixture("memobits-multiple-owners", "owners");
    f.write(
        "project.toml",
        "[package]\nname='owners'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n",
    );
    assert_eq!(
        f.result(
            r#"
fn stop(n: share i32) -> i32 {
    var s := "old".concat("");
    s, n = "new".concat(""), if n == 0 { return 42; } else { 1 };
    0
}
fn main() -> i32 {
    var a := "one".concat(""), b := "two".concat("");
    var x: List<i32> = [1], y: List<i32> = [2];
    loop j in 0..101 {
        a, b = b, a;
        x, y = y, x;
    }
    assert(a.starts_with("two") && b.starts_with("one"));
    assert(x[0] == 2 && y[0] == 1);
    var n := 0;
    loop j in 0..4096 { assert(stop(n.share()) == 42); }
    let result := stop(n.share());
    assert(n == 0);
    result
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn multiple_assignment_rejects_overlap_and_invalid_moves() {
    let f = app_fixture("memobits-multiple-errors", "errors");
    for (body, code) in [
        ("var a := 1; a, a = 1, 2;", "TE006"),
        ("let l: List<i32> = [1]; var t: List<List<i32>> = [l]; var r := t.share(); var h := r[0].share(); h[0], t[0][0] = 3, 4;", "TE006"),
        ("var a := \"a\".concat(\"\"), b := \"b\".concat(\"\"); let r := a.borrow(); a,b = b,a; assert(r.len() == 1);", "BE005"),
        ("var t: array<array<i32, 2>, 1> = [[1, 2]]; var r := t.share(); var h := r[0].share(); h[0], t[0][0] = 3, 4;", "TE006"),
        (
            "var t: (x: i32, y: i32) = (1, 2); t.x, t.0 = 3, 4;",
            "TE006",
        ),
        ("var t := (1, 2); t.0, t.00 = 3, 4;", "TE006"),
        ("var t := 1; var h := t.share(); h, t = 3, 4;", "TE006"),
        (
            "var t := 1; var h := t.share(); var hh := h.share(); hh, h = 3, 4;",
            "TE006",
        ),
        (
            "var a: array<i32, 2> = [1, 2]; a, a[0] = [3, 4], 1;",
            "TE006",
        ),
        (
            "var a: array<i32, 2> = [1, 2]; let i := 1; a[i], a[0] = 1, 2;",
            "TE006",
        ),
        ("var a := 1, b := 2; a, b = 3, true;", "TE002"),
        ("let a := 1; var b := 2; a, b = b, a;", "TE004"),
        (
            "var a := \"one\".concat(\"\"), b := \"two\".concat(\"\"); a, b = a, a;",
            "BE001",
        ),
    ] {
        f.rejects(&format!("fn main() {{ {body} }}"), code, "");
    }
}

#[test]
fn multiple_assignment_reinitializes_moved_owned_parameters() {
    let f = app_fixture("memobits-multiple-parameter", "parameters");
    assert_eq!(
        f.result(
            r#"
type Note { text: string }
fn rotate(var a: Note, var b: Note) -> i32 {
    a, b = b, a;
    assert(a.text.len() == 2);
    assert(b.text.len() == 1);
    a, b = Note { text: "fresh".concat("") }, Note { text: "new".concat("") };
    assert(a.text.len() == 5);
    assert(b.text.len() == 3);
    42
}
fn main() -> i32 {
    rotate(Note { text: "a".concat("") }, Note { text: "bb".concat("") })
}
"#
        ),
        "Result: i32(42)"
    );
}
