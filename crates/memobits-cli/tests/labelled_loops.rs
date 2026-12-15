#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn targeted_breaks_and_continues_unwind_only_exited_scopes() {
    let f = app_fixture("memobits-labels", "labels");
    f.write(
        "project.toml",
        "[package]\nname='labels'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n",
    );
    assert_eq!(
        f.result(
            r#"
fn main() -> i32 {
    let keep := "keep".concat("");
    var visits := 0;
    loop outer: i in 0..4096 {
        let a := "outer".concat("");
        loop {
            let b := "inner".concat("");
            assert(a.len() + b.len() == 10);
            visits += 1;
            match i { 4095 => break outer, _ => continue outer }
        }
        assert(false);
    }
    assert(keep.len() == 4);
    assert(visits == 4096);
    var values: List<i32> = [1,2,3];
    let text := "ab";
    loop row: item in values {
        loop ch in text {
            if item == 2 { break row; }
            continue row;
        }
    }
    values.push(4);
    assert(values.len() == 4);
    42
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn labelled_flow_distinguishes_inner_exits_from_outer_exits() {
    let f = app_fixture("memobits-label-flow", "flow");
    assert_eq!(
        f.result(
            r#"
fn main() -> i32 {
    var outer := 0;
    loop outer: if outer < 3 {
        outer += 1;
        loop { if outer < 3 { continue outer; } break; }
        outer += 39;
    }
    loop outer: {
        loop i in 0..2 { if i == 1 { break outer; } }
    }
    outer
}
"#
        ),
        "Result: i32(42)"
    );
    f.rejects(
        "fn main() -> i32 { loop out: { loop { break out; } } }",
        "TE002",
        "",
    );
}

#[test]
fn diverging_range_bounds_can_exit_an_outer_loop() {
    let f = app_fixture("memobits-diverging-bounds", "bounds");
    assert_eq!(f.result("fn main() -> i32 { var n := 0; loop outer: { loop i in { n += 1; 0 }..{ break outer; } { n += 2; } } n }"), "Result: i32(1)");
    for range in ["{ break outer; 0 }..1", "0..{ break outer; 1 }"] {
        let source = format!(
            "fn main() -> i32 {{ loop outer: {{ loop i in {range} {{ assert(false); }} }} 42 }}"
        );
        assert_eq!(f.result(&source), "Result: i32(42)");
    }
}

#[test]
fn jumping_across_iteration_finishes_loans_before_owners() {
    let f = app_fixture("memobits-label-loans", "loans");
    f.write(
        "project.toml",
        "[package]\nname='loans'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n",
    );
    assert_eq!(
        f.result(
            r#"
fn main() -> i32 {
    var visits := 0;
    loop outer: i in 0..4096 {
        let one := "one".concat(""), two := "two".concat("");
        let items: List<string> = [one, two];
        loop item in items {
            assert(item.len() == 3);
            visits += 1;
            if i == 4095 { break outer; }
            continue outer;
        }
    }
    assert(visits == 4096);
    42
}
"#
        ),
        "Result: i32(42)"
    );
    f.rejects("fn main() { loop outer: { var items: List<i32> = [1]; loop x in items { items.push(2); break outer; } break; } }", "BE005", "");
}
