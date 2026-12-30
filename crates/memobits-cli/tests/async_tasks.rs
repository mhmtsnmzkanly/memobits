//! A poll returns to the host with no retained stack or external loans.
mod common;
use common::Fixture;

fn fixture() -> Fixture {
    let f = Fixture::new("async-task");
    f.write("project.toml", "[package]\nname='task'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nfixed_heap_pages=1\n");
    f
}

#[test]
fn poll_cancel_and_stale_replies_on_one_page() {
    let f = fixture();
    f.write(
        "src/main.mb",
        include_str!("../../../benchmarks/async-task/src/main.mb"),
    );
    check_engines(&f);
}

#[test]
fn eager_calls_and_compound_reads_precede_suspension() {
    let f = fixture();
    f.write("src/main.mb", include_str!("fixtures/async_order.mb"));
    check_engines(&f);
}

fn check_engines(f: &Fixture) {
    let check = |args: &[&str]| {
        let run = f.run(args);
        assert!(run.status.success() && run.stderr.is_empty(), "{run:?}");
        assert_eq!(run.stdout, b"Result: Ok(i32(42))\n");
    };
    check(&["run"]);
    let build = f.run(&["build", "--core", "--output", "task.wasm"]);
    assert!(build.status.success(), "{build:?}");
    check(&["run", "task.wasm"]);
    if cfg!(feature = "wasmtime") {
        check(&["run", "--engine", "wasmtime", "task.wasm"]);
        let build = f.run(&["build", "--output", "component.wasm"]);
        assert!(build.status.success(), "{build:?}");
        check(&["run", "component.wasm"]);
    }
}

#[test]
fn invalid_tasks_do_not_escape_ownership_checks() {
    let f = fixture();
    for (source, code) in [
        (r#"async fn bad() -> string { let n := await 1u32; "{self}" } fn main() {}"#, "SE002"),
        (r#"async fn bad() -> string { if true { return await 1u32; } "{__taskHidden}" } fn main() {}"#, "SE002"),
        (r#"async fn bad() -> u32 { side() + (await 1u32) } fn side()->string { "s" } fn main() {}"#, "SE002"),
        ("async fn bad() -> u32 { side(1u32) + (await 1u32) } fn side<T>(x:T)->u32 { 1u32 } fn main() {}", "SE002"),
        ("async fn bad(side:u32) -> u32 { side() + (await 1u32) } fn side()->u32 { 1u32 } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { let side: u32 = 4; side() + (await 1u32) } fn side()->u32 { 1u32 } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { swap(0u32, 1u32) + (await 1u32) } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { let swap: u32 = 0; swap(0u32, 1u32) + (await 1u32) } fn swap(a:u32,b:u32)->u32 { a+b } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { unknown() + (await 1u32) } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { side() + (await 1u32) } fn side()->u32 { 1u32 } fn side()->u32 { 2u32 } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { side() + (await 1u32) } fn side()->u32 { 1u32 } use other::{value as side}; fn main() {}", "SE002"),
        ("async fn bad() -> u32 { side() + (await 1u32) } fn side()->Alias { 1u32 } type Alias = u32; fn main() {}", "SE002"),
        ("type Count = u32; async fn bad() -> u32 { var n: Count = 1; n += (await 2u32); n } fn main() {}", "SE002"),
        ("type Maybe = u32?; async fn bad() -> u32 { var n: Maybe = None; n ??= (await 2u32); 1u32 } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { var xs: List<u32> = []; xs.push((await 1u32)); 0u32 } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { let x := await 1u32; { return badStep::Pending(2u32, x); 0u32 } } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { let x := await 1u32; if ({ return badStep::Closed; true }) { return x; } 0u32 } fn main() {}", "SE002"),
        ("async fn bad(n:u32) -> u32 { let n := await 1u32; return n; } fn main() {}", "SE002"),
        ("async fn bad() -> bool using(u32,bool) { false && (await 1u32) } fn main() {}", "SE002"),
        ("async fn bad(a:List<string>) -> u32 { loop v in a { return await 1u32; } 0u32 } fn main() {}", "SE002"),
        ("async fn bad() -> u32 { return await task other(); } fn main() {}", "SE002"),
        ("async fn bad(n:u32) -> u32 { return await task bad(true); } fn main() {}", "TE"),
        ("async fn bad(a:List<u32>) -> u32 { loop v in a { a.push(v); return await v; } 0u32 } fn main() {}", "TE017"),
        ("async fn a() -> u32 { if await 1u32 { return 1u32; } 0u32 } fn main() {}", "TE"),
        ("async fn a() -> bool { return await 1u32; } fn main() {}", "TE"),
        ("async fn read() -> u32 { loop { let n := await 1u32; n += 1; break; } 0u32 } fn main() {}", "TE"),
        ("async fn read() -> u32 { loop { let n := await 1u32; break; } n } fn main() {}", "NE"),
        ("async fn read() -> u32 { loop { let n := await 1u32; break; } 0u32 } fn main() { var t := read(); t.cancel(); t.poll(None); }", "BE001"),
        ("async fn load() -> u32 using(string, u32) { let x := await true; x } fn main() { var t := load(); t.poll(None); }", "TE"),
        (r#"async fn load() -> u32 using(string, u32) { let x := await "q"; x } fn main() { var t := load(); t.poll(Some((1, "bad"))); }"#,"TE"),
        ("async fn load() -> u32 using(string, u32) { let x: u32 = await task load(); x } fn main() {}", "SE002"),
        ("async fn load(a: borrow string) -> u32 { let x := await 1u32; x } fn main() {}", "SE002"),
        ("async fn load(a: share List<i32>) -> u32 { let x := await 1u32; x } fn main() {}", "SE002"),
        ("async fn load() -> u32 { let x := await true; x } fn main() { var t := load(); t.poll(None); }", "TE"),
        ("async fn load() -> u32 { let x := await 1u32; x } fn main() { var t := load(); t.cancel(); t.poll(None); }","BE001"),
        ("async fn load() -> u32 { let x := await 1u32; x } fn main() { var t := load(); let b := t.borrow(); t.poll(None); use_task(b); } fn use_task(t: borrow loadTask) {}", "BE005"),
    ] {
        f.write("src/main.mb",source);
        let out=f.run(&["check"]);
        assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains(code),"{source} {out:?}");
    }
}

#[test]
fn stale_child_ticket_after_tail_transfer_and_redelegation() {
    let f = fixture();
    f.write("src/main.mb", include_str!("fixtures/async_rotate.mb"));
    check_engines(&f);
}
