#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn indexed_callback_updates_shared_owner() {
    let f = app_fixture("indexed-callback-updates-shared-owner", "callbacks");
    assert_eq!(f.result(r#"
type Ctx { pub msg: string }
type Hook = fn(share Ctx);
fn hook(ctx: share Ctx) { ctx.msg = "up".concat("dated"); }
fn run(hooks: borrow List<Hook>, ctx: share Ctx) { hooks[0](ctx); }
fn main() -> i32 { let hooks: List<Hook> = [hook]; var c := Ctx { msg: "" }; run(hooks.borrow(), c.share()); assert(c.msg.len() == 7); 42 }
"#), "Result: i32(42)");
}

#[test]
fn forwarded_capture_replaces_heap_field() {
    let f = app_fixture("forwarded-capture-replaces-heap-field", "callbacks");
    assert_eq!(
        f.result(
            r#"
type App { pub title: string }
fn run_mut(f: share fn()) { f(); }
extend App {
 fn mutate(share self) { self.title = "up".concat("dated"); }
 fn handle(share self) { run_mut(fn() { self.mutate(); }); }
}
fn main() -> i32 { var a := App { title: "" }; a.handle(); assert(a.title.len() == 7); 42 }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn borrow_indexed_callback_in_place() {
    let f = app_fixture("borrow-indexed-callback-in-place", "callbacks");
    assert_eq!(f.result(r#"
type Ctx { pub msg: string }
type Hook = fn(share Ctx);
fn hook(ctx: share Ctx) { ctx.msg = "up".concat("dated"); }
fn apply(f: borrow Hook, ctx: share Ctx) { f(ctx); }
fn run(hooks: borrow List<Hook>, ctx: share Ctx) { apply(hooks[0], ctx); }
fn main() -> i32 { let hooks: List<Hook> = [hook]; var c := Ctx { msg: "" }; run(hooks.borrow(), c.share()); assert(c.msg.len() == 7); 42 }
"#), "Result: i32(42)");
}

#[test]
fn callback_does_not_make_a_borrow_writable() {
    app_fixture("callback-negative","callbacks").rejects(
        "type Ctx { msg: string } fn run(ctx: borrow Ctx) { ctx.msg = \"new\"; } fn main() -> i32 { 0 }",
        "TE004", "borrow");
}

#[test]
fn callback_index_is_evaluated_once() {
    let f = app_fixture("callback-index-is-evaluated-once", "callbacks");
    assert_eq!(f.result(r#"
type Ctx { pub msg: string }
type Hook = fn(share Ctx);
fn next(i: share u32) -> u32 { i++; 0 }
fn apply(f: borrow Hook, ctx: share Ctx) { f(ctx); }
fn run(hooks: borrow List<Hook>, ctx: share Ctx) { var i := 0u32; apply(hooks[next(i.share())], ctx); hooks[next(i.share())](ctx); assert(i == 2); }
fn main() -> i32 { let msg := "up".concat("dated"); let hook: Hook = fn(ctx: share Ctx) { ctx.msg = msg.concat("!"); }; let hooks: List<Hook> = [hook]; var c := Ctx { msg: "" }; run(hooks.borrow(), c.share()); assert(c.msg.len() == 8); 42 }
"#), "Result: i32(42)");
}
