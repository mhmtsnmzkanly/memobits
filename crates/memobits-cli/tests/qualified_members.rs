#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn inline_interleaved_members_and_both_selection_forms() {
    let f = app_fixture("qualified-groups", "cart");
    assert_eq!(
        f.result(
            r#"
interface Net { type Amount; fn total(borrow self) -> Amount; fn fee(borrow self) -> i32; }
interface Gross { fn total(borrow self) -> i32; }
interface Echo { fn echo<T>(borrow self, x: T) -> T; }
type Cart { amount: i32 } extend {
    type Net::Amount = i32;
    fn Net::total(borrow self) -> i32 { self.amount }
    fn Gross::total(borrow self) -> i32 { self.amount + self.Net::fee() }
    fn twice(borrow self) -> i32 => self.amount * 2;
    fn Net::fee(borrow self) -> i32 { 2 }
    fn Echo::echo<T>(borrow self, x: T) -> T { x }
}
fn read<T>(c: T) -> i32 where T: Net + Gross { c.Gross::total() }
fn main() -> i32 {
    let c := Cart { amount: 40 };
    assert(c.Net::total() == 40);
    assert(c.Gross::total() == c.total() of Gross);
    assert(c.Echo::echo<i32>(10) == 10);
    assert(c.twice() == 80);
    read(c)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn explicit_public_group_and_qualified_module_path() {
    let f = app_fixture("qualified-public", "cart");
    f.write("src/model.mb","pub interface Price { fn cost(borrow self) -> i32; } pub type Cart { pub amount:i32 } extend Cart { pub fn Price::cost(borrow self) -> i32 { self.amount } }");
    assert_eq!(f.result("use model; use model::Cart; fn main() -> i32 { let c := Cart { amount:42 }; c.model::Price::cost() }"),"Result: i32(42)");
}

#[test]
fn qualified_construct_and_ordinary_implementation() {
    let f = app_fixture("qualified-construct", "cart");
    assert_eq!(
        f.result(
            r#"
use core::ops::Construct;
interface Read { fn read(borrow self) -> i32; }
type Cart { value:i32 }
extend Cart { fn Construct::construct() -> Self { Self { value:42 } } }
extend Cart of Read { fn read(borrow self) -> i32 { self.value } }
fn make<T>() -> T where T: Construct { T() }
fn main() -> i32 { let c := make<Cart>(); c.Read::read() }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn qualified_groups_keep_conformance_diagnostics() {
    let f = app_fixture("qualified-errors", "cart");
    f.rejects("interface I { fn f(self); fn g(self); } type P {} extend P { fn I::f(self) {} } fn main() -> i32 { 42 }","ME005","missing interface method 'g'");
    f.rejects("interface I { fn f(self); } type P {} extend P { fn I::f(borrow self) {} } fn main() -> i32 { 42 }","ME005","does not match interface");
    f.rejects("interface I { fn f(self); } type P {} extend P of I { fn I::f(self) {} } fn main() -> i32 { 42 }","SE002","qualified members");
    f.rejects("interface I { fn f(self); } type P {} fn main() -> i32 { let p := P {}; p.I::f() of I; 42 }","SE002","only one interface");
    f.rejects("interface I { fn f(self); } type P {} fn main() -> i32 { let p := P {}; let x := p.I::f; 42 }","SE002","requires a call");
}
