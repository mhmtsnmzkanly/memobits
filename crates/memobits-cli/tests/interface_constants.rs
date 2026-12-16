#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn qualified_structural_constants_and_bound_selection() {
    let f = app_fixture("interface-constants", "bounded");
    assert_eq!(
        f.result(
            r#"
interface Bounded { const Min: Self; const Step: i32; }
interface Other { const Step: i32; }
type Score { n: i32 } extend {
    const Bounded::Min := Self { n: 40 };
    const Bounded::Step: i32 = 2;
}
extend Score of Other { const Step: i32 = 12; }
const STEP: i32 = Score::Bounded::Step;
fn first<T>() -> T where T: Bounded { T::Bounded::Min }
fn step<T>() -> i32 where T: Bounded + Other { T::Other::Step - T::Bounded::Step }
fn main() -> i32 {
    assert(STEP == 2);
    assert(Score::Other::Step == 12);
    assert(step<Score>() == 10);
    let n := first<Score>();
    assert(match n { Score::Bounded::Min => true, _ => false });
    let m := Score::Bounded::Min;
    m.n + STEP
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn interface_constants_across_modules() {
    let f = app_fixture("interface-constants-import", "bounded");
    f.write("src/model.mb","pub interface Initial { const Start: Self; } pub type Score { pub value: i32 } extend Score { pub const Initial::Start: Self = Self { value:42 }; }");
    assert_eq!(f.result("use model; use model::{Initial, Score}; fn start<T>() -> T where T: Initial { T::Initial::Start } fn main() -> i32 { let s := start<Score>(); let other := Score::Initial::Start; assert(other.value == s.value); s.value }"),"Result: i32(42)");
}

#[test]
fn interface_constant_conformance() {
    let f = app_fixture("interface-constants-errors", "bounded");
    f.rejects(
        "interface A { const K: i32; } type T {} extend T of A {} fn main() -> i32 { 42 }",
        "ME005",
        "missing interface constant",
    );
    f.rejects("interface A { const K: i32; } type T {} extend T { const A::K: bool = true; } fn main() -> i32 { 42 }","ME005","does not match interface");
    f.rejects("interface A { const K: i32; } type T {} extend T of A { fn K(self) -> i32 { 42 } } fn main() -> i32 { 42 }","ME005","does not match interface");
    f.rejects("interface A { const K: i32; } type T {} extend T { const A::K: i32 = 42; } fn read<U>() -> i32 { U::A::K } fn main() -> i32 { read<T>() }","TE007","no bound");
}

#[test]
fn different_import_aliases_select_the_same_interface() {
    let f = app_fixture("bounded-alias", "bounded");
    f.write("src/api.mb", "pub interface Limits { const K: i32; }");
    f.write("src/model.mb","use api::Limits as L; pub type P {} extend P of L { pub const K:i32 = 42; } fn local() -> i32 { P::L::K }");
    assert_eq!(f.result("use api::Limits as Range; use model; use model::P; fn read<T>() -> i32 where T: Range { T::Range::K } fn main() -> i32 { assert(read<P>() == 42); P::Range::K }"),"Result: i32(42)");
}

#[test]
fn private_interface_constants_are_inactive_outside_their_module() {
    let f = app_fixture("bounded-private", "bounded");
    f.write("src/model.mb","pub interface Limits { const K: i32; } pub type P {} extend P of Limits { const K:i32 = 42; }");
    f.rejects(
        "use model::P; use model::Limits; fn main() -> i32 { P::Limits::K }",
        "ME007",
        "private",
    );
    f.rejects("use model; use model::{P,Limits}; fn read<T>() -> i32 where T: Limits { T::Limits::K } fn main() -> i32 { read<P>() }","TE007","no visible implementation");
}
