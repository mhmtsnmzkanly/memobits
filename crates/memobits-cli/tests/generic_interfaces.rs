#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn concrete_and_forwarded_interface_selection() {
    let f = app_fixture("convert", "convert");
    assert_eq!(
        f.result(
            r#"
interface Convert<T> { fn convert(borrow self) -> T; }
type Reading { n: i32 } extend {
    fn Convert<i32>::convert(borrow self) -> i32 => self.n;
    fn Convert<f32>::convert(borrow self) -> f32 => (self.n as f32) + 0.5f32;
}
fn as_number<S, T>(s: S) -> T where S: Convert<T> { s.Convert<T>::convert() }
fn forward<S>(s: S) -> i32 where S: Convert<i32> { as_number<S, i32>(s) }
fn main() -> i32 {
    let a := Reading { n: 42 };
    assert(a.Convert<f32>::convert() == 42.5f32);
    assert(a.convert() of Convert<i32> == 42);
    assert(as_number<Reading, f32>(Reading { n: 2 }) == 2.5f32);
    forward(a)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn explicit_application_and_nominal_bounds() {
    let f = app_fixture("convert-bound", "convert");
    assert_eq!(
        f.result(
            r#"
interface Transform<Input, Output> { fn transform(borrow self, n: Input) -> Output; }
type Twice {}
extend Twice of Transform<i32,i32> { fn transform(borrow self, n: i32) -> i32 { n * 2 } }
type Pipeline<S,T> where S: Transform<T,T> { stage:S, value:T }
fn main() -> i32 {
    let p := Pipeline<Twice,i32> { stage: Twice {}, value:21 };
    let s := p.stage.borrow();
    s.Transform<i32,i32>::transform(p.value)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn generic_interface_errors() {
    let f = app_fixture("convert-reject", "convert");
    f.rejects("interface I<T> { fn f(self) -> T; } type S {} extend S { fn I<i32>::f(self) -> bool { true } } fn main() -> i32 { 42 }","ME005","does not match interface");
    f.rejects(
        "interface I<T> {} type S {} extend S of I {} fn main() -> i32 { 42 }",
        "ME005",
        "expects 1 type argument",
    );
    f.rejects("interface I<T> { fn f(self) -> T; } type S {} extend S { fn I<i32>::f(self) -> i32 { 42 } } fn main() -> i32 { let s := S {}; s.I<bool>::f(); 42 }","TE007","no visible extension");
    f.rejects("interface I<T> {} type S {} extend S of I<i32> {} fn read<T>(s:T) -> i32 where T:I<bool> { 42 } fn main() -> i32 { read(S {}) }","TE007","no visible implementation");
}

#[test]
fn constants_and_associated_types_select_the_specialization() {
    let f = app_fixture("convert-select", "convert");
    assert_eq!(
        f.result(
            r#"
interface Data<T> { type Item; const First: T; fn read(borrow self) -> Item; }
type Source {}
extend Source {
    type Data<i32>::Item = i32;
    const Data<i32>::First: i32 = 40;
    fn Data<i32>::read(borrow self) -> i32 { 2 }
    type Data<bool>::Item = bool;
    const Data<bool>::First: bool = true;
    fn Data<bool>::read(borrow self) -> bool { false }
}
fn get<S>(s: S) -> S::Data<i32>::Item where S: Data<i32> + Data<bool> { s.Data<i32>::read() }
fn first<S, T>() -> T where S: Data<T> { S::Data<T>::First }
fn main() -> i32 {
    assert(Source::Data<bool>::First);
    assert(first<Source,bool>());
    assert(match 40 { Source::Data<i32>::First => true, _ => false });
    first<Source,i32>() + get(Source {})
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn imported_interface_and_method_parameters() {
    let f = app_fixture("convert-alias", "convert");
    f.write(
        "src/api.mb",
        "type T {} pub interface Take<T> { fn take<U>(borrow self, x: T, y: U) -> T; }",
    );
    assert_eq!(f.result("use api::Take as Accept; type S {} extend S { fn Accept<i32>::take<V>(borrow self, x:i32, y:V) -> i32 { x } } fn main() -> i32 { let s := S {}; s.Accept<i32>::take<bool>(42,true) }"),"Result: i32(42)");
}

#[test]
fn dependent_bound_is_order_independent() {
    let f = app_fixture("convert-dependent", "convert");
    assert_eq!(
        f.result(
            r#"
interface Origin { type Output; }
interface Read<T> { fn read(borrow self) -> T; }
type A {}
type B {}
extend A of Origin { type Output = i32; }
extend B of Read<i32> { fn read(borrow self) -> i32 { 42 } }
fn get<X,Y>(x: X, y: Y) -> X::Output where Y: Read<X::Output>, X: Origin { y.Read<X::Output>::read() }
fn main() -> i32 { get(A {}, B {}) }
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn nominal_arguments_are_distinct_across_modules() {
    let f = app_fixture("convert-nominal", "convert");
    f.write("src/left.mb", "pub type Value {}");
    f.write("src/right.mb", "pub type Value {}");
    assert_eq!(
        f.result(
            r#"
use left::Value as L;
use right::Value as R;
interface Weight<T> { fn weight(borrow self, value:T) -> i32; }
type Meter {}
extend Meter {
    fn Weight<L>::weight(borrow self, value:L) -> i32 { 40 }
    fn Weight<R>::weight(borrow self, value:R) -> i32 { 2 }
}
fn main() -> i32 { let m := Meter {}; m.Weight<L>::weight(L {}) + m.Weight<R>::weight(R {}) }
"#
        ),
        "Result: i32(42)"
    );
    f.rejects("interface I<T> {} type Wrap<T> { x:T } type S {} extend S of I<Wrap> {} fn main() -> i32 { 42 }","TE002","requires 1 generic arguments");
}

#[test]
fn projections_resolve_aliases_in_the_declaring_module() {
    let f = app_fixture("convert-projection", "convert");
    f.write(
        "src/api.mb",
        "pub interface Read<T> { type Item; fn get_item(borrow self) -> Item; }",
    );
    f.write("src/util.mb","use api::Read as R; pub fn fetch<S>(s:S) -> S::R<i32>::Item where S: R<i32> { s.R<i32>::get_item() }");
    assert_eq!(f.result("use api::Read; use util::fetch; type S {} extend S of Read<i32> { type Item = i32; fn get_item(borrow self) -> i32 { 42 } } fn main() -> i32 { fetch(S {}) }"),"Result: i32(42)");
}
