#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn typed_and_shorthand_constants_match_structurally() {
    let f = app_fixture("associated-values", "palette");
    assert_eq!(
        f.result(
            r#"
type Color [Red, Green, Blue, Custom(u32)] extend {
    const Cyan: Self = Self::Custom(0x00FFFF);
    const White := Color::Custom(0xFFFFFF);
    const Stop := Self::Red;
    const Mask: u32 = u32::MAX;
}
type Pixel { x: i32, tint: Color }
extend Pixel {
    const First := Self { tint: Color::Cyan, x: 2 };
    const Origin: Self = Pixel { x: 0, tint: Color::White };
}
const LIMIT: u32 = Color::Mask;
fn code(c: Color) -> i32 {
    match c { Color::Cyan => 40, Color::Stop => 1, Color::Custom(_) => 2, _ => 0 }
}
fn main() -> i32 {
    assert(LIMIT == u32::MAX);
    assert(code(Color::Stop) == 1);
    assert(code(Color::White) == 2);
    var p := Pixel::First;
    p.x = 3;
    assert(match p { Pixel::First => false, _ => true });
    assert(match Pixel::First { Pixel::First => true, _ => false });
    assert(match Pixel::Origin { Pixel::First => false, _ => true });
    code(Color::Cyan) + code(Color::White)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn constants_follow_imports_and_visibility() {
    let f = app_fixture("associated-import", "palette");
    f.write("src/model.mb", "pub type Shade [Other, Code(i32)] extend Shade { pub const Bright := Self::Code(42); const Dark := Self::Code(0); }");
    assert_eq!(f.result("use model::Shade as Tone; fn main() -> i32 { match Tone::Bright { Tone::Bright => 42, _ => 0 } }"),"Result: i32(42)");
    f.rejects(
        "use model::Shade; fn main() -> i32 { let c := Shade::Dark; 42 }",
        "ME007",
        "private",
    );
}

#[test]
fn associated_constant_errors_are_checked_before_use() {
    let f = app_fixture("associated-errors", "palette");
    f.rejects(
        "type T [A] extend T { const A := Self::A; } fn main() -> i32 { 42 }",
        "SE002",
        "conflicts",
    );
    f.rejects(
        "type T [A] extend T { const B := Self::C; const C := Self::B; } fn main() -> i32 { 42 }",
        "LE004",
        "constant cycle",
    );
    f.rejects(
        "type T [A(u8)] extend T { const B := Self::A(true); } fn main() -> i32 { 42 }",
        "TE002",
        "expected u8",
    );
    f.rejects(
        "type T [A(u8)] extend T { const B := Self::A(256); } fn main() -> i32 { 42 }",
        "TE008",
        "u8",
    );
    f.rejects("type T [A] extend T { const B := make(); } fn make() -> T { T::A } fn main() -> i32 { 42 }","LE005","call");
}

#[test]
fn constant_owner_and_expansion_limits() {
    let f = app_fixture("associated-limits", "palette");
    assert_eq!(f.result("type Shade [Code(i32)] extend Shade { const Bright := Self::Code(42); } type Tone = Shade; fn main() -> i32 { match Tone::Bright { Shade::Code(n) => n } }"),"Result: i32(42)");
    f.rejects(
        "type T [Unit] extend T { pub const Count: i32 = 42; } fn main() -> i32 { 42 }",
        "ME010",
        "private type",
    );
    f.rejects(
        "type T<X> { x: X } extend T { const Count: i32 = 42; } fn main() -> i32 { 42 }",
        "SE002",
        "non-generic owner",
    );
    let mut source = String::from("type A0 [Leaf] extend A0 { const V := Self::Leaf; } ");
    for i in 1..=12 {
        let prev = i - 1;
        source.push_str(&format!("type A{i} [Branch(A{prev}, A{prev})] extend A{i} {{ const V := Self::Branch(A{prev}::V, A{prev}::V); }} "));
    }
    source.push_str("fn main() -> i32 { 42 }");
    f.rejects(&source, "LE006", "4096 nodes");
}

#[test]
fn variant_precedence_and_private_record_fields() {
    let f = app_fixture("associated-privacy", "palette");
    f.write("src/model.mb", "pub type Color [Code(i32)] extend Color { pub const Cyan := Self::Code(42); } pub type P { x:i32 } pub extend P { pub const Origin := Self { x: 0 }; pub fn coordinate(borrow self) -> i32 { self.x } }");
    assert_eq!(f.result("use model::Color::Cyan; type Tag [Cyan, Red] fn main() -> i32 { match Tag::Cyan { Cyan => 42, _ => 0 } }"),"Result: i32(42)");
    assert_eq!(
        f.result(
            "use model; use model::P; fn main() -> i32 { let p := P::Origin; 42 + p.coordinate() }"
        ),
        "Result: i32(42)"
    );
    f.rejects(
        "use model; use model::P; fn main() -> i32 { let p := P::Origin; p.x }",
        "TE025",
        "private",
    );
}
