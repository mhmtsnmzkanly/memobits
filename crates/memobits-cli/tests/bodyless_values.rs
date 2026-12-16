//! Zero-argument construction preserves the declared nominal identity.
#[path = "common/app.rs"]
mod app_support;
mod common;
use app_support::app_fixture;

#[test]
fn bodyless_values_use_zero_argument_calls() {
    let f = app_fixture("memobits-bodyless", "bodyless");
    f.write("src/markers.mb", "pub type Remote;");
    assert_eq!(
        f.result(
            r#"
use markers::Remote as Tag;
type Token; extend {
    fn new() -> Self { Self() }
}
type Alias = Token;
type Record { marker: Token, other: Tag }
fn make() -> Token { Alias() }
fn read(token: borrow Token) -> i32 { 21 }
fn consume(token: Token) -> i32 { 21 }
fn main() -> i32 {
    let token := Token::new();
    let fresh := Token();
    let n := read(token.borrow());
    let r := Record { marker: make(), other: Tag() };
    let other := markers::Remote();
    n + consume(token)
}
"#
        ),
        "Result: i32(42)"
    );
}

#[test]
fn bodyless_construction_checks_arity_moves_and_identity() {
    let f = app_fixture("memobits-bodyless-bad", "bodyless-bad");
    for (body, code, message) in [
        ("let value := Token(1);", "TE010", "takes no arguments"),
        ("let value := Token<i32>();", "TE010", "takes no arguments"),
        ("let value := Token {};", "TE023", "Use Token()"),
        (
            "let value: Other = Token();",
            "TE002",
            "expected Other, found Token",
        ),
        (
            "let t := Token(); take(t); take(t);",
            "BE001",
            "after a move",
        ),
    ] {
        f.rejects(
            &format!(
                "type Token; type Other; fn take(t: Token) {{ }} fn main() -> i32 {{ {body} 0 }}"
            ),
            code,
            message,
        );
    }
}

#[test]
fn self_construction_is_type_directed_while_plain_calls_are_lexical() {
    let f = app_fixture("memobits-self-marker", "self-marker");
    assert_eq!(f.result("type Token; extend { fn make() -> Self { let Token := fn() -> i32 { 0 }; Self() } } fn main() -> i32 { let t := Token::make(); let Token := fn() -> i32 { 42 }; Token() }"), "Result: i32(42)");
    f.rejects("type S {} extend { fn make() -> i32 { let S := fn() -> i32 { 42 }; Self() } } fn main() -> i32 { S::make() }", "TE023", "Self() requires");
    f.rejects("type Token; fn make<Token>() -> i32 { let t := Token(); 42 } fn main() -> i32 { make<i32>() }", "TE007", "Token()' requires a core::ops::Construct bound");
}
