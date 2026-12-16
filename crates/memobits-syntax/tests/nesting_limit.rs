//! Pathologically deep input is rejected with SE002 instead of overflowing
//! the stack in the parser or in later recursive passes.

use memobits_diagnostics::SourceId;
use memobits_syntax::{parse, MAX_NESTING};

/// Run on a stack like the CLI's compiler thread; the unoptimized parser
/// needs more than the 2 MiB default test stack near the limit.
fn parse_codes(source: String) -> Vec<(String, String)> {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            parse(SourceId(0), &source)
                .diagnostics
                .iter()
                .map(|d| (d.code.to_string(), d.message.clone()))
                .collect()
        })
        .unwrap()
        .join()
        .unwrap()
}

fn assert_nesting_error(source: String) {
    let diagnostics = parse_codes(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].0, "SE002");
    assert!(
        diagnostics[0].1.contains("syntax nesting is too deep"),
        "{diagnostics:?}"
    );
}

const DEEP: usize = 100_000;

#[test]
fn deep_parentheses_are_a_diagnostic() {
    assert_nesting_error(format!(
        "fn main() -> i32 {{ {}1{} }}",
        "(".repeat(DEEP),
        ")".repeat(DEEP)
    ));
}

#[test]
fn deep_blocks_are_a_diagnostic() {
    assert_nesting_error(format!(
        "fn main() -> i32 {{ {}1{} }}",
        "{ ".repeat(DEEP),
        " }".repeat(DEEP)
    ));
}

#[test]
fn deep_prefix_operators_are_a_diagnostic() {
    assert_nesting_error(format!("fn main() -> i32 {{ {}1 }}", "-".repeat(DEEP)));
}

#[test]
fn long_operator_chains_are_a_diagnostic() {
    assert_nesting_error(format!("fn main() -> i32 {{ 1{} }}", " + 1".repeat(DEEP)));
}

#[test]
fn long_postfix_chains_are_a_diagnostic() {
    assert_nesting_error(format!("fn main() {{ f{}; }}", "()".repeat(DEEP)));
}

#[test]
fn nested_operator_chains_count_their_full_height() {
    // Each level is shallow, but the tree is MAX_NESTING levels tall.
    let half = MAX_NESTING / 2;
    let inner = format!("({})", vec!["1"; half].join(" + "));
    assert_nesting_error(format!(
        "fn main() -> i32 {{ {} }}",
        vec![inner.as_str(); half + 2].join(" + ")
    ));
}

#[test]
fn deep_types_are_a_diagnostic() {
    assert_nesting_error(format!(
        "fn f(x: {}i32{}) {{}}",
        "List<".repeat(DEEP),
        ">".repeat(DEEP)
    ));
}

#[test]
fn deep_patterns_are_a_diagnostic() {
    assert_nesting_error(format!(
        "fn f(x: i32) {{ match x {{ {}_{} => {{}} }} }}",
        "Some(".repeat(DEEP),
        ")".repeat(DEEP)
    ));
}

/// Valid programs just inside the limit, one per kind of nesting.
fn near_limit_sources() -> Vec<String> {
    let depth = MAX_NESTING - 8;
    vec![
        format!(
            "fn main() -> i32 {{ {}1{} }}",
            "(".repeat(depth),
            ")".repeat(depth)
        ),
        format!(
            "fn main() -> i32 {{ {}1{} }}",
            "{ ".repeat(depth),
            " }".repeat(depth)
        ),
        format!("fn main() -> i32 {{ {}1 }}", "-".repeat(depth)),
        format!("fn main() -> i32 {{ 1{} }}", " + 1".repeat(depth)),
        format!(
            "fn main() -> i32 {{ {}0{} }}",
            "if true { 1 } else { ".repeat(depth / 2),
            " }".repeat(depth / 2)
        ),
    ]
}

#[test]
fn nesting_below_the_limit_parses() {
    for source in near_limit_sources() {
        let diagnostics = parse_codes(source);
        assert!(diagnostics.is_empty(), "{diagnostics:?}");
    }
}

#[test]
fn binding_fallback_continuations_obey_the_nesting_limit() {
    assert_nesting_error(format!(
        "fn read(x: i32?) -> i32 {{ {} 0 }}",
        "let Some(n) := x else { return 0; };".repeat(MAX_NESTING * 2)
    ));
}

#[test]
fn nested_binding_patterns_cannot_exhaust_the_parser_stack() {
    assert_nesting_error(format!(
        "fn f() {{ let {}Some(x) := value else {{ return; }}; }}",
        "a @ ".repeat(DEEP)
    ));
    assert_nesting_error(format!(
        "fn f() {{ let {}x{} := value; }}",
        "(".repeat(DEEP),
        ",)".repeat(DEEP)
    ));
}
