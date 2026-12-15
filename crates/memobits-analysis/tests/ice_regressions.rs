//! Inputs that used to cause internal compiler errors (panics). Each must now
//! produce an ordinary diagnostic.

use memobits_diagnostics::{Diagnostic, SourceId};
use memobits_syntax::parse;

fn codes(diagnostics: &[Diagnostic]) -> Vec<String> {
    diagnostics.iter().map(|d| d.code.to_string()).collect()
}

/// `mb analyze` checks one file without module resolution. A generic
/// function used to panic with `Option::unwrap()` on `None` because it was
/// skipped when signatures were collected but not when bodies were checked.
#[test]
fn standalone_generic_function_is_a_diagnostic() {
    let parsed = parse(SourceId(0), "fn id<T>(value: T) -> T { value }\n");
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let diagnostics = memobits_analysis::check_types(&parsed.module);
    assert_eq!(codes(&diagnostics), ["TE015"], "{diagnostics:?}");
    assert!(diagnostics[0].message.contains("generic functions"));
}
