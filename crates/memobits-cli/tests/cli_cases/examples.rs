use super::assert_example_runs_in_both_modes;

#[test]
fn astar_example_checks_optimal_cost_and_unreachable_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/astar", b"Result: Ok(i32(12))\n");
}

#[test]
fn enf_lexer_example_checks_byte_fixtures_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/enf-lexer", b"Result: Ok(i32(0))\n");
}

#[test]
fn utf8_validator_example_checks_byte_fixtures_in_source_and_wasm() {
    assert_example_runs_in_both_modes("apps/utf8-validator", b"Result: Ok(i32(0))\n");
}

#[test]
fn language_guide_checks_bytes_array_equivalence_in_source_and_wasm() {
    assert_example_runs_in_both_modes("guide", b"Result: Ok(i32(42))\n");
}
