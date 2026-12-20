//! D2 nested `Result<String, E>` storage: a Result held in a struct field or a
//! fixed-array element, including a heap-owning one (lifted by F2: nested
//! storage releases a Result's String type-directed like any other enum).

mod common;

use common::Fixture;

fn assert_source_and_wasm(source_text: &str, expected: u32) {
    let fixture = Fixture::new("memobits-nested-result");
    fixture.write(
        "project.toml",
        "[package]\nname='nested-result'\n[host.cli]\nentry='main::main'\n",
    );
    fixture.write("src/main.mb", source_text);
    let source = fixture.run(&["run"]);
    assert!(source.status.success(), "source failed: {source:?}");
    assert_eq!(
        source.stdout,
        format!("Result: u32({expected})\n").as_bytes()
    );
    let build = fixture.run(&["build", "--core", "--output", "nested.wasm"]);
    assert!(build.status.success(), "build failed: {build:?}");
    let wasm = fixture.run(&["run", "nested.wasm"]);
    assert!(wasm.status.success(), "Wasm failed: {wasm:?}");
    assert_eq!(wasm.stdout, format!("Result: i32({expected})\n").as_bytes());
}

#[test]
fn struct_fields_hold_literal_ok_and_err_results() {
    assert_source_and_wasm(
        include_str!("fixtures/d2_nested_result_storage/struct_literal_results.mb"),
        14,
    );
}

#[test]
fn fixed_arrays_of_results_read_back_through_match_and_move_into_calls() {
    assert_source_and_wasm(
        include_str!("fixtures/d2_nested_result_storage/array_result_moves.mb"),
        20,
    );
}

#[test]
fn heap_owning_results_work_in_nested_storage() {
    // F2 lifted the old rejection: a heap Result in a struct field, a fixed
    // array element, an element replacement or a `match` on a field works from
    // source and from the Wasm artifact (cleanup is covered by the capped
    // stress tests in `f2_payloads.rs`).
    assert_source_and_wasm(
        include_str!("fixtures/d2_nested_result_storage/heap_result_struct_field.mb"),
        1,
    );
    assert_source_and_wasm(
        include_str!("fixtures/d2_nested_result_storage/heap_result_array_element.mb"),
        2,
    );
    assert_source_and_wasm(
        include_str!("fixtures/d2_nested_result_storage/heap_result_array_replacement.mb"),
        4,
    );
    assert_source_and_wasm(
        include_str!("fixtures/d2_nested_result_storage/heap_result_field_match.mb"),
        1,
    );
}
