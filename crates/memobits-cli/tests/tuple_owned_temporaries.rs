//! Owned String tuples may be created temporarily for a direct internal call.

mod common;
#[path = "common/project.rs"]
mod project_support;

use common::Fixture;
use project_support::project_fixture;
use std::fs;

fn make_fixture() -> Fixture {
    project_fixture(
        "memobits-tuple-temporary",
        "[package]\nname='tuple-owned-temporary'\n[host.cli]\nentry='main::main'\n",
        &[],
    )
}

impl Fixture {
    fn source(&self, text: &str) {
        fs::write(self.0.join("src/main.mb"), text).unwrap();
    }
}

#[test]
fn temporary_owned_string_tuple_transfers_to_call_and_cleans_on_later_exit() {
    let fixture = make_fixture();
    fixture.source(include_str!(
        "fixtures/tuple_owned_temporaries/call_and_exit.mb"
    ));

    let source = fixture.run(&["run"]);
    assert!(source.status.success(), "source failed: {source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = fixture.run(&["build", "--core", "--output", "tuple-owned-temporary.wasm"]);
    assert!(build.status.success(), "build failed: {build:?}");
    let wasm = fixture.run(&["run", "tuple-owned-temporary.wasm"]);
    assert!(wasm.status.success(), "Wasm failed: {wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn record_and_bool_literal_moves_into_a_call() {
    let fixture = make_fixture();
    fixture.source(
        "type Holder { text: string } fn consume(pair: (Holder, bool)) {} fn main() -> i32 { let text := \"x\".concat(\"\"); let inner := Holder { text: text }; consume((inner, true)); 0 }",
    );
    let run = fixture.run(&["run"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: i32(0)\n");
}

#[test]
fn record_and_string_tuples_destructure_and_transfer_within_one_fixed_page() {
    let fixture = project_fixture(
        "memobits-tuple-record-string",
        "[package]\nname='tuple-record-string'\n[host.cli]\nentry='main::main'\n\
         allocator='fixed'\nfixed_heap_pages=1\n",
        &[],
    );
    fixture.source(include_str!(
        "fixtures/tuple_owned_temporaries/record_string_pair.mb"
    ));

    let source = fixture.run(&["run"]);
    assert!(source.status.success(), "source failed: {source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = fixture.run(&["build", "--core", "--output", "tuple-record-string.wasm"]);
    assert!(build.status.success(), "build failed: {build:?}");
    let wasm = fixture.run(&["run", "tuple-record-string.wasm"]);
    assert!(wasm.status.success(), "Wasm failed: {wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn record_and_scalar_tuples_destructure_and_transfer_within_one_fixed_page() {
    let fixture = project_fixture(
        "memobits-tuple-record-scalar",
        "[package]\nname='tuple-record-scalar'\n[host.cli]\nentry='main::main'\n\
         allocator='fixed'\nfixed_heap_pages=1\n",
        &[],
    );
    fixture.source(include_str!(
        "fixtures/tuple_owned_temporaries/record_scalar_pair.mb"
    ));

    let source = fixture.run(&["run"]);
    assert!(source.status.success(), "source failed: {source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = fixture.run(&["build", "--core", "--output", "tuple-record-scalar.wasm"]);
    assert!(build.status.success(), "build failed: {build:?}");
    let wasm = fixture.run(&["run", "tuple-record-scalar.wasm"]);
    assert!(wasm.status.success(), "Wasm failed: {wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn nested_string_tuples_move_through_temporary_calls_and_destructure_in_source_and_wasm() {
    let fixture = make_fixture();
    fixture.source(include_str!(
        "fixtures/tuple_owned_temporaries/nested_forward.mb"
    ));

    let source = fixture.run(&["run"]);
    assert!(source.status.success(), "source failed: {source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = fixture.run(&["build", "--core", "--output", "nested-string-tuple.wasm"]);
    assert!(build.status.success(), "build failed: {build:?}");
    let wasm = fixture.run(&["run", "nested-string-tuple.wasm"]);
    assert!(wasm.status.success(), "Wasm failed: {wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn string_owning_tuple_field_in_local_nominal_record_cleans_in_source_and_wasm() {
    let fixture = make_fixture();
    fixture.source(include_str!(
        "fixtures/tuple_owned_temporaries/record_cleanup.mb"
    ));

    let source = fixture.run(&["run"]);
    assert!(source.status.success(), "source failed: {source:?}");
    assert_eq!(source.stdout, b"Result: i32(42)\n");

    let build = fixture.run(&["build", "--core", "--output", "tuple-owner-record.wasm"]);
    assert!(build.status.success(), "build failed: {build:?}");
    let wasm = fixture.run(&["run", "tuple-owner-record.wasm"]);
    assert!(wasm.status.success(), "Wasm failed: {wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn string_owning_tuple_enum_payload_moves_and_cleans_on_normal_and_early_returns() {
    let fixture = make_fixture();
    fixture.source(include_str!(
        "fixtures/tuple_owned_temporaries/enum_cleanup.mb"
    ));

    let source = fixture.run(&["run"]);
    assert!(source.status.success(), "source failed: {source:?}");
    assert_eq!(source.stdout, b"Result: i32(45)\n");

    let build = fixture.run(&["build", "--core", "--output", "tuple-enum-payload.wasm"]);
    assert!(build.status.success(), "build failed: {build:?}");
    let wasm = fixture.run(&["run", "tuple-enum-payload.wasm"]);
    assert!(wasm.status.success(), "Wasm failed: {wasm:?}");
    assert_eq!(wasm.stdout, source.stdout);
}

#[test]
fn nested_tuple_owner_does_not_open_by_value_nominal_transport() {
    let fixture = make_fixture();
    fixture.source(
        "type TextRecord { values: (string, string), count: u32 } fn consume(record: TextRecord) {} fn main() { let left := \"a\".concat(\"\"); let right := \"b\".concat(\"\"); let values := (left, right); consume(TextRecord { values: values, count: 0 }); }",
    );
    let build = fixture.run(&["build", "--core"]);
    assert_eq!(build.status.code(), Some(1), "{build:?}");
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert!(stderr.contains("LE900"), "{stderr}");
    assert!(
        stderr.contains("this heap-owning struct shape can cross internal calls only as borrow or share parameters"),
        "{stderr}"
    );
}
