//! D2 reconciliation tests for tuple clauses that had no dedicated evidence:
//! label/ordinal storage identity, written-order labeled initialization,
//! missing-label rejection and tuple exported-signature rejection.

mod common;

use common::Fixture;

impl Fixture {
    fn project(&self, source: &str, extra: &str) {
        self.write(
            "project.toml",
            format!("[package]\nname='d2-tuple'\n[host.cli]\nentry='main::main'\n{extra}"),
        );
        self.write("src/main.mb", source);
    }

    /// Run from source and from a standalone artifact; both must agree.
    fn source_and_wasm(&self, expected: &str) {
        let source = self.run(&["run"]);
        assert!(
            source.status.success(),
            "source failed: {}",
            String::from_utf8_lossy(&source.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&source.stdout), expected);
        let build = self.run(&["build", "--core", "--output", "out.wasm"]);
        assert!(
            build.status.success(),
            "build failed: {}",
            String::from_utf8_lossy(&build.stderr)
        );
        let wasm = self.run(&["run", "out.wasm"]);
        assert!(
            wasm.status.success(),
            "Wasm run failed: {}",
            String::from_utf8_lossy(&wasm.stderr)
        );
        assert_eq!(wasm.stdout, source.stdout);
    }
}

#[test]
fn tuple_label_and_ordinal_address_the_same_storage_in_source_and_wasm() {
    let f = Fixture::new("memobits-d2-tuple");
    f.project(
        include_str!("fixtures/d2_tuple_acceptance/label_ordinal_storage.mb"),
        "",
    );
    // before = 1 + 2 = 3; after writes through ordinal 0 and label `right`,
    // reading back through label `left` and ordinal 1: 30 + 12 = 42.
    f.source_and_wasm("Result: i32(342)\n");
}

#[test]
fn labeled_tuple_initializers_evaluate_in_written_order_in_source_and_wasm() {
    let f = Fixture::new("memobits-d2-tuple");
    f.project(
        include_str!("fixtures/d2_tuple_acceptance/initializer_order.mb"),
        "",
    );
    // `right` is written first and evaluates to 1, `left` second and gets 2,
    // yet the slots follow the declared type order: left=2, right=1.
    f.source_and_wasm("Result: i32(221)\n");
}

#[test]
fn labeled_tuple_missing_label_is_rejected() {
    let f = Fixture::new("memobits-d2-tuple");
    for source in [
        "fn take(pair: (left: i32, right: i32)) {} fn main() { take((left: 1,)); }",
        "fn take(pair: (left: i32, right: i32)) {} fn main() { let p := (left: 1, right: 2); take((left: p.left,)); }",
    ] {
        f.write("missing.mb", source);
        let output = f.run(&["analyze", "missing.mb"]);
        assert_eq!(output.status.code(), Some(1));
        let message = String::from_utf8(output.stderr).unwrap();
        assert!(message.contains("TE002"), "{message}");
        assert!(
            message.contains("tuple arity does not match its expected type"),
            "{message}"
        );
    }
}

#[test]
fn tuple_exported_signatures_stay_rejected() {
    let f = Fixture::new("memobits-d2-tuple");
    for (source, export, expected) in [
        (
            "fn main() {}\npub fn check(p: (i32, i32)) -> i32 { p.0 }\n",
            "check='main::check'",
            "exported signatures cannot take structs",
        ),
        (
            "fn main() {}\npub fn check() -> (left: i32, right: i32) { (left: 1, right: 2) }\n",
            "check='main::check'",
            "exported signatures cannot return structs",
        ),
    ] {
        f.project(source, &format!("[exports]\n{export}\n"));
        let output = f.run(&["build", "--core", "--lib"]);
        assert_eq!(output.status.code(), Some(1));
        let message = String::from_utf8_lossy(&output.stderr);
        assert!(message.contains("LE900"), "{message}");
        assert!(message.contains(expected), "{message}");
    }
}
