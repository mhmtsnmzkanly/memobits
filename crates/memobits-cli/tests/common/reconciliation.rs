use super::common::Fixture;

pub(crate) fn reconciliation_fixture(prefix: &str, package: &str) -> Fixture {
    let fixture = Fixture::new(prefix);
    fixture.write(
        "project.toml",
        format!("[package]\nname='{package}'\n[host.cli]\nentry='main::main'\n"),
    );
    fixture
}

impl Fixture {
    /// Runs the project from source and as a standalone Wasm artifact and
    /// returns the (identical) stdout.
    pub(crate) fn both(&self, expected: &str) {
        let source = self.run(&["run"]);
        assert!(source.status.success(), "source: {source:?}");
        assert_eq!(String::from_utf8_lossy(&source.stdout), expected);
        let build = self.run(&["build", "--core", "--output", "out.wasm"]);
        assert!(build.status.success(), "build: {build:?}");
        let wasm = self.run(&["run", "out.wasm"]);
        assert!(wasm.status.success(), "wasm: {wasm:?}");
        assert!(wasm.stderr.is_empty(), "wasm stderr: {wasm:?}");
        assert_eq!(wasm.stdout, source.stdout);
    }

    /// Assert that the specified command fails with the diagnostic code.
    pub(crate) fn rejects_with(&self, command: &str, code: &str) -> String {
        let output = self.run(&[command]);
        assert!(!output.status.success(), "{output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(stderr.contains(code), "expected {code}: {stderr}");
        stderr
    }
}
