use super::common::Fixture;

/// Create an app project with the existing small-stack stress-test manifest.
pub(crate) fn app_fixture(prefix: &str, package: &str) -> Fixture {
    let fixture = Fixture::new(prefix);
    fixture.write(
        "project.toml",
        format!("[package]\nname='{package}'\n[host.cli]\nentry='app::main'\nstack_size=4096\n"),
    );
    fixture
}

impl Fixture {
    /// Run from source and from the built artifact; both must print the same
    /// result and the artifact run must leave stderr empty.
    pub(crate) fn result(&self, source: &str) -> String {
        self.write("src/app.mb", source);
        let from_source = self.run(&["run"]);
        assert!(
            from_source.status.success() && from_source.stderr.is_empty(),
            "{source}: {}",
            String::from_utf8_lossy(&from_source.stderr)
        );
        let built = self.run(&["build", "--core"]);
        assert!(
            built.status.success(),
            "{source}: {}",
            String::from_utf8_lossy(&built.stderr)
        );
        let from_artifact = self.run(&["run", &self.app_path()]);
        assert!(from_artifact.status.success());
        assert!(from_artifact.stderr.is_empty());
        let source_text = String::from_utf8(from_source.stdout).unwrap();
        let artifact_text = String::from_utf8(from_artifact.stdout).unwrap();
        // The source run prints the declared result type (`u32(..)`); the raw
        // Wasm entry prints `i32(..)`.
        assert_eq!(
            source_text.replace("u32(", "i32("),
            artifact_text,
            "{source}"
        );
        source_text.trim().into()
    }

    /// The stderr of a program that must fail to compile with `code`
    /// mentioning `text`.
    pub(crate) fn rejects(&self, source: &str, code: &str, text: &str) -> String {
        self.write("src/app.mb", source);
        let output = self.run(&["check"]);
        assert!(!output.status.success(), "expected {code} for:\n{source}");
        let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
        assert!(
            stderr.contains(&format!("error[{code}]")),
            "expected {code} for:\n{source}\ngot: {stderr}"
        );
        assert!(
            stderr.contains(text),
            "expected `{text}` for:\n{source}\ngot: {stderr}"
        );
        stderr
    }
}
