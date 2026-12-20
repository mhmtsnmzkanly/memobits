use super::common::Fixture;

/// Create an app project with the default build configuration.
pub(crate) fn basic_app_fixture(prefix: &str, package: &str) -> Fixture {
    let fixture = Fixture::new(prefix);
    fixture.write(
        "project.toml",
        format!("[package]\nname='{package}'\n[host.cli]\nentry='app::main'\n"),
    );
    fixture
}

impl Fixture {
    /// Run a program from source and again from its built artifact; both must agree.
    pub(crate) fn result(&self, source: &str) -> String {
        self.write("src/app.mb", source);
        let from_source = self.run(&["run"]);
        assert!(
            from_source.status.success(),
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
        assert_eq!(from_source.stdout, from_artifact.stdout, "{source}");
        String::from_utf8(from_source.stdout).unwrap().trim().into()
    }
    pub(crate) fn error(&self, source: &str, code: &str) -> String {
        self.write("src/app.mb", source);
        let output = self.run(&["run"]);
        assert_eq!(output.status.code(), Some(1), "{source}");
        assert!(output.stdout.is_empty());
        let text = String::from_utf8(output.stderr).unwrap();
        assert!(text.contains(code), "{source}: {text}");
        text
    }
}
