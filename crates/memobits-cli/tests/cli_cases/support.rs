pub(super) use crate::common::Fixture;
use std::{path::PathBuf, process::Output};

pub(super) fn assert_example_runs_in_both_modes(project: &str, expected: &[u8]) {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples")
        .join(project)
        .join("project.toml");
    let manifest = manifest.to_str().unwrap();
    // Build into an isolated directory so the standalone run uses only Wasm.
    let f = Fixture::new("memobits-cli");
    let source = f.run(&["run", "--project", manifest, "--allow", "console"]);
    assert!(source.status.success(), "{source:?}");
    assert_eq!(source.stdout, expected);

    let build = f.run(&[
        "build",
        "--core",
        "--project",
        manifest,
        "--output",
        "example.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    let artifact = f.run(&["run", "example.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, source.stdout);
}

pub(super) fn err(output: Output, code: &str) -> String {
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    let text = String::from_utf8(output.stderr).unwrap();
    assert!(text.contains(code), "{text}");
    text
}

pub(super) fn wasm_exports(bytes: &[u8]) -> Vec<String> {
    wasmparser::Validator::new().validate_all(bytes).unwrap();
    let mut names = Vec::new();
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::ExportSection(exports) = payload.unwrap() {
            for export in exports {
                names.push(export.unwrap().name.to_owned());
            }
        }
    }
    names
}

pub(super) fn run_both(f: &Fixture, source: &str) -> String {
    f.write("src/app.mb", source);
    let direct = f.run(&["run", "--allow", "console"]);
    assert!(
        direct.status.success(),
        "{}",
        String::from_utf8_lossy(&direct.stderr)
    );
    let built = f.run(&["build", "--core"]);
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let artifact = f.run(&["run", &f.app_path()]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(direct.stdout, artifact.stdout);
    String::from_utf8_lossy(&direct.stdout).into_owned()
}
