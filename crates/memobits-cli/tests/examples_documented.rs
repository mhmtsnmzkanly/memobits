//! The guide, topics, apps and cryptography demos document stdout in their
//! README under `## Expected output`, in the first ```text block after that
//! heading. This test runs each project from source and as a standalone Wasm
//! artifact and compares stdout to that block. The README's `## Tests` heading
//! is followed by a ```text block holding the exact `mb test` summary line,
//! which must appear in the report. Every project must run at least one test.
#[path = "common/command.rs"]
mod command_support;
// These suites use absolute paths, so only the directory guard is needed.
#[allow(dead_code)]
mod common;

use command_support::mb;
use common::Fixture;
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

/// Returns the first ```text fenced block after the `## Expected output`
/// heading, or `None` when either part is missing.
fn expected_output(readme: &str) -> Option<String> {
    text_block_after(readme, "## Expected output")
}

/// Returns the first ```text fenced block after `heading`.
fn text_block_after(readme: &str, heading: &str) -> Option<String> {
    fenced_block_after(readme, heading, "```text")
}

/// Returns the first fenced block with `fence` after `heading`.
fn fenced_block_after(readme: &str, heading: &str, fence: &str) -> Option<String> {
    let mut lines = readme.lines();
    lines.find(|line| line.trim_end() == heading)?;
    lines.find(|line| line.trim_end() == fence)?;
    let mut block = String::new();
    for line in lines {
        if line.trim_end() == "```" {
            return Some(block);
        }
        block.push_str(line);
        block.push('\n');
    }
    None
}

/// Returns `(stdin_input, expected_stdout)` from a `## Sample session` section
/// containing a ```stdin block followed by a ```text block.
fn sample_session(readme: &str) -> Option<(String, String)> {
    let stdin = fenced_block_after(readme, "## Sample session", "```stdin")?;
    let expected = fenced_block_after(readme, "## Sample session", "```text")?;
    Some((stdin, expected))
}

fn run_with_stdin(args: &[&str], stdin_data: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_mb"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(stdin_data.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn check_clean_success(label: &str, output: &Output) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{label}: {output:?}");
    assert!(stderr.is_empty(), "{label}: unexpected stderr:\n{stderr}");
}

fn artifact_stdout(label: &str, output: &Output) -> String {
    check_clean_success(label, output);
    String::from_utf8(output.stdout.clone()).unwrap()
}

#[test]
fn masterclass_task_list_matches_transcript() {
    let guide = include_str!("../../../docs/agents/MEMOBITS_DEVELOPER_MASTERCLASS.md");
    let project = Fixture::new("masterclass-task-list");
    for (file, fence) in [
        ("project.toml", "```toml"),
        ("src/main.mb", "```memobits"),
        ("src/todo.mb", "```memobits"),
    ] {
        let heading = format!("### `{file}`");
        project.write(
            file,
            fenced_block_after(guide, &heading, fence).expect(file),
        );
    }
    check_clean_success("format", &project.run(&["fmt", "--check"]));
    let tests = artifact_stdout("tests", &project.run(&["test", "--allow", "console"]));
    assert!(tests.contains("3 passed; 0 failed"), "{tests}");
    check_clean_success(
        "build",
        &project.run(&["build", "--core", "--output", "task-list.wasm"]),
    );
    check_clean_success(
        "component",
        &project.run(&["build", "--output", "task-list.component.wasm"]),
    );
    assert!(project.0.join("task-list.component.wit").is_file());
    #[cfg(feature = "wasmtime")]
    let component = project.0.join("task-list.component.wasm");
    let denied = project.run(&["run", "task-list.wasm"]);
    assert!(!denied.status.success());
    assert!(String::from_utf8_lossy(&denied.stderr).contains("PE004"));

    let heading = "### Replay the task list";
    let input = fenced_block_after(guide, heading, "```stdin").unwrap();
    let expected = text_block_after(guide, heading).unwrap();
    let manifest = project.0.join("project.toml");
    let artifact = project.0.join("task-list.wasm");
    let wasm = artifact.to_str().unwrap();
    for args in [
        &[
            "run",
            "--project",
            manifest.to_str().unwrap(),
            "--allow",
            "console",
        ][..],
        &["run", wasm, "--allow", "console"],
        #[cfg(feature = "wasmtime")]
        &["run", "--engine", "wasmtime", wasm, "--allow", "console"],
        #[cfg(feature = "wasmtime")]
        &[
            "run",
            "--engine",
            "wasmtime",
            component.to_str().unwrap(),
            "--allow",
            "console",
        ],
    ] {
        let output = run_with_stdin(args, &input);
        assert_eq!(artifact_stdout(args[0], &output), expected, "{args:?}");
        let mut script = args.to_vec();
        script.push("--exit-code");
        let output = run_with_stdin(&script, &input);
        assert_eq!(
            artifact_stdout("script", &output),
            expected.strip_suffix("Result: Ok(i32(0))\n").unwrap(),
            "{script:?}"
        );
    }
}

#[test]
fn expected_output_convention_is_parsed_strictly() {
    let text = "# T\n\n## Expected output\n\nprose\n\n```text\nA\nB\n```\n\n```text\nC\n```\n";
    assert_eq!(expected_output(text).as_deref(), Some("A\nB\n"));
    assert_eq!(expected_output("# T\n```text\nA\n```\n"), None);
    assert_eq!(expected_output("## Expected output\nno block\n"), None);
    assert_eq!(expected_output("## Expected output\n```text\nA\n"), None);
    let tests = "## Tests\n\n```text\ntest result: ok. 2 passed; 0 failed; 0 filtered out\n```\n";
    assert_eq!(
        text_block_after(tests, "## Tests").as_deref(),
        Some("test result: ok. 2 passed; 0 failed; 0 filtered out\n")
    );
    let session = "## Sample session\n\n```stdin\nhi\n```\n\n```text\n> hi\n```\n";
    assert_eq!(
        sample_session(session),
        Some(("hi\n".to_string(), "> hi\n".to_string()))
    );
    assert_eq!(
        sample_session("## Sample session\n```stdin\nhi\n```\n"),
        None
    );
}

/// The number in `test result: ok. N passed; ...`.
fn passed_count(summary: &str) -> usize {
    summary
        .trim_start_matches("test result: ok. ")
        .split(' ')
        .next()
        .and_then(|count| count.parse().ok())
        .unwrap_or_else(|| panic!("not a passing summary line: {summary:?}"))
}

#[test]
fn cryptography_libraries_match_documented_test_counts() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/cryptography/libraries");
    for entry in fs::read_dir(root).unwrap() {
        let project = entry.unwrap().path();
        if !project.is_dir() {
            continue;
        }
        let name = project.file_name().unwrap().to_str().unwrap();
        let manifest = project.join("project.toml");
        let readme = fs::read_to_string(project.join("README.md")).unwrap();
        let summary = text_block_after(&readme, "## Tests").unwrap();
        let tests = mb(&["test", "--project", manifest.to_str().unwrap()]);
        let output = artifact_stdout(name, &tests);
        assert!(passed_count(&summary) > 0);
        assert!(
            output.lines().any(|line| line == summary.trim_end()),
            "{name}: {output}"
        );
    }
}

#[test]
fn every_example_project_documents_and_matches_its_output() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut manifests: Vec<PathBuf> = vec![examples.join("guide/project.toml")];
    for group in ["topics", "apps", "cryptography/apps"] {
        manifests.extend(
            fs::read_dir(examples.join(group))
                .unwrap()
                .map(|entry| entry.unwrap().path().join("project.toml")),
        );
    }
    manifests.retain(|manifest| manifest.is_file());
    manifests.sort();
    assert!(manifests.len() >= 13, "found {manifests:?}");

    let fixture = Fixture::new("memobits-examples");
    let temp = &fixture.0;
    let mut failures = Vec::new();
    for manifest in &manifests {
        let dir = manifest.parent().unwrap();
        let name = dir.file_name().unwrap().to_str().unwrap();
        let readme = fs::read_to_string(dir.join("README.md")).unwrap_or_default();
        let Some(summary) = text_block_after(&readme, "## Tests")
            .or_else(|| text_block_after(&readme, "## Running the guide's tests"))
        else {
            failures.push(format!(
                "{name}: README.md lacks a `## Tests` (guide: `## Running the guide's tests`) heading followed by a ```text block with the `mb test` summary line"
            ));
            continue;
        };
        let Some(expected) = expected_output(&readme) else {
            failures.push(format!(
                "{name}: README.md lacks a `## Expected output` heading followed by a ```text block"
            ));
            continue;
        };
        let manifest_arg = manifest.to_str().unwrap();
        let wasm = temp.join(format!("{name}.wasm"));
        let wasm_arg = wasm.to_str().unwrap();

        let check = mb(&["check", "--project", manifest_arg]);
        let source = mb(&["run", "--project", manifest_arg, "--allow", "console"]);
        let build = mb(&[
            "build",
            "--core",
            "--project",
            manifest_arg,
            "--output",
            wasm_arg,
        ]);
        // Use the artifact header alone for the requested capabilities.
        let artifact = mb(&["run", wasm_arg, "--allow", "console"]);
        let tests = mb(&["test", "--project", manifest_arg, "--allow", "console"]);
        let result = std::panic::catch_unwind(|| {
            check_clean_success(&format!("{name} check"), &check);
            check_clean_success(&format!("{name} build"), &build);
            let tests = artifact_stdout(&format!("{name} test"), &tests);
            let summary = summary.trim_end();
            assert!(
                tests.lines().any(|line| line == summary),
                "{name}: documented summary `{summary}` not in the report:\n{tests}"
            );
            assert!(
                passed_count(summary) >= 1,
                "{name}: needs at least one test"
            );
            let source = artifact_stdout(&format!("{name} source run"), &source);
            let artifact = artifact_stdout(&format!("{name} wasm run"), &artifact);
            assert_eq!(source, expected, "{name}: source stdout");
            assert_eq!(artifact, expected, "{name}: standalone Wasm stdout");
        });
        if let Err(panic) = result {
            let message = panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default();
            failures.push(format!("{name}: {message}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Interactive examples with a `## Sample session` block (```stdin + ```text)
/// must match their documented output on both source and standalone Wasm runs.
#[test]
fn sample_session_examples_match_documented_output() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut manifests = Vec::new();
    for group in ["topics", "apps", "cryptography/apps"] {
        manifests.extend(
            fs::read_dir(examples.join(group))
                .unwrap()
                .map(|entry| entry.unwrap().path().join("project.toml")),
        );
    }
    manifests.retain(|manifest| manifest.is_file());
    manifests.sort();

    let fixture = Fixture::new("sample-sessions");
    let temp = &fixture.0;
    let mut checked = 0usize;
    let mut failures = Vec::new();

    for manifest in &manifests {
        let dir = manifest.parent().unwrap();
        let name = dir.file_name().unwrap().to_str().unwrap();
        let readme = fs::read_to_string(dir.join("README.md")).unwrap_or_default();
        let Some((stdin_data, expected)) = sample_session(&readme) else {
            continue;
        };
        checked += 1;
        let manifest_arg = manifest.to_str().unwrap();
        let wasm = temp.join(format!("{name}.wasm"));
        let wasm_arg = wasm.to_str().unwrap();

        let source = run_with_stdin(
            &["run", "--project", manifest_arg, "--allow", "console"],
            &stdin_data,
        );
        let build = mb(&[
            "build",
            "--core",
            "--project",
            manifest_arg,
            "--output",
            wasm_arg,
        ]);
        let artifact = run_with_stdin(&["run", wasm_arg, "--allow", "console"], &stdin_data);

        let result = std::panic::catch_unwind(|| {
            check_clean_success(&format!("{name} sample build"), &build);
            let source_out = artifact_stdout(&format!("{name} sample source"), &source);
            let artifact_out = artifact_stdout(&format!("{name} sample wasm"), &artifact);
            assert_eq!(source_out, expected, "{name}: sample session source stdout");
            assert_eq!(
                artifact_out, expected,
                "{name}: sample session standalone Wasm stdout"
            );
        });
        if let Err(panic) = result {
            let message = panic
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| panic.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default();
            failures.push(format!("{name}: {message}"));
        }
    }

    assert!(
        checked >= 2,
        "expected at least 2 sample-session examples, found {checked}"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn standalone_examples_pass_analysis_and_ownership() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/analysis");
    for entry in fs::read_dir(root).unwrap() {
        let path = entry.unwrap().path();
        if path.extension().is_some_and(|ext| ext == "mb") {
            for command in ["analyze", "ownership"] {
                let output = mb(&[command, path.to_str().unwrap()]);
                check_clean_success(&format!("{command} {}", path.display()), &output);
            }
        }
    }
}

/// Every example project and standalone analysis input stays formatted: run
/// `mb fmt --project PATH` (or `mb fmt examples/analysis/*.mb`) after editing.
#[test]
fn every_example_is_formatted() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    let mut manifests: Vec<PathBuf> = vec![examples.join("guide/project.toml")];
    for group in [
        "topics",
        "apps",
        "cryptography/apps",
        "cryptography/libraries",
    ] {
        manifests.extend(
            fs::read_dir(examples.join(group))
                .unwrap()
                .map(|entry| entry.unwrap().path().join("project.toml")),
        );
    }
    manifests.retain(|manifest| manifest.is_file());
    manifests.sort();
    assert!(manifests.len() >= 13, "found {manifests:?}");
    let mut failures = Vec::new();
    for manifest in &manifests {
        let output = mb(&["fmt", "--check", "--project", manifest.to_str().unwrap()]);
        if !output.status.success() {
            failures.push(format!(
                "{}: run `mb fmt --project {}`\n{}{}",
                manifest.display(),
                manifest.display(),
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            ));
        }
    }
    let mut analysis: Vec<String> = fs::read_dir(examples.join("analysis"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "mb"))
        .map(|path| path.to_str().unwrap().to_string())
        .collect();
    analysis.sort();
    assert!(!analysis.is_empty());
    let mut args = vec!["fmt", "--check"];
    args.extend(analysis.iter().map(String::as_str));
    let output = mb(&args);
    if !output.status.success() {
        failures.push(format!(
            "examples/analysis: run `mb fmt examples/analysis/*.mb`\n{}",
            String::from_utf8_lossy(&output.stdout)
        ));
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn console_examples_handle_full_buffers_and_long_input() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/apps");
    let run = |name: &str, input: &str| {
        let manifest = examples.join(name).join("project.toml");
        let args = [
            "run",
            "--project",
            manifest.to_str().unwrap(),
            "--allow",
            "console",
        ];
        artifact_stdout(name, &run_with_stdin(&args, input))
    };

    let prefix = "GET / HTTP/1.1\nHost: ";
    let host = "a".repeat(512 - prefix.len() - 2);
    let full = run("http11-parser", &format!("{prefix}{host}\n\n"));
    assert!(full.contains("Body: 0 bytes"));
    let excess = run("http11-parser", &format!("{prefix}{host}a\n\n"));
    assert!(excess.contains("Error: InvalidHead"));
    let whitespace = run(
        "http11-parser",
        "POST / HTTP/1.1\nHost: a\nContent-Length: 3\n \nX: y\n\nabc",
    );
    assert!(whitespace.contains("Error: MalformedHeaders"));
    for length in [3, 512] {
        let input = format!("POST / HTTP/1.1\nHost: a\nContent-Length: {length}\n\nab");
        let output = run("http11-parser", &input);
        assert!(output.contains("Error: InvalidBody"));
        assert!(!output.contains("Body: "));
    }
    let steps = run("boids", "9999999999\nq\n");
    assert!(steps.contains("Generations simulated: 200"));
    let pattern = run(
        "regex-dfa",
        &format!("{}\npattern: a\ntext: a\n", "a".repeat(300)),
    );
    assert!(pattern.contains("error: line too long"));
    assert!(pattern.contains("regex> MATCH"));
}

#[test]
fn binary_package_builds_from_sources_in_a_clean_directory() {
    let fixture = Fixture::new("binary-example");
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/apps/binary-package");
    for file in [
        "codec/project.toml",
        "codec/src/api.mb",
        "app/project.toml",
        "app/src/main.mb",
    ] {
        fixture.write(file, fs::read(root.join(file)).unwrap());
    }
    let path = |name: &str| fixture.0.join(name).to_str().unwrap().to_owned();
    let codec = path("codec/project.toml");
    let library = path("app/target/codec.wasm");
    let app = path("app/project.toml");
    let wasm = path("app/target/app.wasm");
    check_clean_success(
        "codec",
        &mb(&[
            "build",
            "--core",
            "--lib",
            "--project",
            &codec,
            "--output",
            &library,
        ]),
    );
    check_clean_success("lock", &mb(&["lock", "--project", &app]));
    for manifest in [&codec, &app] {
        check_clean_success("format", &mb(&["fmt", "--check", "--project", manifest]));
        let tests = artifact_stdout("package tests", &mb(&["test", "--project", manifest]));
        assert!(tests.contains("test result: ok. 1 passed;"), "{tests}");
    }
    let expected = expected_output(&fs::read_to_string(root.join("README.md")).unwrap()).unwrap();
    let source = mb(&["run", "--locked", "--project", &app]);
    assert_eq!(artifact_stdout("source", &source), expected);
    check_clean_success(
        "bundle",
        &mb(&[
            "build",
            "--core",
            "--locked",
            "--project",
            &app,
            "--output",
            &wasm,
        ]),
    );
    fs::remove_file(library).unwrap();
    assert_eq!(
        artifact_stdout("standalone", &mb(&["run", &wasm])),
        expected
    );
}
