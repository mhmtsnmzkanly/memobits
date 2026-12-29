use super::{err, Fixture};
use std::{ffi::OsString, path::PathBuf, process::Command};

fn usage_error(f: &Fixture, args: &[&str], message: &str) {
    let text = err(f.run(args), "PE004");
    assert!(text.contains(message), "{args:?}: {text}");
}

#[test]
fn version_reports_the_compiled_installation_without_a_project() {
    let f = Fixture::new("memobits-version");
    let text = f.run(&["--version"]);
    assert!(text.status.success() && text.stderr.is_empty());
    assert!(text
        .stdout
        .starts_with(concat!("mb ", env!("CARGO_PKG_VERSION"), " ").as_bytes()));
    let result = f.run(&["--version", "--json"]);
    assert!(result.status.success() && result.stderr.is_empty());
    let report: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(report["tool"], "mb");
    assert_eq!(report["version"], env!("CARGO_PKG_VERSION"));
    let (profile, engines) = if cfg!(feature = "wasmtime") {
        ("default", serde_json::json!(["wasmi", "wasmtime"]))
    } else {
        ("light", serde_json::json!(["wasmi"]))
    };
    assert_eq!(report["profile"], profile);
    assert_eq!(report["engines"], engines);
    assert_eq!(
        report["formats"]["artifact"],
        memobits_package_abi::artifact::VERSION
    );
    assert_eq!(
        report["formats"]["package"],
        memobits_package_abi::FORMAT_VERSION
    );
    for args in [
        &["--version", "extra"][..],
        &["--version", "--json", "--json"],
    ] {
        usage_error(&f, args, "expected mb --version");
    }
}

#[test]
fn help_aliases_match_the_root_help_for_every_command() {
    let f = Fixture::new("memobits-cli");
    let root = f.run(&["--help"]);
    assert_eq!(root.status.code(), Some(0));
    assert!(root.stderr.is_empty());
    assert!(!root.stdout.is_empty());
    let commands = [
        "project",
        "syntax",
        "analyze",
        "ownership",
        "resolve",
        "analyze-project",
        "ownership-project",
        "build",
        "check",
        "run",
        "test",
        "fmt",
    ];
    for command in commands {
        for alias in ["--help", "-h"] {
            let output = f.run(&[command, alias]);
            assert_eq!(output.status.code(), Some(0), "{command} {alias}");
            assert!(output.stderr.is_empty());
            assert_eq!(output.stdout, root.stdout);
            usage_error(
                &f,
                &[command, alias, "extra"],
                "unexpected arguments after --help",
            );
        }
    }
    for alias in ["--help", "-h"] {
        let output = f.run(&[alias]);
        assert_eq!(output.status.code(), Some(0));
        assert!(output.stderr.is_empty());
        assert_eq!(output.stdout, root.stdout);
        usage_error(&f, &[alias, "extra"], "unexpected arguments after --help");
    }
}

#[test]
fn project_option_errors_are_consistent_across_command_families() {
    let f = Fixture::new("memobits-cli");
    let commands: &[&[&str]] = &[
        &["project"],
        &["resolve"],
        &["analyze-project"],
        &["ownership-project"],
        &["build"],
        &["check"],
        &["run"],
        &["run", "app.wasm"],
        &["test"],
        &["test", "tests.wasm"],
        &["fmt"],
    ];
    for prefix in commands {
        for value in [None, Some(""), Some("--help"), Some("-")] {
            let mut args = prefix.to_vec();
            args.push("--project");
            args.extend(value);
            usage_error(&f, &args, "--project requires a manifest path");
        }
        let mut args = prefix.to_vec();
        args.extend(["--project", "first.toml", "--project", "second.toml"]);
        usage_error(&f, &args, "--project may only be specified once");
    }
}

#[test]
fn fuel_errors_are_consistent_across_source_and_artifact_modes() {
    let f = Fixture::new("memobits-cli");
    let commands: &[&[&str]] = &[
        &["run"],
        &["run", "app.wasm"],
        &["test"],
        &["test", "tests.wasm"],
    ];
    for prefix in commands {
        let mut args = prefix.to_vec();
        args.push("--fuel");
        usage_error(&f, &args, "--fuel requires a positive integer");
        for value in ["", "0", "-1", "--help", "18446744073709551616"] {
            let mut args = prefix.to_vec();
            args.extend(["--fuel", value]);
            let message = format!("--fuel requires a positive integer, found '{value}'");
            usage_error(&f, &args, &message);
        }
        let cases: &[(&[&str], &str)] = &[
            (
                &["--fuel", "1", "--fuel", "2"],
                "--fuel may only be specified once",
            ),
            (
                &["--no-fuel-limit", "--no-fuel-limit"],
                "--no-fuel-limit may only be specified once",
            ),
            (
                &["--fuel", "1", "--no-fuel-limit"],
                "--fuel and --no-fuel-limit cannot be used together",
            ),
            (
                &["--no-fuel-limit", "--fuel", "1"],
                "--fuel and --no-fuel-limit cannot be used together",
            ),
        ];
        for (suffix, message) in cases {
            let mut args = prefix.to_vec();
            args.extend_from_slice(suffix);
            usage_error(&f, &args, message);
        }
    }
}

#[test]
fn build_flags_and_command_specific_options_keep_their_rules() {
    let f = Fixture::new("memobits-cli");
    usage_error(&f, &["build", "--component"], "unexpected argument");
    for flag in ["--lib", "--tests", "--core"] {
        let message = format!("{flag} may only be specified once");
        usage_error(&f, &["build", flag, flag], &message);
    }
    for (prefix, flag, message) in [
        (&["build"][..], "--output", "--output requires a file path"),
        (
            &["run", "app.wasm"][..],
            "--entry",
            "--entry requires an export name",
        ),
    ] {
        for value in [None, Some(""), Some("--help"), Some("-")] {
            let mut args = prefix.to_vec();
            args.push(flag);
            args.extend(value);
            usage_error(&f, &args, message);
        }
        let mut args = prefix.to_vec();
        args.extend([flag, "first", flag, "second"]);
        let message = format!("{flag} may only be specified once");
        usage_error(&f, &args, &message);
    }
    usage_error(
        &f,
        &["build", "--tests", "--lib"],
        "--tests cannot be combined with --lib",
    );
    usage_error(
        &f,
        &["build", "--core", "--tests"],
        "--core cannot be combined with --tests",
    );
    usage_error(
        &f,
        &["check", "--output", "out.wasm"],
        "unexpected argument '--output'",
    );
    usage_error(
        &f,
        &["run", "--entry", "main"],
        "source run accepts only --project, --host, --allow, --allow-env, --allow-cwd, --allow-read, --allow-write, --, --locked, --exit-code, --fuel, and --no-fuel-limit",
    );
    usage_error(
        &f,
        &["fmt", "--project", "project.toml", "src/app.mb"],
        "fmt takes either --project or source files, not both",
    );
}

#[test]
fn help_short_circuits_before_loading_files_but_not_before_prior_errors() {
    let f = Fixture::new("memobits-cli");
    let root = f.run(&["--help"]);
    for args in [
        &["build", "--project", "missing.toml", "--help"][..],
        &["run", "missing.wasm", "--help"],
        &["test", "missing.wasm", "--help"],
        &["fmt", "missing.mb", "--help"],
    ] {
        let output = f.run(args);
        assert_eq!(output.status.code(), Some(0), "{args:?}");
        assert_eq!(output.stdout, root.stdout);
        assert!(output.stderr.is_empty());
    }
    usage_error(
        &f,
        &["run", "--fuel", "0", "--help"],
        "--fuel requires a positive integer, found '0'",
    );
    usage_error(
        &f,
        &["syntax", "missing.mb", "--help"],
        "source command accepts exactly one source file",
    );
}

#[test]
fn run_selects_engines_and_rejects_the_removed_command() {
    let f = Fixture::new("engine-flags");
    let root = f.run(&["--help"]);
    let text = String::from_utf8_lossy(&root.stdout);
    assert!(!text.contains("mb exec"));
    assert!(text.contains("--engine"));
    assert!(!f.run(&["exec", "a.wasm"]).status.success());
    usage_error(&f, &["run", "--engine", "unknown"], "--engine requires");
    usage_error(
        &f,
        &["run", "--engine", "wasmi", "--engine", "wasmi"],
        "only be specified once",
    );
    #[cfg(not(feature = "wasmtime"))]
    usage_error(
        &f,
        &["run", "--engine", "wasmtime"],
        "built without the wasmtime feature",
    );
}

#[test]
fn build_and_run_accept_native_output_paths_without_lossy_conversion() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project with spaces/project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='app::main'\n",
    );
    f.write("project with spaces/src/app.mb", "fn main() -> i32 { 42 }");
    // Linux permits non-UTF-8 filenames on the CI filesystem. macOS APFS
    // rejects this byte sequence; native argument preservation is covered
    // separately by the Unix parser unit test, without filesystem I/O.
    #[cfg(target_os = "linux")]
    let name = {
        use std::os::unix::ffi::OsStringExt;
        OsString::from_vec(b"output \xff.wasm".to_vec())
    };
    #[cfg(not(target_os = "linux"))]
    let name = OsString::from("output ü with spaces.wasm");
    let output = Command::new(env!("CARGO_BIN_EXE_mb"))
        .current_dir(&f.0)
        .args([
            "build",
            "--core",
            "--project",
            "project with spaces/project.toml",
        ])
        .arg("--output")
        .arg(&name)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(f.0.join(PathBuf::from(&name)).is_file());
    let output = Command::new(env!("CARGO_BIN_EXE_mb"))
        .current_dir(&f.0)
        .arg("run")
        .arg(&name)
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(output.stdout, b"Result: i32(42)\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn library_starter_checks_tests_and_builds_its_declared_export() {
    let f = Fixture::new("init-lib");
    for args in [
        &["init", "--lib"][..],
        &["check", "--lib"],
        &["test"],
        &["build", "--core", "--lib", "--output", "answer.wasm"],
    ] {
        let output = f.run(args);
        assert!(output.status.success(), "{args:?}: {output:?}");
        if args == ["test"] {
            assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
        }
    }
    assert!(f.0.join("answer.wasm").is_file());
}

#[test]
fn unsigned_display_is_an_artifact_only_preference() {
    let f = Fixture::new("unsigned-display");
    let flag = "--display-unsigned";
    usage_error(&f, &["run", flag], "source run accepts only");
    for flags in [[flag, flag], [flag, "--exit-code"], ["--exit-code", flag]] {
        usage_error(&f, &["run", "missing.wasm", flags[0], flags[1]], flag);
    }
    f.write(
        "project.toml",
        "[package]\nname='unsigned-display'\n[host.cli]\nentry='main::main'\n",
    );
    for (ty, value, signed, unsigned) in [
        ("u32", "4294967295", "i32(-1)", "u32(4294967295)"),
        (
            "u64",
            "18446744073709551615",
            "i64(-1)",
            "u64(18446744073709551615)",
        ),
        ("f64", "1.5", "f64(1.5)", "f64(1.5)"),
    ] {
        f.write("src/main.mb", format!("fn main() -> {ty} {{ {value} }}"));
        let build = f.run(&["build", "--core", "--output", "bits.wasm"]);
        assert!(build.status.success(), "{build:?}");
        let default = f.run(&["run", "bits.wasm", "--", flag]);
        assert!(default.status.success(), "{default:?}");
        assert_eq!(default.stdout, format!("Result: {signed}\n").as_bytes());
        let explicit = f.run(&["run", "bits.wasm", flag, "--engine", "wasmi"]);
        assert!(explicit.status.success(), "{explicit:?}");
        assert_eq!(explicit.stdout, format!("Result: {unsigned}\n").as_bytes());
    }
}
