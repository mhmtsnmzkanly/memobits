//! CLI checks that do not require Python, Node, an SDK installation or a browser.
mod common;
use common::Fixture;
use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::path::Path;
use std::process::{Command, Stdio};
use std::{io::ErrorKind, time::Duration};

#[test]
fn checkout_cli_finds_the_web_sdk_outside_the_workspace() {
    let f = Fixture::new("web-checkout");
    let report = f.run(&["doctor"]);
    assert!(report.status.success(), "{report:?}");
    assert!(
        String::from_utf8_lossy(&report.stdout).contains("Web SDK: found at "),
        "{report:?}"
    );
}

#[test]
fn relocated_cli_requires_its_own_web_sdk_even_in_a_build_directory() {
    let f = Fixture::new("web-relocated");
    let sdk = Path::new(env!("CARGO_MANIFEST_DIR")).join("../memobits-runner/web/platform");
    for file in ["src/main.mb", "policy.json"] {
        f.write(file, fs::read(sdk.join("example").join(file)).unwrap());
    }
    let bin = f.0.join("target/debug/build");
    fs::create_dir_all(&bin).unwrap();
    let compiler = bin.join(format!("mb{EXE_SUFFIX}"));
    fs::copy(env!("CARGO_BIN_EXE_mb"), &compiler).unwrap();
    let check = || {
        // Linux can briefly retain a writable reference to the copied executable
        // in a concurrently forked process. Retry only a failed exec.
        for attempt in 0..20 {
            match Command::new(&compiler)
                .current_dir(&f.0)
                .arg("check")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
            {
                Ok(child) => return child.wait_with_output().unwrap(),
                Err(error) if error.kind() == ErrorKind::ExecutableFileBusy && attempt < 19 => {
                    std::thread::sleep(Duration::from_millis(10));
                }
                Err(error) => panic!("could not start relocated compiler: {error}"),
            }
        }
        unreachable!()
    };
    let missing = check();
    assert!(!missing.status.success(), "{missing:?}");
    assert!(
        String::from_utf8_lossy(&missing.stderr).contains("Web SDK unavailable"),
        "{missing:?}"
    );

    let installed = bin.join("share/memobits/web/platform");
    fs::create_dir_all(&installed).unwrap();
    for entry in fs::read_dir(&sdk).unwrap() {
        let entry = entry.unwrap();
        if entry.file_name() == "imports.toml"
            || entry.path().extension().is_some_and(|ext| ext == "mb")
        {
            fs::copy(entry.path(), installed.join(entry.file_name())).unwrap();
        }
    }
    let ready = check();
    assert!(ready.status.success(), "{ready:?}");
    assert!(!f.0.join("project.toml").exists());
}

#[test]
fn web_descriptor_projects_validated_core_applications_only() {
    let f = Fixture::new("web-descriptor");
    for args in [
        &["init"][..],
        &["build", "--core", "--output", "app.wasm"],
        &["build", "--output", "app.component.wasm"],
    ] {
        let result = f.run(args);
        assert!(result.status.success(), "{result:?}");
    }
    let descriptor = f.run(&["web-descriptor", "app.wasm"]);
    assert!(descriptor.status.success(), "{descriptor:?}");
    let bytes = fs::read(f.0.join("app.wasm")).unwrap();
    assert_eq!(
        serde_json::from_slice::<serde_json::Value>(&descriptor.stdout).unwrap(),
        serde_json::json!({
            "sha256": memobits_runner::sha256_hex(&bytes),
            "required": [],
            "optional": [],
        })
    );

    f.write("app.json", "{}");
    f.write("bare.wasm", b"\0asm\x01\0\0\0");
    for name in ["app.wasm", "bare.wasm", "app.component.wasm"] {
        let denied = f.run(&["web-descriptor", name]);
        assert!(!denied.status.success(), "{denied:?}");
        assert!(denied.stdout.is_empty());
        assert!(!denied.stderr.is_empty());
    }
}

#[test]
fn web_build_rejects_unsupported_or_ambiguous_options_before_publication() {
    let f = Fixture::new("web-options");
    for args in [
        &["web-descriptor"][..],
        &["web-descriptor", "first", "second"],
        &["build", "--web"],
        &["build", "--web", "--output"],
        &["build", "--web", "--output", "site", "--web"],
        &["build", "--web", "--project", "a", "--project", "b"],
        &["build", "--web", "--output", "site", "--output", "other"],
        &["build", "--core", "--web", "--output", "site"],
        &["build", "--web", "--output", "site", "--allow", "all"],
    ] {
        let denied = f.run(args);
        assert!(!denied.status.success(), "{args:?}");
        assert!(denied.stdout.is_empty(), "{args:?}");
        assert!(
            String::from_utf8_lossy(&denied.stderr).contains("PE004"),
            "{args:?}"
        );
    }
    assert_eq!(f.0.read_dir().unwrap().count(), 0);
}

#[test]
fn web_unit_tests_are_import_free_and_initialization_preserves_existing_files() {
    let f = Fixture::new("web-tests");
    let init = f.run(&["init", "--web"]);
    assert!(init.status.success(), "{init:?}");
    let sample = fs::read(f.0.join("src/main.mb")).unwrap();
    assert!(!f.run(&["init", "--web"]).status.success());
    assert_eq!(fs::read(f.0.join("src/main.mb")).unwrap(), sample);
    let tests = f.run(&["test"]);
    assert!(tests.status.success(), "{tests:?}");
    assert!(String::from_utf8_lossy(&tests.stdout).contains("1 passed"));
    let build = ["build", "--tests", "--output", "pure.wasm"];
    let compiled = f.run(&build);
    assert!(compiled.status.success(), "{compiled:?}");
    let artifact = f.run(&["test", "pure.wasm"]);
    assert!(artifact.status.success(), "{artifact:?}");
    assert_eq!(artifact.stdout, tests.stdout);
    let original = fs::read(f.0.join("pure.wasm")).unwrap();
    let format = f.run(&["fmt", "--check"]);
    assert!(format.status.success(), "{format:?}");
    assert!(String::from_utf8_lossy(&format.stdout).contains("1 already formatted"));
    f.write(
        "src/bad.mb",
        "use ui; test fn call_host() { ui::padding(1, 2); }",
    );
    for args in [&["test"][..], &["check"], &["check", "--tests"], &build] {
        let blocked = f.run(args);
        assert!(!blocked.status.success(), "{args:?} {blocked:?}");
        assert!(
            String::from_utf8_lossy(&blocked.stderr).contains("import-free"),
            "{args:?} {blocked:?}"
        );
    }
    assert_eq!(original, fs::read(f.0.join("pure.wasm")).unwrap());
    f.write("src/ui.mb", "");
    let duplicate = f.run(&["check"]);
    assert!(!duplicate.status.success());
    assert!(String::from_utf8_lossy(&duplicate.stderr).contains("conflicts with Web SDK"));
    f.write("project.toml", "invalid manifest");
    let invalid = f.run(&["check"]);
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("PE002"));
}

#[test]
fn web_directory_selects_pure_tests_without_granting_browser_calls() {
    let f = Fixture::new("web-coverage");
    let init = f.run(&["init", "--web", "desk"]);
    assert!(init.status.success(), "{init:?}");
    for cmd in ["check", "test", "coverage"] {
        let out = f.run(&[cmd, "--project", "desk"]);
        assert!(out.status.success(), "{cmd}: {out:?}");
    }
    assert!(!f.run(&["profile", "--project", "desk"]).status.success());
    f.write(
        "desk/src/bad.mb",
        "use ui; test fn call_host() { ui::padding(1, 2); }",
    );
    let denied = f.run(&["coverage", "--project", "desk"]);
    assert!(!denied.status.success());
    assert!(
        String::from_utf8_lossy(&denied.stderr).contains("imports"),
        "{denied:?}"
    );
    assert!(denied.stdout.is_empty());
    f.write("desk/project.toml", "invalid manifest");
    assert!(!f.run(&["check", "--project", "desk"]).status.success());
}
