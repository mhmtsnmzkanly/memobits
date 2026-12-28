mod common;
use common::Fixture;
use std::env::consts::EXE_SUFFIX;
use std::fs;
use std::process::Command;

#[test]
fn doctor_uses_cli_help_and_checks_arguments() {
    let f = Fixture::new("doctor-help");
    let root = f.run(&["--help"]);
    for flag in ["--help", "-h"] {
        let output = f.run(&["doctor", flag]);
        assert!(output.status.success());
        assert_eq!(output.stdout, root.stdout);
    }
    for args in [&["doctor", "extra"][..], &["doctor", "--help", "extra"]] {
        let output = f.run(args);
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("PE004"));
    }
}

#[test]
fn detached_doctor_reports_optional_files_without_executing_them() {
    let f = Fixture::new("detached-doctor");
    let compiler = f.0.join(format!("mb{EXE_SUFFIX}"));
    fs::copy(env!("CARGO_BIN_EXE_mb"), &compiler).unwrap();
    let inspect = |path: &std::path::Path| {
        let output = Command::new(&compiler)
            .current_dir(&f.0)
            .env("PATH", path)
            .arg("doctor")
            .output()
            .unwrap();
        assert!(
            output.status.success() && output.stderr.is_empty(),
            "{output:?}"
        );
        String::from_utf8(output.stdout).unwrap()
    };
    let python = if cfg!(windows) {
        "python.exe"
    } else {
        "python3"
    };
    f.write(python, "#!/bin/sh\necho ran > python-called\n");
    let core = inspect(std::path::Path::new("."));
    assert!(core.contains("Engines: wasmi"));
    assert!(core.contains("Core: available through mb run"));
    assert!(core.contains("mb-runtime: missing"));
    assert!(core.contains("Web SDK: unavailable"));
    assert!(core.contains(&format!("missing {python}")));

    let runner = format!("mb-runtime{EXE_SUFFIX}");
    f.write(&runner, "#!/bin/sh\necho ran > runtime-called\n");
    f.write("share/memobits/web/platform/imports.toml", "");
    #[cfg(unix)]
    for name in [python, &runner] {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(f.0.join(name), fs::Permissions::from_mode(0o755)).unwrap();
    }
    let report = inspect(&f.0);
    assert!(report.contains("mb-runtime: present beside mb (version not verified)"));
    assert!(report.contains("Web SDK: incomplete"));
    assert!(report.contains("Python 3.8+ for Web builds: found"));
    assert!(!f.0.join("python-called").exists());
    assert!(!f.0.join("runtime-called").exists());
}
