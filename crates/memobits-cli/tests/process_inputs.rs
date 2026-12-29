mod common;
use common::Fixture;
use std::process::{Command, Output};

fn project(mode: &str, body: &str) -> Fixture {
    let f = Fixture::new("process-inputs");
    f.write("project.toml",format!("[package]\nname='inputs'\n[host.cli]\nentry='main::main'\npermissions.{mode}=['args','env']\n"));
    f.write(
        "src/main.mb",
        format!("use host::cli::{{args, env}}; fn main() -> i32 {{ {body} }}"),
    );
    f
}
fn run(f: &Fixture, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_mb"))
        .current_dir(&f.0)
        .env("MB_DEMO", "héllo")
        .env("MB_HIDDEN", "secret")
        .env("MB_EMPTY", "")
        .args(args)
        .output()
        .unwrap()
}
fn check(o: Output, n: &str) {
    assert!(o.status.success(), "{o:?}");
    assert_eq!(
        String::from_utf8(o.stdout).unwrap().trim(),
        format!("Result: i32({n})")
    );
}
#[test]
fn required_inputs_are_scoped_and_preserve_empty_strings() {
    let f = project(
        "required",
        r#"
 if args::count() != 3 {return 1;}
 if !(args::get(0) ?? "x").starts_with("démo") {return 2;}
 if (args::get(1) ?? "x").len() != 0 {return 3;}
 if !(args::get(2) ?? "x").starts_with("--allow") {return 4;}
 if args::get(3).is_some() {return 5;}
 if !(env::get("MB_DEMO") ?? "x").starts_with("héllo") {return 6;}
 if (env::get("MB_EMPTY") ?? "x").len() != 0 {return 7;}
 if env::get("MB_HIDDEN").is_some() {return 8;}
 42"#,
    );
    let src = ["--project", "project.toml"];
    let grants = [
        "--allow",
        "all",
        "--allow-env",
        "MB_DEMO",
        "--allow-env",
        "MB_EMPTY",
        "--",
        "démo",
        "",
        "--allow",
    ];
    assert!(
        !run(&f, &[&["run"][..], &src, &["--allow", "all"]].concat())
            .status
            .success()
    );
    let build = f.run(&["build", "--core", "--project", "project.toml"]);
    assert!(build.status.success(), "{build:?}");
    for engine in ["wasmi", "wasmtime"] {
        if engine == "wasmtime" && !cfg!(feature = "wasmtime") {
            continue;
        }
        for target in [&src[..], &["target/cli/inputs.wasm"][..]] {
            check(
                run(
                    &f,
                    &[&["run", "--engine", engine][..], target, &grants].concat(),
                ),
                "42",
            );
        }
    }
}
#[test]
fn optional_inputs_have_independent_grants() {
    let f = project(
        "optional",
        r#"let n := try args::count() else e {return 1;}; let v := try env::get("MB_DEMO") else e {return 2;}; if v.is_some() {n as i32} else {0}"#,
    );
    for (flags, n) in [
        (&["--", "--allow", "all"][..], "1"),
        (&["--allow", "all"], "2"),
        (
            &[
                "--allow",
                "args",
                "--allow-env",
                "MB_DEMO",
                "--",
                "a",
                "b",
                "c",
            ],
            "3",
        ),
    ] {
        check(
            run(
                &f,
                &[&["run", "--project", "project.toml"][..], flags].concat(),
            ),
            n,
        );
    }
}

#[cfg(unix)]
#[test]
fn invalid_environment_values_fail_only_when_selected() {
    use std::os::unix::ffi::OsStringExt;
    let f = project("optional", "if env::Permission::env() {1} else {2}");
    let invoke = |name: &str| {
        Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&f.0)
            .env(
                "MB_BAD",
                std::ffi::OsString::from_vec(b"secret\xff".to_vec()),
            )
            .args(["run", "--allow-env", name])
            .output()
            .unwrap()
    };
    check(invoke("MB_MISSING"), "1");
    let bad = invoke("MB_BAD");
    assert!(!bad.status.success());
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(err.contains("UTF-8"), "{err}");
    assert!(!err.contains("secret"));
}

#[test]
fn fixed_memory_allows_counts_but_excludes_owned_text() {
    let f = Fixture::new("fixed-inputs");
    f.write("project.toml","[package]\nname='inputs'\n[host.cli]\nentry='main::main'\nallocator='fixed'\npermissions.required=['args']\n");
    f.write(
        "src/main.mb",
        "use host::cli::args; fn main() -> i32 {args::count() as i32}",
    );
    check(f.run(&["run", "--allow", "args", "--", "hello"]), "1");
    f.write(
        "src/main.mb",
        "use host::cli::args; fn main() -> i32 {if args::get(0).is_some() {1} else {0}}",
    );
    let output = f.run(&["build", "--core"]);
    assert!(!output.status.success());
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("get"),
        "{output:?}"
    );
}

#[test]
fn engine_flag_after_separator_is_guest_data() {
    let f = project(
        "required",
        r#"if (args::get(0) ?? "").starts_with("--engine") && args::count()==2 {42} else {0}"#,
    );
    check(
        run(
            &f,
            &[
                "run",
                "--allow",
                "all",
                "--allow-env",
                "MB_DEMO",
                "--",
                "--engine",
                "not-a-runner",
            ],
        ),
        "42",
    );
}

#[test]
fn cwd_is_opt_in_and_does_not_grant_other_environment_names() {
    let f = project(
        "required",
        r#"
        if args::count() != 0 { return 1; }
        if env::get("WORKDIR").is_none() { return 2; }
        if env::get("MB_HIDDEN").is_some() { return 3; }
        if (env::get("WORKDIR") ?? "").len() == 0 { return 4; }
        42
        "#,
    );
    check(
        run(
            &f,
            &[
                "run",
                "--project",
                "project.toml",
                "--allow",
                "args",
                "--allow-cwd",
                "WORKDIR",
            ],
        ),
        "42",
    );
    for (format, engine) in [
        ("--core", "wasmi"),
        ("--core", "wasmtime"),
        ("", "wasmtime"),
    ] {
        if engine == "wasmtime" && !cfg!(feature = "wasmtime") {
            continue;
        }
        let mut build = vec!["build", "--output", "cwd.wasm"];
        if !format.is_empty() {
            build.push(format);
        }
        let out = f.run(&build);
        assert!(out.status.success(), "{out:?}");
        check(
            run(
                &f,
                &[
                    "run",
                    "cwd.wasm",
                    "--engine",
                    engine,
                    "--allow",
                    "args",
                    "--allow-cwd",
                    "WORKDIR",
                ],
            ),
            "42",
        );
        assert!(!run(
            &f,
            &["run", "cwd.wasm", "--engine", engine, "--allow", "all"]
        )
        .status
        .success());
    }
    assert!(
        !run(&f, &["run", "--project", "project.toml", "--allow", "all"])
            .status
            .success()
    );
    assert!(!run(
        &f,
        &[
            "run",
            "--project",
            "project.toml",
            "--allow",
            "all",
            "--allow-cwd",
            "WORKDIR",
            "--allow-env",
            "WORKDIR"
        ]
    )
    .status
    .success());
}

#[test]
fn unsigned_artifact_display_does_not_consume_or_grant_guest_arguments() {
    let f = project(
        "required",
        r#"if (args::get(0) ?? "").starts_with("--display-unsigned") && args::count()==1 {-1} else {0}"#,
    );
    let flag = "--display-unsigned";
    for component in [false, true] {
        if component && !cfg!(feature = "wasmtime") {
            continue;
        }
        let file = if component {
            "numbers.component.wasm"
        } else {
            "numbers.wasm"
        };
        let mut build = vec!["build", "--output", file];
        if !component {
            build.push("--core");
        }
        assert!(run(&f, &build).status.success());
        let denied = run(&f, &["run", file, flag, "--", flag]);
        assert!(!denied.status.success());
        let output = run(
            &f,
            &[
                "run",
                file,
                flag,
                "--allow",
                "all",
                "--allow-env",
                "MB_DEMO",
                "--",
                flag,
            ],
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(output.stdout, b"Result: u32(4294967295)\n");
    }
}
