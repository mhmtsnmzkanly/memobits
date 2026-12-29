mod common;
use common::Fixture;
use std::fs;
fn fixture() -> Fixture {
    let f = Fixture::new("split-debug");
    f.write(
        "project.toml",
        "[package]\nname='probe'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb","fn divide(d: i32) -> i32 { 42 / d }\nfn main() -> i32 { divide(0) }\ntest fn fails() { assert(false); }");
    f
}
fn success(f: &Fixture, args: &[&str]) {
    let output = f.run(args);
    assert!(output.status.success(), "{args:?} {output:?}");
}
#[test]
fn explicit_map_preserves_locations_on_fresh_cached_and_moved_artifacts() {
    for core in [true, false] {
        let f = fixture();
        let mut args = vec![
            "build",
            "--split-debug",
            "--output",
            "trial.wasm",
            "--cache-dir",
            "cache",
        ];
        if core {
            args.push("--core");
        }
        success(&f, &args);
        let wasm = f.0.join("trial.wasm");
        let debug = f.0.join("trial.wasm.debug");
        let data = fs::read(&wasm).unwrap();
        assert!(!data
            .windows(b"memobits.traps".len())
            .any(|w| w == b"memobits.traps"));
        let saved = fs::read(&debug).unwrap();
        fs::remove_file(&debug).unwrap();
        success(&f, &args);
        assert_eq!(fs::read(&debug).unwrap(), saved);
        fs::rename(&debug, f.0.join("private.map")).unwrap();
        for engine in ["wasmi", "wasmtime"] {
            if engine == "wasmi" && !core || engine == "wasmtime" && !cfg!(feature = "wasmtime") {
                continue;
            }
            let mut run = vec!["run", "trial.wasm", "--engine", engine];
            let plain = f.run(&run);
            assert!(!plain.status.success());
            assert!(!String::from_utf8_lossy(&plain.stderr).contains("main.mb:"));
            run.extend(["--debug-file", "private.map"]);
            let found = f.run(&run);
            assert!(!found.status.success());
            let text = String::from_utf8_lossy(&found.stderr);
            assert!(
                text.contains("main.mb:1:") && text.contains("division by zero"),
                "{text}"
            );
        }
        assert_eq!(fs::read(&wasm).unwrap(), data);
        f.write("src/main.mb", "fn main() -> i32 { 42 }");
        success(&f, &args);
        assert!(!f
            .run(&["run", "trial.wasm", "--debug-file", "private.map"])
            .status
            .success());
    }
}
#[test]
fn debug_neighbors_require_a_verified_pair_and_follow_clean() {
    let f = fixture();
    let args = ["build", "--core", "--split-debug"];
    success(&f, &args);
    let wasm = f.0.join(f.app_path());
    let debug = f.0.join(format!("{}.debug", f.app_path()));
    let valid = fs::read(&debug).unwrap();
    let old = fs::read(&wasm).unwrap();
    f.write(&debug, b"unrelated");
    assert!(!f.run(&args).status.success());
    assert_eq!(fs::read(&debug).unwrap(), b"unrelated");
    assert_eq!(fs::read(&wasm).unwrap(), old);
    assert!(!f
        .run(&["build", "--core", "--split-debug", "--strip"])
        .status
        .success());
    assert!(!f
        .run(&["run", &f.app_path(), "--debug-file", "missing"])
        .status
        .success());
    f.write(&debug, valid);
    success(&f, &["build", "--core", "--strip"]);
    assert!(!debug.exists());
    assert_eq!(fs::read(&wasm).unwrap(), old);
    success(&f, &args);
    success(&f, &["clean"]);
    assert!(!debug.exists());
}
#[test]
fn test_artifacts_use_explicit_locations() {
    let f = fixture();
    success(
        &f,
        &[
            "build",
            "--tests",
            "--split-debug",
            "--output",
            "suite.wasm",
        ],
    );
    let out = f.run(&["test", "suite.wasm", "--debug-file", "suite.wasm.debug"]);
    assert!(!out.status.success());
    assert!(
        format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
        .contains("main.mb:3:"),
        "{out:?}"
    );
    assert!(!f
        .run(&["test", "--debug-file", "suite.wasm.debug"])
        .status
        .success());
}

#[test]
fn clean_preflights_wit_before_removing_debug_locations() {
    let f = fixture();
    success(&f, &["build", "--split-debug"]);
    let side = f.0.join("target/cli/probe.component.wasm.debug");
    let original = fs::read(&side).unwrap();
    f.write("target/cli/probe.component.wit", "user edit");
    assert!(!f.run(&["clean"]).status.success());
    assert_eq!(fs::read(side).unwrap(), original);
}

#[cfg(unix)]
#[test]
fn plain_build_ignores_unrelated_debug_symlink() {
    let f = fixture();
    let link = f.0.join("a.wasm.debug");
    std::os::unix::fs::symlink("a.wasm.debug", &link).unwrap();
    success(&f, &["build", "--core", "--output", "a.wasm"]);
    assert!(!f
        .run(&["build", "--core", "--output", "a.wasm", "--split-debug"])
        .status
        .success());
    assert!(link.is_symlink());
}
