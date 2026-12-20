use super::{err, run_both, Fixture};

#[test]
fn primitive_reference_checks_and_execution_work_in_cli() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "access.mb",
        "fn update(x: share i32) { x += 1; } fn main() { var x := 1; update(x.share()); x + 1; }",
    );
    let output = f.run(&["ownership", "access.mb"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    f.write(
        "conflict.mb",
        "fn main() { var x := 1; let r := x.borrow(); x = 2; r + 1; }",
    );
    assert!(err(f.run(&["ownership", "conflict.mb"]), "BE005").contains("conflict.mb:1:"));
    f.write(
        "project.toml",
        r#"[package]
name = "references"
[host.cli]
entry = "main::main"
"#,
    );
    f.write(
        "src/main.mb",
        "fn update(x: share i32) { x += 1; } fn main() { var x := 1; update(x.share()); }",
    );
    let output = f.run(&["ownership-project"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = f.run(&["build", "--core"]);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    let artifact = f.run(&["run", &f.app_path()]);
    assert!(
        artifact.status.success(),
        "{}",
        String::from_utf8_lossy(&artifact.stderr)
    );
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn share_writes_are_visible_across_modules_in_source_and_artifact_runs() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        r#"[package]
name = "reference-result"
[host.cli]
entry = "main::main"
"#,
    );
    f.write(
        "src/math.mb",
        "pub fn update(value: share i32) { value += 2; }",
    );
    f.write(
        "src/main.mb",
        include_str!("../fixtures/cli/ownership/cross_module_share_main.mb"),
    );
    let source = f.run(&["run"]);
    assert!(
        source.status.success(),
        "{}",
        String::from_utf8_lossy(&source.stderr)
    );
    assert!(String::from_utf8_lossy(&source.stdout).contains("42"));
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
    assert_eq!(source.stdout, artifact.stdout);
}

#[test]
fn primitive_copy_runs_from_source_and_artifact_and_is_checked() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='copies'\n[host.cli]\nentry='app::main'\n",
    );
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/ownership/explicit_primitive_copy_swap.mb"),
    );
    assert!(out.contains("321"), "{out}");
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/ownership/explicit_boolean_copy.mb"),
    );
    assert!(out.contains('7'), "{out}");
    // Compile-time rejections.
    for (source, code) in [
        (
            "fn main() -> i32 { let a := [1, 2]; let b := a.copy(); 0 }",
            "TE017",
        ),
        (
            "fn main() -> i32 { let a := [1, 2]; let b := a; a[0] + b[0] }",
            "BE001",
        ),
        (
            "fn main() -> i32 { let a := [[1, 2], [3, 4]]; let x := a[1]; 0 }",
            "TE022",
        ),
    ] {
        f.write("src/app.mb", source);
        err(f.run(&["run"]), code);
    }
}

#[test]
fn implicit_primitive_copies_run_from_source_and_artifact() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='implicit'\n[host.cli]\nentry='app::main'\n",
    );
    let out = run_both(
        &f,
        include_str!("../fixtures/cli/ownership/implicit_primitive_copy.mb"),
    );
    // 4 + 4 + 6 + 300 + 4 + 6 + 4
    assert!(out.contains("328"), "{out}");
    // Implicit copies are reads: a live share still conflicts.
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/ownership/implicit_copy_live_share.mb"),
    );
    err(f.run(&["run"]), "BE005");
}

fn stack_project(f: &Fixture, build: &str, source: &str) {
    f.write(
        "project.toml",
        format!("[package]\nname='demo'\n[host.cli]\nentry='app::main'\n{build}"),
    );
    f.write("src/app.mb", source);
}

#[test]
fn build_stack_size_controls_frame_limits() {
    let f = Fixture::new("memobits-cli");
    let big = include_str!("../fixtures/cli/memory/large_stack_frame.mb");
    stack_project(&f, "", big);
    let text = err(f.run(&["run"]), "LE900");
    assert!(
        text.contains("1048576") && text.contains("[host.<name>].stack_size"),
        "{text}"
    );
    stack_project(&f, "stack_size = 4194304\n", big);
    let out = f.run(&["build", "--core"]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let grid = include_str!("../fixtures/cli/memory/nested_array_stack_frame.mb");
    stack_project(&f, "", grid);
    assert!(f.run(&["build", "--core"]).status.success());
}

#[test]
fn stack_exhaustion_is_a_distinct_runtime_error() {
    let f = Fixture::new("memobits-cli");
    let source = include_str!("../fixtures/cli/memory/recursive_stack_exhaustion.mb");
    stack_project(&f, "stack_size = 65536\n", source);
    let text = err(f.run(&["run"]), "RE008");
    assert!(text.contains("stack overflow"), "{text}");
    // A subsequent run of shallower work is unaffected.
    stack_project(
        &f,
        "stack_size = 65536\n",
        &source.replace("rec(100000)", "rec(3)"),
    );
    let out = f.run(&["run"]);
    assert!(
        String::from_utf8_lossy(&out.stdout).contains("Result: i32(6)"),
        "{out:?}"
    );
}

#[test]
fn invalid_build_settings_have_stable_codes() {
    let f = Fixture::new("memobits-cli");
    for value in ["0", "-16", "100", "4100", "999999999999"] {
        stack_project(&f, &format!("stack_size = {value}\n"), "pub fn main() {}");
        err(f.run(&["project"]), "PE007");
    }
    stack_project(&f, "stack_size = 'big'\n", "pub fn main() {}");
    err(f.run(&["project"]), "PE002");
    stack_project(&f, "stack = 4096\n", "pub fn main() {}");
    err(f.run(&["project"]), "PE002");
}

#[test]
fn run_fuel_options_control_the_execution_budget() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/memory/execution_fuel_budget.mb"),
    );
    let default = f.run(&["run"]);
    assert!(default.status.success(), "{default:?}");
    assert_eq!(
        String::from_utf8(default.stdout).unwrap(),
        "Result: i32(100000)\n"
    );
    let build = f.run(&["build", "--core", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert_eq!(
        String::from_utf8(f.run(&["run", "app.wasm"]).stdout).unwrap(),
        "Result: i32(100000)\n"
    );

    for args in [
        &["run", "--fuel", "1000"][..],
        &["run", "app.wasm", "--fuel", "1000"],
    ] {
        let text = err(f.run(args), "RE006");
        assert!(text.contains("--fuel"), "{text}");
    }
    for args in [
        &["run", "--fuel", "100000000"][..],
        &["run", "--no-fuel-limit"],
        &["run", "app.wasm", "--fuel", "100000000"],
        &["run", "app.wasm", "--no-fuel-limit"],
    ] {
        let out = f.run(args);
        assert_eq!(
            String::from_utf8(out.stdout).unwrap(),
            "Result: i32(100000)\n",
            "{args:?}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    for args in [
        &["run", "--fuel"][..],
        &["run", "--fuel", "0"],
        &["run", "--fuel", "-5"],
        &["run", "--fuel", "1.5"],
        &["run", "--fuel", "abc"],
        &["run", "--fuel", "1", "--fuel", "2"],
        &["run", "--fuel", "1", "--no-fuel-limit"],
        &["run", "--no-fuel-limit", "--no-fuel-limit"],
        &["run", "app.wasm", "--fuel", "0"],
        &["run", "app.wasm", "--fuel"],
        &["run", "app.wasm", "--no-fuel-limit", "--fuel", "5"],
    ] {
        err(f.run(args), "PE004");
    }
}

#[test]
fn deep_recursion_with_frame_arrays_reports_stack_overflow_not_fuel() {
    let f = Fixture::new("memobits-cli");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='app::main'\n",
    );
    f.write(
        "src/app.mb",
        include_str!("../fixtures/cli/memory/deep_recursive_array_frames.mb"),
    );
    let text = err(f.run(&["run"]), "RE008");
    assert!(!text.contains("RE006"), "{text}");
    assert!(text.contains("stack overflow"), "{text}");
}
