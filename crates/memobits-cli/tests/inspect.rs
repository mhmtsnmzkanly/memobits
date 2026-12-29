mod common;
use common::Fixture;
use serde_json::Value;

fn fixture() -> Fixture {
    let f = Fixture::new("inspection");
    f.write(
        "project.toml",
        "[package]\nname='inspect'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        r#"fn next(n: i32) -> i32 {
    if n < 0 {
        return 0;
    }
    n + 1
}
fn main() -> i32 {
    let n := 41;
    next(n)
}
test fn positive() {
    assert(next(41) == 42);
}
"#,
    );
    f
}

#[test]
fn debug_break_step_and_continue_one_execution() {
    let f = fixture();
    let output = f.run_with_stdin(
        &["debug", "--break", "main:8"],
        b"stats\ns\nbreak main:5\nc\nclear\nc\n",
    );
    let text = String::from_utf8(output.stdout).unwrap();
    assert!(output.status.success(), "{text} {:?}", output.stderr);
    assert!(
        text.contains("Stopped main:8") && text.contains("let n := 41;"),
        "{text}"
    );
    assert!(
        text.contains("Stopped main:9") && text.contains("Stopped main:5"),
        "{text}"
    );
    assert_eq!(text.matches("Stopped ").count(), 3, "{text}");
    assert!(text.contains("Completed ") && text.contains("linear bytes"));
    for input in [&b"quit\n"[..], b""] {
        let output = f.run_with_stdin(&["debug"], input);
        assert!(output.status.success());
        assert!(String::from_utf8_lossy(&output.stdout).contains("Session closed"));
    }
    assert!(!f.run(&["debug", "--break", "main:256"]).status.success());
    assert!(!f.0.join("target").exists());
}

#[test]
fn coverage_includes_missed_branch_and_keeps_failures() {
    let f = fixture();
    let output = f.run(&["coverage"]);
    assert!(output.status.success(), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["scope"], "reachable_probe_lines");
    assert_eq!(report["runs"][0]["name"], "main::positive");
    let lines = report["lines"].as_array().unwrap();
    assert!(
        lines.iter().any(|l| l["line"] == 3 && l["hits"] == 0),
        "{report}"
    );
    assert!(lines.iter().any(|l| l["line"] == 5 && l["hits"] != 0));
    assert!(!lines.iter().any(|l| l["line"] == 8));
    f.write("src/fail.mb", "test fn fail() { assert(false); }");
    let output = f.run(&["coverage"]);
    assert!(!output.status.success());
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(report["complete"], false);
    assert!(report["runs"][0]["error"]
        .as_str()
        .unwrap()
        .contains("fail:1"));
    assert!(report["runs"][1]["error"].is_null());
}

#[test]
fn profile_accounts_for_cpu_and_pages_without_publishing_hooks() {
    let f = fixture();
    f.write(
        "src/main.mb",
        r#"fn main() -> u32 {
        var rows: List<u32> = [];
        assert(rows.try_reserve(90000));
        rows.capacity()
    }"#,
    );
    let output = f.run(&["profile"]);
    assert!(output.status.success(), "{output:?}");
    let report: Value = serde_json::from_slice(&output.stdout).unwrap();
    let run = &report["runs"][0];
    let lines = report["lines"].as_array().unwrap();
    let sum = |field: &str| {
        lines
            .iter()
            .map(|l| l[field].as_u64().unwrap())
            .sum::<u64>()
    };
    let growth = run["final_bytes"].as_u64().unwrap() - run["initial_bytes"].as_u64().unwrap();
    assert!(growth >= 65536);
    assert_eq!(sum("growth_bytes"), growth);
    assert_eq!(sum("hits"), report["events"]);
    if cfg!(target_os = "linux") {
        assert!(sum("thread_cpu_ns") <= run["thread_cpu_ns"].as_u64().unwrap());
    } else {
        assert!(run["thread_cpu_ns"].is_null());
    }
    assert!(!f.0.join("target").exists());
    assert!(f
        .run(&["build", "--core", "--output", "out.wasm"])
        .status
        .success());
    let wasm = std::fs::read(f.0.join("out.wasm")).unwrap();
    for name in ["memobits:debug", "__mb_debug_memory"] {
        assert!(!wasm.windows(name.len()).any(|s| s == name.as_bytes()));
    }
}

#[test]
fn inspection_denies_grants_bad_options_and_exhaustion() {
    let f = fixture();
    for args in [
        &["debug", "--allow", "console"][..],
        &["profile", "--fuel", "1"],
        &["coverage", "--fuel", "0"],
        &["profile", "--fuel", "100000001"],
        &["coverage", "--no-fuel-limit"],
        &["profile", "--break", "main:7"],
    ] {
        assert!(!f.run(args).status.success(), "{args:?}");
    }
    f.write("src/main.mb", "fn main() { loop {} }");
    assert!(!f.run(&["profile", "--fuel", "1000"]).status.success());
    assert!(!f.run(&["coverage"]).status.success());
    f.write(
        "src/main.mb",
        "use host::cli::io; fn main() { io.write_i32(7); }",
    );
    let out = f.run(&["profile"]);
    assert!(!out.status.success());
    assert!(out.stdout.is_empty());
    f.write("project.toml","[package]\nname='inspect'\n[host.cli]\nentry='main::main'\n[host.cli.permissions]\nrequired=['console']\n");
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let denied = f.run(&["profile"]);
    assert!(!denied.status.success());
    assert!(
        String::from_utf8_lossy(&denied.stderr).contains("console"),
        "{denied:?}"
    );
}
