mod common;
use common::Fixture;
use memobits_project::Lockfile;
use serde_json::{json, Value};
use std::fs;

const APP: &str = "[package]\nname='app'\n[host.cli]\nentry='main::main'\n";
const LIB: &str = "[package]\nname='lib'\nversion='1'\n[exports]\nanswer='api::answer'\n";
const EDGE: &str = "[dependencies.helper]\ntype='source'\npath='lib'\nimport=[]\n";

fn fixture() -> Fixture {
    let f = Fixture::new("mb-lock-review");
    f.write("project.toml", format!("{APP}{EDGE}"));
    f.write("src/main.mb", "fn main()->i32 { 42 }");
    f.write("lib/project.toml", LIB);
    f.write("lib/src/api.mb", "pub fn answer()->i32 { 42 }");
    f
}

fn review(f: &Fixture) -> Value {
    let path = f.0.join("memobits.lock");
    let original = fs::read(&path).ok();
    let output = f.run(&["lock", "--diff"]);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    assert!(output.stdout.ends_with(b"\n"));
    assert_eq!(
        output.stdout,
        f.run(&["lock", "--diff", "--project", "project.toml"])
            .stdout
    );
    assert_eq!(fs::read(path).ok(), original);
    assert!(!f.0.join("target").exists());
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn missing_unchanged_and_input_only_changes_are_distinct() {
    let f = fixture();
    let first = review(&f);
    assert_eq!(first["status"], "missing");
    assert_eq!(first["root"]["before"], Value::Null);
    assert_eq!(first["root"]["after"]["name"], "app");
    assert_eq!(first["packages"].as_array().unwrap().len(), 2);
    assert_eq!(first["dependencies"][0]["after"]["alias"], "helper");
    assert!(!f.run(&["lock", "--check"]).status.success());
    assert!(f.run(&["lock"]).status.success());
    assert_eq!(
        review(&f),
        json!({
            "format_version":2, "status":"unchanged", "root":null,
            "packages":[], "dependencies":[], "noncanonical_order":[]
        })
    );
    f.write("lib/src/api.mb", "pub fn answer()->i32 { 43 }");
    let changed = review(&f);
    assert_eq!(changed["status"], "changed");
    assert_eq!(changed["packages"].as_array().unwrap().len(), 1);
    let delta = &changed["packages"][0];
    assert_eq!(delta["after"]["identity"]["name"], "lib");
    assert_ne!(
        delta["before"]["inputs_sha256"],
        delta["after"]["inputs_sha256"]
    );
    assert_eq!(changed["dependencies"], json!([]));
    assert!(!f.run(&["lock", "--check"]).status.success());
}

#[test]
fn version_placement_import_and_edge_removal_are_visible() {
    let f = fixture();
    assert!(f.run(&["lock"]).status.success());
    f.write(
        "lib/project.toml",
        LIB.replace("version='1'", "version='2'"),
    );
    f.write(
        "project.toml",
        format!(
            "{APP}{}external=true\n",
            EDGE.replace("import=[]", "import=['api::answer']")
        ),
    );
    let diff = review(&f);
    let edge = &diff["dependencies"][0];
    assert_eq!(edge["before"]["target"]["version"], "1");
    assert_eq!(edge["after"]["target"]["version"], "2");
    assert_eq!(edge["after"]["imports"], json!(["api::answer"]));
    assert_eq!(edge["before"]["memory"], "internal");
    assert_eq!(edge["after"]["memory"], "isolated");
    assert_eq!(edge["after"]["external"], true);
    assert_eq!(diff["packages"][1]["before"]["identity"]["version"], "1");
    assert_eq!(diff["packages"][1]["after"], Value::Null);
    assert_eq!(diff["packages"][2]["after"]["identity"]["version"], "2");
    f.write("project.toml", APP);
    let removed = review(&f);
    assert_eq!(removed["dependencies"][0]["before"]["alias"], "helper");
    assert_eq!(removed["dependencies"][0]["after"], Value::Null);
}

#[test]
fn reordered_records_are_reported_and_ambiguous_or_malformed_locks_fail_closed() {
    let f = fixture();
    assert!(f.run(&["lock"]).status.success());
    let path = f.0.join("memobits.lock");
    let mut lock = Lockfile::decode(&fs::read_to_string(&path).unwrap()).unwrap();
    lock.packages.reverse();
    f.write("memobits.lock", lock.encode().unwrap());
    let order = review(&f);
    assert_eq!(order["status"], "changed");
    assert_eq!(order["noncanonical_order"], json!(["packages"]));
    assert!(!f.run(&["lock", "--check"]).status.success());
    lock.dependencies.push(lock.dependencies[0].clone());
    for contents in [lock.encode().unwrap(), "[broken".into()] {
        f.write("memobits.lock", &contents);
        let failed = f.run(&["lock", "--diff"]);
        assert!(!failed.status.success());
        assert!(failed.stdout.is_empty());
        assert!(!failed.stderr.is_empty());
        assert_eq!(fs::read_to_string(&path).unwrap(), contents);
    }
}

#[test]
fn deps_why_selects_exact_paths_across_versions_and_aliases_without_writes() {
    let f = fixture();
    f.write(
        "project.toml",
        format!(
            "{APP}{EDGE}
[dependencies.via]
type='source'
path='bridge'
import=[]
[dependencies.other]
type='source'
path='unrelated'
import=[]
[dependencies.newer]
type='source'
path='v2'
import=[]
"
        ),
    );
    for (dir, manifest) in [
        (
            "bridge",
            format!(
                "{}{}",
                LIB.replace("name='lib'", "name='bridge'"),
                EDGE.replace("helper", "nested")
                    .replace("path='lib'", "path='../lib'")
            ),
        ),
        ("unrelated", LIB.replace("name='lib'", "name='extra'")),
        ("v2", LIB.replace("version='1'", "version='2'")),
    ] {
        f.write(format!("{dir}/project.toml"), manifest);
        f.write(format!("{dir}/src/api.mb"), "pub fn answer()->i32 { 42 }");
    }
    let query = |name: &str| {
        let out = f.run(&["deps", "--why", name]);
        assert!(out.status.success(), "{out:?}");
        assert!(out.stderr.is_empty());
        assert_eq!(
            out.stdout,
            f.run(&["deps", "--project", "project.toml", "--why", name])
                .stdout
        );
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let all = query("lib");
    assert_eq!(all["root"]["name"], "app");
    assert_eq!(all["query"], "lib");
    assert_eq!(
        all["matches"],
        json!([{"name":"lib","version":"1"},{"name":"lib","version":"2"}])
    );
    let aliases = |report: &Value| {
        report["dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .map(|e| e["alias"].as_str().unwrap().to_owned())
            .collect::<Vec<_>>()
    };
    assert_eq!(aliases(&all), ["helper", "newer", "via", "nested"]);
    assert!(!f.0.join("memobits.lock").exists());
    f.write("memobits.lock", "stale lock");
    assert_eq!(aliases(&query("nested")), ["via", "nested"]);
    assert_eq!(aliases(&query("helper")), ["helper"]);
    assert_eq!(
        fs::read_to_string(f.0.join("memobits.lock")).unwrap(),
        "stale lock"
    );
    assert!(!f.0.join("target").exists());
}

#[test]
fn deps_why_rejects_missing_duplicate_malformed_and_unknown_names() {
    let f = fixture();
    for args in [
        &["deps", "--why"][..],
        &["deps", "--why", ""],
        &["deps", "--why", "--project", "project.toml"],
        &["deps", "--why", "lib", "--why", "helper"],
        &["deps", "--why", "../lib"],
        &["deps", "--why", "typo"],
        &["lock", "--why", "lib"],
    ] {
        let out = f.run(args);
        assert!(!out.status.success(), "{args:?}");
        assert!(out.stdout.is_empty());
        assert!(!out.stderr.is_empty());
    }
    assert!(!f.0.join("memobits.lock").exists());
}

#[test]
fn deps_why_accepts_a_leading_hyphen_in_a_package_name() {
    let f = fixture();
    f.write("lib/project.toml", LIB.replace("name='lib'", "name='-lib'"));
    let out = f.run(&["deps", "--why", "-lib"]);
    assert!(out.status.success(), "{out:?}");
    let report: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(report["matches"][0]["name"], "-lib");
}
