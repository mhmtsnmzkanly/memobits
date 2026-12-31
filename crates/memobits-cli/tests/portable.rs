//! Evaluate portable code independently of the application's console driver.
mod common;
use common::Fixture;

fn compare(name: &str, source: &str, modules: &[(&str, &str)], json: bool) {
    let f = Fixture::new(name);
    f.write("src/app.mb", source);
    for (module, content) in modules {
        f.write(format!("src/{module}.mb"), content);
    }
    for policy in [
        "allocator='fixed'\nfixed_heap_pages=1",
        "allocator='growable'",
    ] {
        let permissions = if json {
            "permissions.required=['console']"
        } else {
            ""
        };
        f.write("project.toml",format!("[package]\nname='portable'\n[host.cli]\nentry='app::main'\n{policy}\n{permissions}\n"));
        let build = f.run(&["build", "--core", "--output", "probe.wasm"]);
        assert!(build.status.success(), "{name} {policy} {build:?}");
        println!(
            "{name} {policy} bytes={}",
            std::fs::metadata(f.0.join("probe.wasm")).unwrap().len()
        );
        for engine in ["wasmi", "wasmtime"] {
            if engine == "wasmtime" && !cfg!(feature = "wasmtime") {
                continue;
            }
            let mut args = vec!["run", "--engine", engine, "probe.wasm"];
            if json {
                args.extend(["--allow", "console"]);
            }
            let run = f.run(&args);
            assert!(
                run.status.success() && run.stderr.is_empty(),
                "{name} {policy} {run:?}"
            );
            let output = String::from_utf8(run.stdout).unwrap();
            assert!(output.contains("i32(42)"), "{name} {output}");
            if json {
                let actual: String = serde_json::from_str(output.lines().next().unwrap()).unwrap();
                let controls: String = (0u8..32).map(char::from).collect();
                assert_eq!(actual, format!("{controls}\"\\é😀"));
            }
        }
    }
}

#[test]
fn json_string_controls_and_utf8_round_trip() {
    compare("json", include_str!("fixtures/portable/json.mb"), &[], true);
}

#[test]
fn calendar_codec_and_scheduler_work_under_both_policies() {
    compare(
        "date",
        r#"
use calendar;
fn main() -> i32 {
    assert(calendar::days_in_month(1900,2)==28);
    assert(calendar::days_in_month(2000,2)==29);
    assert(calendar::day_of_week(4294967295,12,31)==calendar::day_of_week(2095,12,31));
    42
}"#,
        &[
            (
                "calendar",
                include_str!("../../../examples/apps/cron/src/calendar.mb"),
            ),
            (
                "tables",
                include_str!("../../../examples/apps/cron/src/tables.mb"),
            ),
        ],
        false,
    );
    compare(
        "codec",
        r#"
use base64;
fn main() -> i32 {
    var encoded: base64::Buf = [0u8;64];
    var decoded: base64::Buf = [0u8;64];
    let text := "é😀";
    let n := try base64::encode(text.borrow(),encoded.share()) else {return 1;};
    let m := try base64::decode(encoded.borrow(),n,decoded.share()) else {return 2;};
    assert(m==text.len());
    loop i in 0u32..m { assert(decoded[i]==(text.byte_at(i) ?? 0)); }
    42
}"#,
        &[
            (
                "base64",
                include_str!("../../../examples/cryptography/libraries/encoding/src/base64.mb"),
            ),
            (
                "tables",
                include_str!("../../../examples/cryptography/libraries/encoding/src/tables.mb"),
            ),
        ],
        false,
    );
    compare(
        "algorithm",
        r#"
use algo;
fn main() -> i32 {
    let items: List<i32> = [4, 8, 9];
    let doubled := algo::map(items.borrow(),fn(v:i32) => 2 * v);
    algo::fold(doubled.borrow(),0,fn(n:i32,v:i32) => n+v)
}"#,
        &[
            (
                "algo",
                include_str!("../../../examples/apps/generic-scheduler/src/algo.mb"),
            ),
            (
                "heap",
                include_str!("../../../examples/apps/generic-scheduler/src/heap.mb"),
            ),
        ],
        false,
    );
}

#[test]
fn decimal_policy_and_checked_updates_use_ordinary_interfaces() {
    compare(
        "decimal",
        include_str!("fixtures/portable/decimal.mb"),
        &[],
        false,
    );
}

#[test]
fn portable_package_tests_run_in_cli() {
    check_package("portable", 99);
}

#[test]
fn task_tree_drives_typed_children_on_one_page() {
    check_fixed_probe("task-flow");
    check_fixed_probe("task-tree");
}

#[test]
fn unicode_package_and_fixed_client() {
    check_package("unicode", 4);
    check_fixed_probe("unicode-client");
}

fn check_package(name: &str, expected: usize) {
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("../memobits-core/{name}/project.toml"));
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_mb"))
        .args(["test", "--project"])
        .arg(manifest)
        .output()
        .unwrap();
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{output:?}"
    );
    assert!(
        String::from_utf8_lossy(&output.stdout).contains(&format!("{expected} passed; 0 failed")),
        "{output:?}"
    );
}

#[test]
fn owned_algorithms_release_allocations_in_a_fixed_instance() {
    let f = Fixture::new("portable-owned-stress");
    f.write("project.toml", "[package]\nname='owned-stress'\n[host.cli]\nentry='app::main'\nallocator='fixed'\nfixed_heap_pages=1\n");
    f.write(
        "src/app.mb",
        include_str!("fixtures/portable/owned_stress.mb"),
    );
    f.write(
        "src/algorithms.mb",
        include_str!("../../memobits-core/portable/src/algorithms.mb"),
    );
    f.write(
        "src/outcomes.mb",
        include_str!("../../memobits-core/portable/src/outcomes.mb"),
    );
    let build = f.run(&["build", "--core", "--output", "stress.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for engine in ["wasmi", "wasmtime"] {
        if engine == "wasmtime" && !cfg!(feature = "wasmtime") {
            continue;
        }
        let run = f.run(&["run", "--engine", engine, "stress.wasm"]);
        assert!(run.status.success() && run.stderr.is_empty(), "{run:?}");
        assert_eq!(run.stdout, b"Result: i32(42)\n");
    }
}

#[test]
fn portable_collection_imports_survive_fixed_heap_refusal() {
    for name in [
        "portable-collections",
        "dense-slots",
        "sparse-slots",
        "hash-growth",
    ] {
        check_fixed_probe(name);
    }
}

fn check_fixed_probe(name: &str) {
    let f = Fixture::new("portable-collections");
    let manifest = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../benchmarks")
        .join(name)
        .join("project.toml");
    let project = manifest.to_str().unwrap();
    let check = |args: &[&str]| {
        let run = f.run(args);
        assert!(run.status.success() && run.stderr.is_empty(), "{run:?}");
        assert_eq!(run.stdout, b"Result: Ok(i32(42))\n");
    };
    check(&["run", "--project", project]);
    let build = f.run(&[
        "build",
        "--core",
        "--project",
        project,
        "--output",
        "probe.wasm",
    ]);
    assert!(build.status.success(), "{build:?}");
    check(&["run", "--engine", "wasmi", "probe.wasm"]);
    if cfg!(feature = "wasmtime") {
        check(&["run", "--engine", "wasmtime", "probe.wasm"]);
        let build = f.run(&["build", "--project", project, "--output", "component.wasm"]);
        assert!(build.status.success(), "{build:?}");
        check(&["run", "component.wasm"]);
    }
}
