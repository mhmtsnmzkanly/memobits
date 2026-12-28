mod common;
use common::Fixture;
use std::fs;

fn project(source: &str) -> Fixture {
    let f = Fixture::new("pgo");
    f.write(
        "project.toml",
        include_str!("../../../benchmarks/task-flow/project.toml"),
    );
    f.write("src/main.mb", source);
    f
}

fn ok(f: &Fixture, args: &[&str]) -> String {
    let out = f.run(args);
    assert!(out.status.success(), "{args:?} {out:?}");
    String::from_utf8(out.stderr).unwrap()
}

fn fail(f: &Fixture, args: &[&str], error: &str) {
    let out = f.run(args);
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains(error),
        "{args:?} {out:?}"
    );
}

#[test]
fn training_changes_a_cost_decision_and_keeps_public_artifacts_clean() {
    let source = include_str!("../../../benchmarks/optimizer/repeat.mb")
        .replace("    Ok(42)", "    assert(pad(1) == 257);\n    Ok(42)")
        + "fn pad(x:i32)->i32 { var n := x;\n"
        + &"n += 1;\n".repeat(256)
        + "n }\n";
    let f = project(&source);
    let train = ["build", "--profile-generate", "counts"];
    ok(&f, &train);
    assert!(!f.0.join("target").exists());
    let read = |name: &str| fs::read(f.0.join(name)).unwrap();
    let profile = read("counts");
    assert!(profile[40..profile.len() - 32]
        .as_chunks::<8>()
        .0
        .iter()
        .any(|n| *n == 513u64.to_le_bytes()));
    assert!(!f.run(&train).status.success());
    assert_eq!(read("counts"), profile);
    let args = [
        "build",
        "--core",
        "--optimize",
        "--explain-optimizations",
        "--cache-dir",
        "cache",
        "--output",
        "app.wasm",
        "--profile-use",
        "counts",
    ];
    let log = ok(&f, &args[..8]);
    assert!(log.contains("ReuseScalar: skipped"), "{log}");
    let plain = read("app.wasm");
    let log = ok(&f, &args);
    assert!(
        log.contains("PGO:") && log.contains("ReuseScalar: applied"),
        "{log}"
    );
    let hot = read("app.wasm");
    ok(
        &f,
        &[
            "build",
            "--core",
            "--optimize",
            "--profile-use",
            "counts",
            "--output",
            "clean.wasm",
        ],
    );
    assert_eq!(hot, read("clean.wasm"));
    assert!(hot.len() < plain.len());
    assert!(!hot
        .windows(b"__mb_training".len())
        .any(|s| s == b"__mb_training"));
    assert!(ok(&f, &args).contains("exact artifact hit"));
    let check = |a: &[&str]| {
        let run = f.run(a);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, b"Result: Ok(i32(42))\n");
    };
    check(&["run", "app.wasm"]);
    if cfg!(feature = "wasmtime") {
        check(&["run", "--engine", "wasmtime", "app.wasm"]);
        ok(
            &f,
            &[
                "build",
                "--optimize",
                "--profile-use",
                "counts",
                "--output",
                "component.wasm",
            ],
        );
        check(&["run", "component.wasm"]);
    }
    f.write("counts", &profile[..profile.len() - 1]);
    fail(&f, &args, "damaged");
    f.write("counts", &profile);
    f.write("src/main.mb", source.replace("pad(1)", "pad(2)"));
    fail(&f, &args, "stale");
    f.write("src/main.mb", &source);
    assert!(ok(&f, &args).contains("exact artifact hit"));
    assert!(!ok(&f, &args[..8]).contains("exact artifact hit"));
    assert_eq!(plain, read("app.wasm"));
}

#[test]
fn profiles_are_bounded_and_never_overwritten_by_publication() {
    let f = project("fn main()->i32 { 42 }");
    ok(&f, &["build", "--profile-generate", "p"]);
    let path = f.0.join("p");
    let saved = fs::read(&path).unwrap();
    for dest in ["p", "new/../p"] {
        fail(
            &f,
            &[
                "build",
                "--optimize",
                "--profile-use",
                "p",
                "--output",
                dest,
            ],
            "conflicts",
        );
        assert_eq!(saved, fs::read(&path).unwrap());
    }
    f.write("memobits-v1.bodies", &saved);
    fail(
        &f,
        &[
            "build",
            "--optimize",
            "--profile-use",
            "memobits-v1.bodies",
            "--cache-dir",
            "tmp/..",
        ],
        "conflicts",
    );
    fail(&f, &["build", "--profile-use", "p"], "requires");
    fail(
        &f,
        &["build", "--profile-generate", "x", "--cache-dir", "cache"],
        "profile-generate",
    );
    fail(
        &f,
        &[
            "build",
            "--profile-generate",
            "x",
            "--profile-generate",
            "y",
        ],
        "profile-generate",
    );
    fs::File::create(&path).unwrap().set_len(3_000_000).unwrap();
    fail(
        &f,
        &["build", "--optimize", "--profile-use", "p"],
        "damaged",
    );
    f.write("src/main.mb", "fn main()->i32 { let n := 0; 42 / n }");
    fail(
        &f,
        &["build", "--profile-generate", "bad"],
        "training failed",
    );
    assert!(!f.0.join("bad").exists());
}

#[test]
fn edited_callee_and_damaged_plan_match_clean_builds() {
    let f = project("");
    let build = |op: &str| {
        f.write("src/main.mb",format!("fn below(x:i32,y:i32)->bool {{ x {op} y }} fn main()->i32 {{ var n := 0; loop i in 0..100 {{ if below(i,42) {{ n += 1; }} }} n }}"));
        let log = ok(
            &f,
            &[
                "build",
                "--core",
                "--optimize",
                "--explain-optimizations",
                "--cache-dir",
                "cache",
                "--output",
                "warm.wasm",
            ],
        );
        ok(
            &f,
            &["build", "--core", "--optimize", "--output", "cold.wasm"],
        );
        let read = |s: &str| fs::read(f.0.join(s)).unwrap();
        assert_eq!(read("warm.wasm"), read("cold.wasm"));
        (log, read("warm.wasm"))
    };
    let (_, a) = build("<");
    let (log, b) = build(">");
    assert_ne!(a, b);
    assert!(
        log.contains("Optimization cache:") && !log.contains("Optimization cache: 0 hits"),
        "{log}"
    );
    let path = f.0.join("cache/memobits-v1.bodies");
    let mut bytes = fs::read(&path).unwrap();
    let pos = bytes.windows(8).position(|v| v == b"MBPLAN01").unwrap();
    // A valid plan from another compiler is ineligible independently of its checksum.
    bytes[pos - 1] ^= 1;
    fs::write(&path, bytes).unwrap();
    let (log, c) = build("<");
    assert!(log.contains("Optimization cache: 0 hits"), "{log}");
    assert_eq!(a, c);
    let mut bytes = fs::read(&path).unwrap();
    let pos = bytes.windows(8).position(|v| v == b"MBPLAN01").unwrap();
    bytes[pos + 10] ^= 1;
    fs::write(path, bytes).unwrap();
    let (log, d) = build(">");
    assert!(log.contains("Optimization cache: 0 hits"), "{log}");
    assert_eq!(b, d);
}

#[test]
fn recursive_owner_cleanup_keeps_its_own_globals_during_training() {
    let f = project(include_str!("../../../examples/apps/tree/src/main.mb"));
    f.write(
        "src/tree.mb",
        include_str!("../../../examples/apps/tree/src/tree.mb"),
    );
    ok(&f, &["build", "--profile-generate", "tree.prof"]);
    ok(
        &f,
        &[
            "build",
            "--core",
            "--optimize",
            "--profile-use",
            "tree.prof",
            "--output",
            "tree.wasm",
        ],
    );
    let run = f.run(&["run", "tree.wasm"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: i32(3235)\n");
}

#[test]
fn report_ranks_the_exact_revision_without_retraining_or_creating_output() {
    let source = "fn price(x:i32)->i32 { x + 1 } fn main()->i32 { price(price(40)) }";
    let f = project(source);
    ok(&f, &["build", "--profile-generate", "counts"]);
    let bytes = fs::read(f.0.join("counts")).unwrap();
    let args = ["build", "--profile-report", "counts"];
    let result = f.run(&args);
    assert!(result.status.success(), "{result:?}");
    assert_eq!(f.run(&args).stdout, result.stdout);
    let json: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    let functions = json["functions"].as_array().unwrap();
    assert_eq!(functions.len(), 2);
    assert_eq!(functions[0]["name"], "price");
    assert_eq!(functions[0]["calls"], "2");
    assert_eq!(functions[1]["calls"], "1");
    let end = functions[0]["end"].as_u64().unwrap() as usize;
    assert_eq!(&source[..end], "fn price(x:i32)->i32 { x + 1 }");
    for flag in ["--optimize", "--lib", "--tests"] {
        fail(
            &f,
            &["build", "--profile-report", "counts", flag],
            "profile-report",
        );
    }
    f.write("src/main.mb", source.replace("40", "41"));
    fail(&f, &args, "stale profile");
    assert_eq!(fs::read(f.0.join("counts")).unwrap(), bytes);
    f.write("counts", &bytes[1..]);
    fail(&f, &args, "damaged");
    assert!(!f.0.join("target").exists());
}
