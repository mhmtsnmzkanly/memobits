mod common;
use common::Fixture;

#[test]
fn persistent_bodies_match_cold_output_across_processes() {
    let f = Fixture::new("body-cache");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    let build = |expected: &str| {
        let run = f.run(&[
            "build",
            "--core",
            "--cache-dir",
            "cache",
            "--output",
            "warm.wasm",
        ]);
        assert!(
            run.status.success() && String::from_utf8_lossy(&run.stderr).contains(expected),
            "{run:?}"
        );
        let cold = f.run(&["build", "--core", "--output", "cold.wasm"]);
        assert!(cold.status.success(), "{cold:?}");
        let read = |path: &str| std::fs::read(f.0.join(path)).unwrap();
        assert_eq!(read("warm.wasm"), read("cold.wasm"));
    };
    let edit = |n: i32| {
        f.write(
            "src/main.mb",
            format!("fn add(n:i32) -> i32 {{ n + 1 }} fn main() -> i32 {{ add({n}) }}"),
        )
    };
    edit(40);
    build("0/2");
    build("2/2");
    edit(41);
    build("1/2");
    f.write("cache/memobits-v1.bodies", b"truncated");
    build("0/2");
    f.write("src/main.mb", "fn main() -> i32 { false }");
    assert!(!f
        .run(&["build", "--core", "--cache-dir", "cache"])
        .status
        .success());
}

#[test]
fn exact_hits_require_resources_policy_and_output_mode_to_match() {
    let f = Fixture::new("cache-keys");
    let profile = |pages| {
        f.write("project.toml",format!("[package]\nname='sample'\n[host.cli]\nentry='main::main'\nallocator='fixed'\nfixed_heap_pages={pages}\n"))
    };
    profile(1);
    f.write(
        "src/main.mb",
        r#"fn main()->i32 { let data := embed_bytes("item"); (data.byte_at(0) ?? 0) as i32 }"#,
    );
    let build = |opts: &[&str], hit| {
        let mut args = vec!["build", "--output", "fresh.wasm"];
        args.extend_from_slice(opts);
        let cold = f.run(&args);
        assert!(cold.status.success(), "{cold:?}");
        args[2] = "restored.wasm";
        args.extend(["--cache-dir", "local"]);
        let cached = f.run(&args);
        assert!(cached.status.success(), "{cached:?}");
        assert_eq!(
            String::from_utf8_lossy(&cached.stderr).contains("Build cache hit"),
            hit,
            "{cached:?}"
        );
        let read = |file: &str| std::fs::read(f.0.join(file)).unwrap();
        assert_eq!(read("fresh.wasm"), read("restored.wasm"));
    };
    for data in ["a", "b"] {
        f.write("item", data);
        build(&["--core"], false);
        build(&["--core"], true);
    }
    profile(2);
    build(&["--core"], false);
    build(&["--core", "--strip"], false);
    build(&["--core", "--strip"], true);
    build(&[], false);
    build(&[], true);
    std::fs::remove_file(f.0.join("item")).unwrap();
    assert!(!f.run(&["build", "--cache-dir", "local"]).status.success());
}

#[test]
fn edited_builds_check_declarations_and_reuse_only_matching_ir() {
    let f = Fixture::new("edited-builds");
    f.write(
        "project.toml",
        "[package]\nname='edited'\n[host.cli]\nentry='main::main'\n",
    );
    let check = |signature: &str, expr: &str, valid: bool, reuse: bool| {
        f.write("src/main.mb",format!("fn id<T>(n:T)->T {{ n }} fn value(x:{signature})->{signature} {{ id(x) }} fn caller(x:i32)->i32 {{ value(x) }} fn main()->i32 {{ {expr} }}"));
        let cold = f.run(&["build", "--core", "--output", "cold.wasm"]);
        let warm = f.run(&[
            "build",
            "--cache-dir",
            "cache",
            "--core",
            "--output",
            "warm.wasm",
        ]);
        assert_eq!(warm.status.success(), valid, "{warm:?}");
        assert_eq!(warm.status.success(), cold.status.success());
        if valid {
            let read = |file: &str| std::fs::read(f.0.join(file)).unwrap();
            assert_eq!(read("cold.wasm"), read("warm.wasm"));
        } else {
            assert_eq!(cold.stderr, warm.stderr);
        }
        assert_eq!(
            String::from_utf8_lossy(&warm.stderr).contains("Checked bodies reused: 1"),
            reuse,
            "{warm:?}"
        );
    };
    check("i32", "caller(10)", true, false);
    check("i32", "caller(42)", true, true);
    check("u32", "caller(42)", false, false);
    check("i32", "caller(true)", false, false);
    check(
        "i32",
        r#"{ let a := "x".concat("y"); let b := a; caller(a.len() as i32) }"#,
        false,
        false,
    );
    check("i32", "caller(100)", true, true);
    let path = f.0.join("cache/memobits-v1.bodies");
    let mut data = std::fs::read(&path).unwrap();
    *data.last_mut().unwrap() ^= 1;
    std::fs::write(path, data).unwrap();
    check("i32", "caller(101)", true, false);
}

#[test]
fn edited_interpolation_cannot_retarget_an_unchanged_call() {
    let f = Fixture::new("cache-interpolation");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    for prefix in ["abc", "xyz", "abc"] {
        f.write(
            "src/main.mb",
            format!(
                r#"
            fn first(x:i32)->string {{ "abc{{x}}" }}
            fn second(x:i32)->string {{ "{prefix}{{x}}" }}
            fn main()->i32 {{ if first(1).starts_with("abc") && second(1).starts_with("xyz") {{ 42 }} else {{ 0 }} }}
        "#
            ),
        );
        let cold = f.run(&["build", "--core", "--output", "cold.wasm"]);
        let warm = f.run(&[
            "build",
            "--core",
            "--cache-dir",
            "cache",
            "--output",
            "warm.wasm",
        ]);
        assert!(cold.status.success(), "{cold:?}");
        assert!(warm.status.success(), "{warm:?}");
        assert_eq!(
            std::fs::read(f.0.join("cold.wasm")).unwrap(),
            std::fs::read(f.0.join("warm.wasm")).unwrap()
        );
    }
}

#[test]
fn damaged_sections_and_oversized_files_fall_back_independently() {
    let f = Fixture::new("cache-sections");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    let build = |n| {
        f.write(
            "src/main.mb",
            format!("fn add(n:i32)->i32 {{ n + 1 }} fn main()->i32 {{ add({n}) }}"),
        );
        let run = f.run(&[
            "build",
            "--core",
            "--cache-dir",
            "cache",
            "--output",
            "warm.wasm",
        ]);
        assert!(run.status.success(), "{run:?}");
        let cold = f.run(&["build", "--core", "--output", "cold.wasm"]);
        assert!(cold.status.success(), "{cold:?}");
        assert_eq!(
            std::fs::read(f.0.join("cold.wasm")).unwrap(),
            std::fs::read(f.0.join("warm.wasm")).unwrap()
        );
        String::from_utf8(run.stderr).unwrap()
    };
    let path = f.0.join("cache/memobits-v1.bodies");
    assert!(build(40).contains("0/2"));
    let mut data = std::fs::read(&path).unwrap();
    let artifact = std::fs::read(f.0.join("warm.wasm")).unwrap();
    let start = data
        .windows(artifact.len())
        .position(|x| x == artifact)
        .unwrap();
    data[start] ^= 1;
    std::fs::write(&path, data).unwrap();
    assert!(!build(40).contains("Build cache hit"));

    let mut data = std::fs::read(&path).unwrap();
    // The body snapshot follows the artifact and its SHA-256 checksum.
    data[start + artifact.len() + 32] ^= 1;
    std::fs::write(&path, data).unwrap();
    assert!(build(40).contains("Build cache hit"));
    let edited = build(41);
    assert!(edited.contains("Checked bodies reused: 1"), "{edited}");
    assert!(edited.contains("0/2"), "{edited}");

    std::fs::OpenOptions::new()
        .write(true)
        .open(path)
        .unwrap()
        .set_len(memobits_wasm::BodyCache::MAX_BYTES as u64 + 1)
        .unwrap();
    assert!(build(41).contains("0/2"));
}
