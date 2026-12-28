mod common;
use common::Fixture;

#[test]
fn warm_source_builds_still_validate_selected_exports_and_unused_bodies() {
    let f = Fixture::new("cache-source-exports");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\n\
         [dependencies.code]\ntype='source'\npath='lib'\nimport=[]\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { code::answer() }");
    f.write(
        "lib/project.toml",
        "[package]\nname='codec'\n[exports]\nanswer='api::answer'\n\
         helper='api::helper'\nspare='other::spare'\n",
    );
    let api = "pub fn answer() -> i32 { 42 } pub fn helper() -> i32 { 1 }";
    let other = "pub fn spare() -> i32 { 99 }";
    f.write("lib/src/api.mb", api);
    f.write("lib/src/other.mb", other);
    let args = [
        "build",
        "--core",
        "--output",
        "app.wasm",
        "--cache-dir",
        "cache",
    ];
    let build = |hit, exports, trees| {
        let output = f.run(&args);
        assert!(
            String::from_utf8_lossy(&output.stderr).contains(&format!(
                "Syntax reused: {exports} export indexes, {trees} module trees"
            )),
            "{output:?}"
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            String::from_utf8_lossy(&output.stderr).contains("Build cache hit"),
            hit,
            "{output:?}"
        );
    };
    build(false, 0, 0);
    build(true, 2, 2);
    let snapshot = || {
        ["app.wasm", "app.json", "cache/memobits-v1.bodies"]
            .map(|file| std::fs::read(f.0.join(file)).unwrap())
    };
    let saved = snapshot();
    for (path, invalid, diagnostic, original) in [
        (
            "lib/src/api.mb",
            api.replace("pub fn helper", "fn helper"),
            "export 'api::helper': declaration is private",
            api,
        ),
        (
            "lib/src/api.mb",
            api.replace("{ 1 }", "{ false }"),
            "TE002",
            api,
        ),
        (
            "lib/src/api.mb",
            format!("{api} test fn broken() {{ assert( }}"),
            "export 'api::answer': module 'api' has syntax errors",
            api,
        ),
        // No call reaches this module. It still participates in export validation.
        (
            "lib/src/other.mb",
            "pub fn spare() -> i32 {".to_owned(),
            "export 'other::spare': module 'other' has syntax errors",
            other,
        ),
    ] {
        f.write(path, invalid);
        let rejected = f.run(&args);
        let cold = f.run(&["build", "--core", "--output", "cold.wasm"]);
        assert!(!rejected.status.success(), "{rejected:?}");
        assert_eq!(rejected.status, cold.status);
        assert!(
            String::from_utf8_lossy(&rejected.stderr).contains(diagnostic),
            "{rejected:?}"
        );
        assert_eq!(rejected.stderr, cold.stderr);
        assert_eq!(snapshot(), saved);
        f.write(path, original);
        build(true, 2, 2);
    }
    // An unused selected declaration still gets checked on an exact hit.
    // Exact hits leave the previous generation read-only.
    f.write("lib/src/other.mb", other.replace("99", "98"));
    build(true, 1, 2);
    assert_eq!(snapshot(), saved);
    f.write("lib/src/other.mb", other);

    // Equal file length and modification time must not imply equal contents.
    let path = f.0.join("lib/src/api.mb");
    let stamp = std::fs::metadata(&path).unwrap().modified().unwrap();
    f.write("lib/src/api.mb", api.replace("42", "41"));
    std::fs::File::options()
        .write(true)
        .open(&path)
        .unwrap()
        .set_modified(stamp)
        .unwrap();
    build(false, 1, 1);
    build(true, 2, 2);
    f.write("src/main.mb", "fn main() -> i32 { code::answer() + 0 }");
    build(false, 2, 1);
    let run = f.run(&["run", "app.wasm"]);
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, b"Result: i32(41)\n");
}

#[test]
fn renumbered_modules_use_current_locations_and_fresh_resolution() {
    let f = Fixture::new("cache-renumber");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { numbers::value() }");
    let numbers = "pub fn value() -> i32 { 42 }";
    f.write("src/numbers.mb", numbers);
    let args = ["build", "--core", "--output", "app.wasm"];
    let warm = || f.run(&[&args[..], &["--cache-dir", "cache"]].concat());
    let read = |file: &str| std::fs::read(f.0.join(file)).unwrap();
    let check = |reused, moved| {
        let run = warm();
        let log = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{run:?}");
        assert!(!log.contains("Build cache hit"), "{log}");
        assert!(
            log.contains(&format!("0 export indexes, {reused} module trees")),
            "{log}"
        );
        if moved > 0 {
            assert!(
                log.contains(&format!("Source IDs reassigned: {moved} module trees")),
                "{log}"
            );
        }
        let snapshot = || [read("app.wasm"), read("app.json")];
        let saved = snapshot();
        assert!(f.run(&args).status.success());
        assert_eq!(saved, snapshot());
    };
    check(0, 0);
    f.write("src/aaa.mb", "// change both source IDs");
    f.write("src/numbers.mb", "pub fn value() -> bool { false }");
    let saved = read("cache/memobits-v1.bodies");
    let error = warm();
    assert!(!error.status.success());
    assert_eq!(error.stderr, f.run(&args).stderr);
    assert!(String::from_utf8_lossy(&error.stderr).contains("main.mb:1:20"));
    assert_eq!(read("cache/memobits-v1.bodies"), saved);
    f.write("src/numbers.mb", numbers);
    check(2, 2);
    // An encoded tree can keep its original ID across several generations.
    f.write("src/bbb.mb", "// shift both again");
    check(2, 2);
    std::fs::remove_file(f.0.join("src/aaa.mb")).unwrap();
    std::fs::remove_file(f.0.join("src/bbb.mb")).unwrap();
    check(2, 0);
}

#[test]
fn pre_pass_bodies_survive_output_switches_without_reusing_the_artifact() {
    let f = Fixture::new("cache-switch");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn add(n:i32) -> i32 { n + 1 } fn main() -> i32 { add(41) }",
    );
    for (i, flags) in [
        &["--core"][..],
        &["--core", "--strip"],
        &[],
        &["--core", "--optimize"],
        &["--core"],
    ]
    .into_iter()
    .enumerate()
    {
        let mut args = vec!["build", "--output", "app.wasm"];
        args.extend(flags);
        let cold = f.run(&args);
        assert!(cold.status.success(), "{cold:?}");
        let snapshot =
            || ["app.wasm", "app.json"].map(|path| std::fs::read(f.0.join(path)).unwrap());
        let expected = snapshot();
        args.extend(["--cache-dir", "cache"]);
        let warm = f.run(&args);
        let log = String::from_utf8_lossy(&warm.stderr);
        assert!(warm.status.success(), "{warm:?}");
        assert_eq!(snapshot(), expected);
        assert!(!log.contains("Build cache hit"), "{log}");
        assert_eq!(log.contains("Checked bodies reused: 2"), i > 0, "{log}");
    }
}

#[test]
fn cached_callers_preserve_types_registered_by_a_body() {
    let f = Fixture::new("cache-type-origin");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    // The first byte_at expression registers the u8? type. Replaying both
    // functions would leave a reference to an absent type in the local IR.
    for (i, value) in ["*", "*", "+", "+"].into_iter().enumerate() {
        f.write(
            "src/main.mb",
            format!(r#"fn probe() -> i32 {{ ("{value}".byte_at(0) ?? 0u8) as i32 }} fn main() -> i32 {{ probe() }}"#),
        );
        let mut args = vec!["build", "--core", "--output", "app.wasm"];
        if i == 1 || i == 2 {
            args.push("--strip");
        }
        let read = || std::fs::read(f.0.join("app.wasm")).unwrap();
        let cold = f.run(&args);
        assert!(cold.status.success(), "{cold:?}");
        let expected = read();
        args.extend(["--cache-dir", "cache"]);
        let warm = f.run(&args);
        assert!(warm.status.success(), "{warm:?}");
        assert_eq!(read(), expected);
        let log = String::from_utf8_lossy(&warm.stderr);
        assert_eq!(log.contains("Checked bodies reused: 1"), i > 0, "{log}");
        assert!(!log.contains("Build cache hit"), "{log}");
    }
}

#[test]
fn shared_host_anchors_do_not_poison_independent_body_records() {
    let f = Fixture::new("cache-host-anchors");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n",
    );
    for n in [41, 42, 43] {
        f.write(
            "src/main.mb",
            format!(
                r#"use host::cli::io::write_owned;
                fn value() -> i32 {{ {n} }}
                fn main() -> i32 {{ write_owned("hello"); value() }}"#
            ),
        );
        let mut args = vec!["build", "--core", "--output", "app.wasm"];
        let read = || std::fs::read(f.0.join("app.wasm")).unwrap();
        assert!(f.run(&args).status.success());
        let expected = read();
        args.extend(["--cache-dir", "cache"]);
        let warm = f.run(&args);
        assert!(warm.status.success(), "{warm:?}");
        assert_eq!(read(), expected);
        let log = String::from_utf8_lossy(&warm.stderr);
        assert!(!log.contains("Build cache hit"), "{log}");
        assert_eq!(log.contains("Checked bodies reused:"), n > 41, "{log}");
    }
}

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
        let previous = ["cold.wasm", "warm.wasm", "cache/memobits-v1.bodies"]
            .map(|file| (file, std::fs::read(f.0.join(file)).ok()));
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
            for (file, saved) in previous {
                assert_eq!(std::fs::read(f.0.join(file)).ok(), saved, "{file}");
            }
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
    // A checksummed snapshot from a different compiler must still miss.
    use sha2::{Digest, Sha256};
    let header = b"MB-build-6".len();
    assert!(data.starts_with(b"MB-build-6"));
    let len = u32::from_le_bytes(data[header + 44..header + 48].try_into().unwrap()) as usize;
    let offset = start + artifact.len() + 32;
    let snapshot = &mut data[offset..offset + len];
    assert!(snapshot.starts_with(b"MB-body-2"));
    snapshot[b"MB-body-2".len()] ^= 1;
    let (payload, checksum) = snapshot.split_at_mut(len - 32);
    checksum.copy_from_slice(&Sha256::digest(payload));
    std::fs::write(&path, data).unwrap();
    let edited = build(41);
    assert!(edited.contains("0/2"), "{edited}");
    assert!(edited.contains("Checked bodies reused: 1"), "{edited}");
    let mut data = std::fs::read(&path).unwrap();
    // The body snapshot follows the artifact and its SHA-256 checksum.
    data[start + artifact.len() + 32] ^= 1;
    std::fs::write(&path, data).unwrap();
    assert!(build(41).contains("Build cache hit"));
    let edited = build(42);
    assert!(edited.contains("Checked bodies reused: 1"), "{edited}");
    assert!(edited.contains("0/2"), "{edited}");

    std::fs::OpenOptions::new()
        .write(true)
        .open(path)
        .unwrap()
        .set_len(memobits_wasm::BodyCache::MAX_BYTES as u64 + 1)
        .unwrap();
    assert!(build(42).contains("0/2"));
}

#[test]
fn cache_and_output_destinations_must_be_disjoint() {
    let f = Fixture::new("cache-conflicts");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main()->i32 { 42 }");
    let run = |dir: &str, output: &str| {
        f.run(&["build", "--core", "--cache-dir", dir, "--output", output])
    };
    let reject = |dir: &str, output: &str| {
        let result = run(dir, output);
        assert!(
            !result.status.success()
                && String::from_utf8_lossy(&result.stderr).contains("conflicts"),
            "{result:?}"
        );
    };
    let file = "cache/memobits-v1.bodies";
    reject("cache", file);
    assert!(!f.0.join(file).exists());
    // A cold relative cache must also match an existing absolute output parent.
    let absolute = f.0.join("cold.wasm");
    reject("cold.wasm.dependencies/cache", absolute.to_str().unwrap());
    assert!(!absolute.with_extension("wasm.dependencies").exists());
    reject("out.wasm.dependencies/cache", "out.wasm");
    reject("cache", "cache/memobits-v1.bodies/out.wasm");
    assert!(run("cache", "out.wasm").status.success());
    let saved = std::fs::read(f.0.join(file)).unwrap();
    reject("cache", "cache/new/../memobits-v1.bodies");
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("cache", f.0.join("alias")).unwrap();
        reject("alias", file);
    }
    assert_eq!(saved, std::fs::read(f.0.join(file)).unwrap());
    let hit = run("cache", "out.wasm");
    assert!(
        hit.status.success() && String::from_utf8_lossy(&hit.stderr).contains("Build cache hit")
    );
}

#[test]
fn cache_case_aliases_follow_the_filesystem() {
    let f = Fixture::new("cache-aliases");
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main()->i32 { 42 }");
    let folds = f.0.join("PROJECT.TOML").exists();
    for (dir, output) in [
        ("first", "first/MEMOBITS-V1.BODIES"),
        ("second", "SECOND/memobits-v1.bodies"),
        ("third", "THIRD/MEMOBITS-V1.BODIES"),
        ("FOURTH.WASM.DEPENDENCIES/cache", "fourth.wasm"),
    ] {
        let cache = f.0.join(dir).join("memobits-v1.bodies");
        let build =
            |output: &str| f.run(&["build", "--core", "--cache-dir", dir, "--output", output]);
        for warm in [false, true] {
            let saved = std::fs::read(&cache).ok();
            let result = build(output);
            if folds {
                assert!(
                    !result.status.success()
                        && String::from_utf8_lossy(&result.stderr).contains("conflicts"),
                    "{result:?}"
                );
                assert_eq!(saved, std::fs::read(&cache).ok());
            } else {
                assert!(result.status.success(), "{result:?}");
                assert!(std::fs::read(f.0.join(output))
                    .unwrap()
                    .starts_with(b"\0asm"));
                assert_eq!(
                    String::from_utf8_lossy(&result.stderr).contains("Build cache hit"),
                    warm
                );
            }
            if !warm {
                assert!(build("other.wasm").status.success());
            }
        }
    }
    assert!(!std::fs::read_dir(&f.0).unwrap().any(|entry| entry
        .unwrap()
        .file_name()
        .to_string_lossy()
        .starts_with(".mb-case-")));
}

#[test]
fn exact_hits_track_binary_bytes_host_and_permission_requests() {
    let f = Fixture::new("cache-dependency");
    let build = |host: &str, hit: bool| {
        let mut args = vec!["build", "--core", "--host", host, "--output", "cold.wasm"];
        let cold = f.run(&args);
        assert!(cold.status.success(), "{cold:?}");
        args[5] = "warm.wasm";
        args.extend(["--cache-dir", "cache"]);
        let warm = f.run(&args);
        assert!(warm.status.success(), "{warm:?}");
        assert_eq!(
            String::from_utf8_lossy(&warm.stderr).contains("Build cache hit"),
            hit,
            "{warm:?}"
        );
        let read = |file: &str| std::fs::read(f.0.join(file)).unwrap();
        assert_eq!(read("cold.wasm"), read("warm.wasm"));
        read("warm.wasm")
    };
    f.write("src/main.mb", "fn main()->i32 { 42 }");
    for required in ["[]", "['console']"] {
        f.write("project.toml", format!("[package]\nname='app'\n[host.cli]\nentry='main::main'\npermissions.required={required}\n[host.core]\nentry='main::main'\n"));
        build("cli", false);
        build("cli", true);
    }
    build("core", false);
    build("core", true);
    f.write("project.toml", "[package]\nname='app'\n[host.cli]\nentry='main::main'\n[dependencies.codec]\ntype='binary'\npath='codec.wasm'\nimport=['api::answer']\n");
    f.write(
        "src/main.mb",
        "use codec::answer; fn main()->i32 { answer() }",
    );
    f.write(
        "codec/project.toml",
        "[package]\nname='codec'\n[exports]\nanswer='api::answer'\n",
    );
    let mut outputs = Vec::new();
    for n in [41, 42] {
        f.write(
            "codec/src/api.mb",
            format!("pub fn answer()->i32 {{ {n} }}"),
        );
        let lib = f.run(&[
            "build",
            "--lib",
            "--core",
            "--project",
            "codec/project.toml",
            "--output",
            "codec.wasm",
        ]);
        assert!(lib.status.success(), "{lib:?}");
        outputs.push(build("cli", false));
        build("cli", true);
    }
    assert_ne!(outputs[0], outputs[1]);
    let cache = f.0.join("cache/memobits-v1.bodies");
    let saved = std::fs::read(&cache).unwrap();
    f.write("codec.wasm", b"truncated");
    let bad = f.run(&[
        "build",
        "--core",
        "--host",
        "cli",
        "--cache-dir",
        "cache",
        "--output",
        "warm.wasm",
    ]);
    assert!(!bad.status.success());
    assert_eq!(std::fs::read(cache).unwrap(), saved);
    assert_eq!(std::fs::read(f.0.join("warm.wasm")).unwrap(), outputs[1]);
}

#[test]
fn syntax_is_bound_to_this_compiler_and_checked_separately_from_code() {
    use sha2::{Digest, Sha256};
    let f = Fixture::new("syntax-generation");
    f.write(
        "project.toml",
        "[package]\nname='example'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn main() -> i32 { if false { 0 } else { 42 } }",
    );
    let path = f.0.join("cache/memobits-v1.bodies");
    let build = |hits, exact| {
        let run = f.run(&[
            "build",
            "--core",
            "--cache-dir",
            "cache",
            "--output",
            "out.wasm",
        ]);
        let log = String::from_utf8_lossy(&run.stderr);
        assert!(run.status.success(), "{run:?}");
        assert!(
            log.contains(&format!(
                "Syntax reused: 0 export indexes, {hits} module trees"
            )),
            "{log}"
        );
        assert_eq!(log.contains("Build cache hit"), exact, "{log}");
        std::fs::read(f.0.join("out.wasm")).unwrap()
    };
    let reference = build(0, false);
    let saved = std::fs::read(&path).unwrap();
    assert_eq!(build(1, true), reference);
    let start = b"MB-build-6".len() + 56;
    let len = u32::from_le_bytes(saved[start - 4..start].try_into().unwrap()) as usize;
    assert!(len > 68);
    let mut damaged = saved.clone();
    damaged[start + len - 33] ^= 1;
    std::fs::write(&path, damaged).unwrap();
    assert_eq!(build(0, true), reference);
    let mut foreign = saved.clone();
    let (payload, checksum) = foreign[start..start + len].split_at_mut(len - 32);
    payload[0] ^= 1;
    checksum.copy_from_slice(&Sha256::digest(payload));
    std::fs::write(&path, foreign).unwrap();
    assert_eq!(build(0, true), reference);
    // The generation is optional even if an earlier compiler wrote it or
    // the section header points past the file. The full build repairs it.
    for case in 0..3 {
        let mut invalid = saved.clone();
        match case {
            0 => invalid[b"MB-build-".len()] = b'5',
            1 => invalid[start - 4..start].copy_from_slice(&u32::MAX.to_le_bytes()),
            _ => invalid.truncate(start + len - 1),
        }
        std::fs::write(&path, invalid).unwrap();
        assert_eq!(build(0, false), reference);
        assert_eq!(build(1, true), reference);
    }
}

#[test]
fn cache_io_errors_follow_graph_lock_and_source_diagnostics() {
    let f = Fixture::new("syntax-priority");
    f.write(
        "project.toml",
        "[package]\nname='example'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 {");
    std::fs::create_dir_all(f.0.join("cache/memobits-v1.bodies")).unwrap();
    for args in [vec!["build", "--core", "--locked"], vec!["build", "--core"]] {
        let cold = f.run(&args);
        assert!(!cold.status.success());
        let mut args = args;
        args.extend(["--cache-dir", "cache"]);
        let warm = f.run(&args);
        assert_eq!(warm.status, cold.status);
        assert_eq!(warm.stderr, cold.stderr);
        args.extend(["--output", "cache/memobits-v1.bodies"]);
        assert_eq!(f.run(&args).stderr, cold.stderr);
    }
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let warm = f.run(&["build", "--core", "--cache-dir", "cache"]);
    assert!(!warm.status.success());
    assert!(
        String::from_utf8_lossy(&warm.stderr).contains("expected a regular cache file"),
        "{warm:?}"
    );
}

#[test]
fn unchanged_artifacts_preserve_files_and_missing_companions_are_rebuilt() {
    use std::{
        fs,
        time::{Duration, UNIX_EPOCH},
    };
    let f = Fixture::new("repeat-publication");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    for core in [true, false] {
        let mut args = vec!["build", "--output", "app.wasm", "--cache-dir", "store"];
        if core {
            args.push("--core");
        }
        let build = || {
            let out = f.run(&args);
            assert!(out.status.success(), "{out:?}");
        };
        build();
        let files = ["app.wasm", "app.json", "app.wit"];
        let names = &files[..if core { 2 } else { 3 }];
        let times = || {
            names
                .iter()
                .map(|name| fs::metadata(f.0.join(name)).unwrap().modified().unwrap())
                .collect::<Vec<_>>()
        };
        for name in names {
            fs::File::options()
                .write(true)
                .open(f.0.join(name))
                .unwrap()
                .set_modified(UNIX_EPOCH + Duration::from_secs(1_600_000_000))
                .unwrap();
        }
        let previous = times();
        build();
        assert_eq!(previous, times());
        for name in &names[1..] {
            let path = f.0.join(name);
            let expected = fs::read(&path).unwrap();
            fs::remove_file(&path).unwrap();
            build();
            assert_eq!(fs::read(&path).unwrap(), expected);
            f.write(name, b"unrelated");
            assert!(!f.run(&args).status.success());
            assert_eq!(fs::read(&path).unwrap(), b"unrelated");
            f.write(name, expected);
        }
    }
}
