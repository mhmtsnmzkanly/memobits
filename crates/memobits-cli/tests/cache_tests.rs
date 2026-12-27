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
