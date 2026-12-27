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
