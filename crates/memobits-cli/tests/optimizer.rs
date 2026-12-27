mod common;
use common::Fixture;

#[test]
fn automatic_rules_are_explicit_and_cache_separated() {
    let f = Fixture::new("automatic-passes");
    f.write(
        "project.toml",
        "[package]\nname='probe'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "fn main()->i32 { if 6 * 7 == 42 { 42 } else { 0 } }",
    );
    for args in [
        &["build", "--explain-optimizations"][..],
        &["build", "--optimize", "--fold-constants"],
        &["build", "--optimize", "--tests"],
        &["build", "--optimize", "--optimize"],
        &["check", "--optimize"],
    ] {
        assert!(!f.run(args).status.success());
    }
    let build = |automatic: bool, hit: bool| {
        let mut args = vec![
            "build",
            "--core",
            "--output",
            "test.wasm",
            "--cache-dir",
            "cache",
        ];
        if automatic {
            args.extend(["--optimize", "--explain-optimizations"]);
        }
        let output = f.run(&args);
        assert!(output.status.success(), "{output:?}");
        let log = String::from_utf8_lossy(&output.stderr);
        assert_eq!(log.contains("Build cache hit"), hit, "{log}");
        if automatic && !hit {
            assert!(
                log.contains("Fold: applied") && log.contains("Prune: applied"),
                "{log}"
            );
        }
        assert_eq!(f.run(&["run", "test.wasm"]).stdout, b"Result: i32(42)\n");
        std::fs::read(f.0.join("test.wasm")).unwrap()
    };
    let before = build(false, false);
    let after = build(true, false);
    assert!(after.len() < before.len());
    assert_eq!(build(true, true), after);
    assert_eq!(build(false, false), before);
}
