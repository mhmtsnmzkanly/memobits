mod common;
use common::Fixture;

#[test]
fn opt_in_passes_preserve_results_effects_and_trap_locations() {
    let f = Fixture::new("passes");
    f.write("project.toml", "[package]\nname='passes'\n[host.cli]\nentry='app::main'\npermissions.required=['console']\n");
    for (source, success) in [
        ("fn main() { if true { loop {} } }",false),
        ("fn main() -> i32 { (1 - 7) * (0 - 7) }",true),
        ("extern fn write_i32(n: i32); fn main() -> i32 { if true { write_i32(6 * 7); } else { write_i32(0); } 42 }",true),
        (
            "fn main() -> i32 { if 6 * 7 == 42 { 42 } else { 41 } }",
            true,
        ),
        (
            "fn main() -> i32 { let zero := 0; if false { 42 / zero } else { 42 } }",
            true,
        ),
        (
            "fn main() -> i32 { let zero := 0; if true { 42 / zero } else { 42 } }",
            false,
        ),
        ("fn main() -> i32 { let n := 2147483647; n + 1 }", false),
        (
            "fn main() -> i32 { var n := 0; loop i in 0..7 { if true { n += 2 * 3; } } n }",
            true,
        ),
        (
            r#"extern fn write_str(text: borrow string);
fn show(s: string) -> i32 { write_str(s.borrow()); 3 * 7 }
fn main() -> i32 { show("a".concat("b")) + show("c") }"#,
            true,
        ),
    ] {
        f.write("src/app.mb", source);
        for engine in if cfg!(feature = "wasmtime") {
            &["run", "exec"][..]
        } else {
            &["run"][..]
        } {
            let mut reference = None;
            for flags in [
                &["build"][..],
                &["build", "--fold-constants"],
                &["build", "--dead-code"],
                &["build", "--dead-code", "--fold-constants"],
            ] {
                let build = f.run(flags);
                assert!(
                    build.status.success(),
                    "{source}: {}",
                    String::from_utf8_lossy(&build.stderr)
                );
                let run = f.run(&[engine, &f.app_path(), "--allow", "console", "--fuel", "1000000"]);
                assert_eq!(run.status.success(), success, "{source}: {run:?}");
                if let Some(before) = &reference {
                    assert_eq!(&run, before, "{source}: {flags:?}");
                } else {
                    reference = Some(run);
                }
            }
        }
    }
}

#[test]
fn pass_selection_rejects_duplicates_and_test_builds() {
    let f = Fixture::new("pass-options");
    for flag in ["--fold-constants", "--dead-code"] {
        for other in [flag, "--tests"] {
            let result = f.run(&["build", flag, other]);
            assert!(!result.status.success());
            assert!(String::from_utf8_lossy(&result.stderr).contains(other));
        }
    }
}
