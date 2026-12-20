mod common;
use common::Fixture;

const ENGINES: &[&str] = if cfg!(feature = "wasmtime") {
    &["wasmi", "wasmtime"]
} else {
    &["wasmi"]
};

#[test]
fn opt_in_passes_preserve_results_effects_and_trap_locations() {
    let f = Fixture::new("passes");
    f.write("project.toml", "[package]\nname='passes'\n[host.cli]\nentry='app::main'\npermissions.required=['console']\n");
    for (source, success) in [
        ("fn touch(a: share array<i32, 2>) { a[1] += a[0]; } fn main() -> i32 { var a := [20,22]; touch(a.share()); a[1] }",true),
        ("use alloc::List; fn main() -> i32 { var a: List<i32> = [42]; a.clear(); a[0] }",false),
        ("fn main() -> i32 { var a := [19,22]; a[0] += 1; a[0] + a[1] }",true),
        ("fn main() -> i32 { let a := [19,22]; let n := -1; a[0] + a[n] }",false),
        ("fn main() -> i32 { let a := [19,22]; let n := 2; a[1] + a[n] }",false),
        ("fn main() -> i32 { let a := [19,22]; let n := 4294967296u64; a[0] + a[n] }",false),
        ("fn main() -> i32 { let a := [[10,20],[22,30]]; a[0][1] + a[1][0] }",true),
        ("fn main() { if true { loop {} } }",false),
        ("fn main() -> i32 { (1 - 7) * (0 - 7) }",true),
        ("use host::cli::io::write_i32; fn main() -> i32 { if true { write_i32(6 * 7); } else { write_i32(0); } 42 }",true),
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
            r#"use host::cli::io::write_str;
fn show(s: string) -> i32 { write_str(s.borrow()); 3 * 7 }
fn main() -> i32 { show("a".concat("b")) + show("c") }"#,
            true,
        ),
    ] {
        f.write("src/app.mb", source);
        for &engine in ENGINES {
            let mut reference = None;
            for flags in [
                &["build", "--core"][..],
                &["build", "--core", "--fold-constants"],
                &["build", "--core", "--dead-code"],
                &["build", "--core", "--fixed-indices"],
                &["build", "--core","--return-copies"],
                &["build", "--core", "--fold-constants","--dead-code","--inline-comparisons","--fixed-indices","--return-copies"],
                &["build", "--core", "--dead-code", "--fold-constants"],
            ] {
                let build = f.run(flags);
                assert!(
                    build.status.success(),
                    "{source}: {}",
                    String::from_utf8_lossy(&build.stderr)
                );
                let run = f.run(&["run","--engine",engine, &f.app_path(), "--allow", "console", "--fuel", "1000000"]);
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
    for flag in [
        "--fold-constants",
        "--dead-code",
        "--inline-comparisons",
        "--fixed-indices",
        "--return-copies",
    ] {
        for other in [flag, "--tests"] {
            let result = f.run(&["build", "--core", flag, other]);
            assert!(!result.status.success());
            assert!(String::from_utf8_lossy(&result.stderr).contains(other));
        }
    }
}

#[test]
fn inlining_keeps_argument_order_and_failing_argument_location() {
    let f = Fixture::new("inline-order");
    f.write("project.toml", "[package]\nname='inline-order'\n[host.cli]\nentry='app::main'\npermissions.required=['console']\nstack_size=4096\n");
    for divisor in [1, 0] {
        f.write(
            "src/app.mb",
            format!(
                r#"
use host::cli::io::write_i32;
fn record(n:i32) -> i32 {{ write_i32(n); n }}
fn below(n:i32,limit:i32) -> bool {{ n < limit }}
fn main() -> i32 {{
    let divisor := {divisor};
    var n := 0;
    loop i in 0..3 {{
        if below(record(i),record(2) / divisor) {{ n += 21; }}
    }}
    n
}}"#
            ),
        );
        for &engine in ENGINES {
            let run = |flags: &[&str]| {
                let build = f.run(flags);
                assert!(build.status.success(), "{build:?}");
                f.run(&[
                    "run",
                    "--engine",
                    engine,
                    &f.app_path(),
                    "--allow",
                    "console",
                ])
            };
            let baseline = run(&["build", "--core"]);
            assert_eq!(baseline.status.success(), divisor != 0, "{baseline:?}");
            assert_eq!(baseline, run(&["build", "--core", "--inline-comparisons"]));
        }
    }
}

#[test]
fn return_forwarding_keeps_allocation_refusal_and_cleanup_observable() {
    let f = Fixture::new("pass-heap");
    f.write(
        "src/app.mb",
        r#"
fn answer(n:i32) -> i32 { n }
fn main() -> i32 {
    loop i in 0..5 {
        var bytes: List<u8> = [];
        bytes.reserve(65536);
        bytes.push(1);
    }
    answer(42)
}"#,
    );
    for policy in [
        "allocator='fixed'\nfixed_heap_pages=1",
        "allocator='fixed'\nfixed_heap_pages=2",
        "allocator='growable'",
    ] {
        f.write(
            "project.toml",
            format!("[package]\nname='heap'\n[host.cli]\nentry='app::main'\n{policy}\n"),
        );
        for &engine in ENGINES {
            let run = |flags: &[&str]| {
                let build = f.run(flags);
                assert!(build.status.success(), "{build:?}");
                f.run(&["run", "--engine", engine, &f.app_path()])
            };
            let before = run(&["build", "--core"]);
            if policy.ends_with('1') {
                assert!(!before.status.success());
                assert!(
                    String::from_utf8_lossy(&before.stderr)
                        .contains("guest heap allocation failed"),
                    "{before:?}"
                );
            } else {
                assert!(before.status.success(), "{before:?}");
                assert!(String::from_utf8_lossy(&before.stdout).contains("i32(42)"));
            }
            assert_eq!(before, run(&["build", "--core", "--return-copies"]));
        }
    }
}

#[test]
fn a_tail_position_does_not_waive_the_guest_frame_limit() {
    let f = Fixture::new("pass-tail");
    f.write(
        "project.toml",
        "[package]\nname='tail'\n[host.cli]\nentry='app::main'\nstack_size=4096\n",
    );
    for depth in [2, 100] {
        f.write(
            "src/app.mb",
            format!(
                r#"
fn descend(n:i32) -> i32 {{
    let a: array<i32,64> = [n;64];
    if n == 0 {{ return 42; }}
    descend(a[0] - 1)
}}
fn main() -> i32 {{ descend({depth}) }}
"#
            ),
        );
        for &engine in ENGINES {
            let run = |flags: &[&str]| {
                let build = f.run(flags);
                assert!(build.status.success(), "{build:?}");
                f.run(&["run", "--engine", engine, &f.app_path()])
            };
            let before = run(&["build", "--core"]);
            if depth == 2 {
                assert!(before.status.success(), "{before:?}");
                assert!(String::from_utf8_lossy(&before.stdout).contains("i32(42)"));
            } else {
                assert!(!before.status.success());
                assert!(
                    String::from_utf8_lossy(&before.stderr).contains("stack overflow"),
                    "{before:?}"
                );
            }
            assert_eq!(
                before,
                run(&["build", "--core", "--return-copies", "--fixed-indices"])
            );
        }
    }
}

#[test]
fn combined_passes_keep_named_library_and_component_entries() {
    let f = Fixture::new("pass-library");
    f.write("project.toml","[package]\nname='pass-lib'\n[exports]\nthe_answer='math::answer'\nidentity='math::identity'\n");
    f.write(
        "src/math.mb",
        r#"
pub fn identity(n:i32) -> i32 { n }
fn below(a:i32,b:i32) -> bool { a < b }
pub fn answer() -> i32 {
    let a := [6 * 7,0];
    var n := 0;
    loop i in 0..2 { if below(i,1) { n += identity(a[0]); } }
    n
}"#,
    );
    for component in [false, true] {
        let mut base = vec!["build", "--lib", "--output", "lib.wasm"];
        if !component {
            base.push("--core");
        }
        for optimized in [false, true] {
            let mut args = base.clone();
            if optimized {
                args.extend([
                    "--return-copies",
                    "--inline-comparisons",
                    "--fold-constants",
                    "--dead-code",
                    "--fixed-indices",
                ]);
            }
            let built = f.run(&args);
            assert!(built.status.success(), "{built:?}");
            let bytes = std::fs::read(f.0.join("lib.wasm")).unwrap();
            wasmparser::Validator::new().validate_all(&bytes).unwrap();
            if component {
                let wit_parser::decoding::DecodedWasm::Component(wit, world) =
                    wit_parser::decoding::decode(&bytes).unwrap()
                else {
                    panic!("expected component")
                };
                assert_eq!(wit.worlds[world].exports.len(), 2);
            }
            for &engine in ENGINES {
                if component && engine == "wasmi" {
                    continue;
                }
                let entry = if component {
                    "the-answer"
                } else {
                    "the_answer"
                };
                let output = f.run(&["run", "--engine", engine, "lib.wasm", "--entry", entry]);
                assert!(output.status.success(), "{output:?}");
                assert!(
                    String::from_utf8_lossy(&output.stdout).contains("42"),
                    "{output:?}"
                );
            }
        }
    }
}

#[test]
fn core_integer_folding_matches_both_engines_at_every_width() {
    let project = Fixture::new("pass-width");
    project.write(
        "project.toml",
        "[package]\nname='width'\n[host.cli]\nentry='app::main'\n",
    );
    for (ty, max) in [
        ("i8", "127"),
        ("i16", "32767"),
        ("i32", "2147483647"),
        ("i64", "9223372036854775807"),
        ("u8", "255"),
        ("u16", "65535"),
        ("u32", "4294967295"),
        ("u64", "18446744073709551615"),
    ] {
        project.write(
            "src/app.mb",
            format!(
                r#"
fn main() -> i32 {{
    assert(({max}{ty} / {max}{ty}) == 1{ty});
    assert(({max}{ty} % 2{ty}) == 1{ty});
    assert(({max}{ty} - 1{ty}) < {max}{ty});
    (6{ty} * 7{ty}) as i32
}}"#
            ),
        );
        let mut size = None;
        for flags in [
            &["build", "--core", "--strip"][..],
            &[
                "build",
                "--core",
                "--strip",
                "--fold-constants",
                "--dead-code",
            ],
        ] {
            let build = project.run(flags);
            assert!(build.status.success(), "{ty} {build:?}");
            let bytes = std::fs::metadata(project.0.join(project.app_path()))
                .unwrap()
                .len();
            if let Some(original) = size {
                assert!(bytes < original, "{ty}: {bytes} vs {original}");
            } else {
                size = Some(bytes);
            }
            for &engine in ENGINES {
                let result = project.run(&["run", "--engine", engine, &project.app_path()]);
                assert!(result.status.success(), "{ty} {result:?}");
                assert!(
                    String::from_utf8_lossy(&result.stdout).contains("i32(42)"),
                    "{ty} {result:?}"
                );
            }
        }
    }
}
