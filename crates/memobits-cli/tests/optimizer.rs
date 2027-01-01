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
            for marker in [
                "Fold input_units=",
                "structural_ownership_dominance_rechecked=1",
                "first_rechecked= f0@",
                "scope=program invalidated=none",
            ] {
                assert!(log.contains(marker), "{marker} in {log}");
            }
            assert!(
                log.contains("Fold: applied") && log.contains("Prune: applied"),
                "{log}"
            );
        }
        assert_eq!(f.run(&["run", "test.wasm"]).stdout, b"Result: i32(42)\n");
        let mut clean = vec!["build", "--core", "--output", "clean.wasm"];
        if automatic {
            clean.push("--optimize");
        }
        let fresh = f.run(&clean);
        assert!(fresh.status.success(), "{fresh:?}");
        assert!(!String::from_utf8_lossy(&fresh.stderr).contains("input_units="));
        if automatic && !hit {
            clean.push("--explain-optimizations");
            let first = f.run(&clean);
            let second = f.run(&clean);
            assert!(first.status.success() && second.status.success());
            assert_eq!(first.stderr, second.stderr);
            assert!(String::from_utf8_lossy(&first.stderr).contains("first_rechecked= f0@"));
        }
        let bytes = std::fs::read(f.0.join("test.wasm")).unwrap();
        assert_eq!(bytes, std::fs::read(f.0.join("clean.wasm")).unwrap());
        bytes
    };
    let before = build(false, false);
    let after = build(true, false);
    assert!(after.len() < before.len());
    assert_eq!(build(true, true), after);
    assert_eq!(build(false, false), before);
}

fn table_count(bytes: &[u8]) -> usize {
    let mut tables = 0;
    for payload in wasmparser::Parser::new(0).parse_all(bytes) {
        if let wasmparser::Payload::CodeSectionEntry(body) = payload.unwrap() {
            for op in body.get_operators_reader().unwrap() {
                if matches!(op.unwrap(), wasmparser::Operator::BrTable { .. }) {
                    tables += 1;
                }
            }
        }
    }
    tables
}

#[test]
fn optimizer_workloads_keep_results_across_engines() {
    let f = Fixture::new("optimizer-workloads");
    f.write(
        "project.toml",
        include_str!("../../../benchmarks/task-flow/project.toml"),
    );
    for (source, rule) in [
        (
            include_str!("../../../benchmarks/optimizer/scalar.mb"),
            "Fold",
        ),
        (
            include_str!("../../../benchmarks/optimizer/repeat.mb"),
            "ReuseScalar",
        ),
        (
            include_str!("../../../benchmarks/optimizer/stereo.mb"),
            "ReuseScalar",
        ),
        (
            include_str!("../../../benchmarks/optimizer/loop.mb"),
            "HoistInvariant",
        ),
        (
            include_str!("../../../benchmarks/optimizer/collection.mb"),
            "Collections",
        ),
        (
            include_str!("../../../benchmarks/optimizer/text.mb"),
            "Buffers",
        ),
        (
            include_str!("../../../benchmarks/optimizer/call.mb"),
            "InlineOperation",
        ),
        (
            include_str!("../../../benchmarks/optimizer/dispatch.mb"),
            "dispatch",
        ),
        (
            include_str!("../../../benchmarks/task-flow/src/main.mb"),
            "async",
        ),
    ] {
        f.write("src/main.mb", source);
        let check = |args: &[&str]| {
            let output = f.run(args);
            assert!(output.status.success(), "{rule} {output:?}");
            assert_eq!(output.stdout, b"Result: Ok(i32(42))\n");
        };
        check(&["run"]);
        let build = f.run(&[
            "build",
            "--core",
            "--optimize",
            "--explain-optimizations",
            "--output",
            "case.wasm",
        ]);
        assert!(build.status.success(), "{rule} {build:?}");
        if rule == "async" {
            assert!(f
                .run(&["build", "--core", "--output", "plain.wasm"])
                .status
                .success());
            let tables = |name| table_count(&std::fs::read(f.0.join(name)).unwrap());
            assert!(tables("case.wasm") > tables("plain.wasm"));
        } else if rule != "dispatch" {
            assert!(
                String::from_utf8_lossy(&build.stderr).contains(&format!("{rule}: applied")),
                "{build:?}"
            );
        }
        check(&["run", "case.wasm"]);
        if cfg!(feature = "wasmtime") {
            check(&["run", "--engine", "wasmtime", "case.wasm"]);
            let build = f.run(&["build", "--optimize", "--output", "component.wasm"]);
            assert!(build.status.success(), "{rule} {build:?}");
            check(&["run", "component.wasm"]);
        }
    }
}

#[test]
fn optimizer_preserves_traps_and_invalid_ownership() {
    let f = Fixture::new("optimizer-errors");
    f.write(
        "project.toml",
        include_str!("../../../benchmarks/task-flow/project.toml"),
    );
    for source in [
        "fn main()->i32 { let n := 0; 42 / n }",
        "fn main()->i32 { let xs := [1,2]; let i := 2; xs[i] }",
        "fn main()->i32 { let n := 2147483647; n + 1 }",
    ] {
        f.write("src/main.mb", source);
        let run = |flags: &[&str]| {
            let mut args = vec!["build", "--core", "--output", "case.wasm"];
            args.extend_from_slice(flags);
            let build = f.run(&args);
            assert!(build.status.success(), "{source} {build:?}");
            let result = f.run(&["run", "case.wasm"]);
            assert!(!result.status.success());
            result.stderr
        };
        assert_eq!(run(&[]), run(&["--optimize"]));
    }
    f.write(
        "src/main.mb",
        r#"fn main()->i32 { let a := "a".concat("b"); let b := a; a.len() as i32 }"#,
    );
    let regular = f.run(&["build", "--core"]);
    assert!(!regular.status.success());
    assert_eq!(
        regular.stderr,
        f.run(&["build", "--core", "--optimize"]).stderr
    );
}

#[test]
fn pruning_keeps_heap_capacity_diagnostics_in_unselected_arms() {
    let f = Fixture::new("optimizer-reachability");
    f.write(
        "project.toml",
        include_str!("../../../benchmarks/task-flow/project.toml")
            .replace("fixed_heap_pages=1", "fixed_heap_pages=65534"),
    );
    f.write(
        "src/main.mb",
        "fn main() -> i32 { if true { 42 } else { helper() } }
        fn helper() -> i32 { let xs: List<i32> = [1, 2]; xs.len() as i32 }",
    );
    let normal = f.run(&["build", "--core"]);
    assert!(!normal.status.success());
    assert!(String::from_utf8_lossy(&normal.stderr).contains("fixed heap capacity"));
    assert_eq!(
        normal.stderr,
        f.run(&["build", "--core", "--optimize"]).stderr
    );
}

#[test]
fn cost_decline_keeps_the_original_code_and_explains_the_tradeoff() {
    let f = Fixture::new("optimizer-cost");
    f.write(
        "project.toml",
        include_str!("../../../benchmarks/task-flow/project.toml"),
    );
    let source = format!(
        "fn count(x:i32)->i32 {{ var n := x; {} n }}\nfn main()->i32 ! Error {{ assert(count(1) == 257); Ok(42) }}",
        "n += 1;\n".repeat(256)
    );
    f.write("src/main.mb", &source);
    let build = |flags: &[&str]| {
        let mut args = vec!["build", "--core", "--output", "counts.wasm"];
        args.extend_from_slice(flags);
        let result = f.run(&args);
        assert!(result.status.success(), "{result:?}");
        let run = f.run(&["run", "counts.wasm"]);
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, b"Result: Ok(i32(42))\n");
        (
            std::fs::read(f.0.join("counts.wasm")).unwrap(),
            String::from_utf8(result.stderr).unwrap(),
        )
    };
    let plain = build(&[]).0;
    let flags = ["--optimize", "--explain-optimizations"];
    let (auto, log) = build(&flags);
    let line = log
        .lines()
        .find(|s| s.contains("ReturnCopy: skipped"))
        .unwrap_or_else(|| panic!("{log}"));
    for field in [
        "sites=1,",
        "estimated_ops_saved=",
        "estimated_wasm_bytes_saved=",
        "compile_work=",
    ] {
        assert!(line.contains(field), "{line}");
    }
    assert_eq!(build(&flags), (auto.clone(), log));
    // This probe has no opportunities for the separate Wasm policy.
    assert_eq!(auto, plain);
    // The backend also forwards the adjacent set/get of the final copy.
    // Require identical code here. The separate return_copy_pass_cost
    // fixture still requires an instruction saving on a tiny helper.
    assert_eq!(build(&["--return-copies"]).0, plain);
}

#[test]
fn transitive_host_call_in_constant_branch_keeps_import_and_startup_policy() {
    let f = Fixture::new("pruning-import");
    f.write(
        "project.toml",
        include_str!("../../../examples/topics/host-capability/project.toml"),
    );
    for (leaf, imported) in [("7", false), ("io::write_i32(7); 7", true), ("8", false)] {
        f.write(
            "src/main.mb",
            format!(
                "use host::cli::io;
             fn main()->i32 {{ if false {{ helper() }} else {{ 42 }} }}
             fn helper()->i32 {{ leaf() }}
             fn leaf()->i32 {{ {leaf} }}"
            ),
        );
        let args = [
            "build",
            "--core",
            "--cache-dir",
            "cache",
            "--optimize",
            "--output",
            "a.wasm",
        ];
        let result = f.run(&args);
        assert!(result.status.success(), "{result:?}");
        let bytes = std::fs::read(f.0.join("a.wasm")).unwrap();
        let imports = wasmparser::Parser::new(0)
            .parse_all(&bytes)
            .any(|s| matches!(s.unwrap(), wasmparser::Payload::ImportSection(_)));
        assert_eq!(imports, imported);
        let denied = f.run(&["run", "a.wasm"]);
        assert!(!denied.status.success() && denied.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&denied.stderr).contains("console"),
            "{denied:?}"
        );
        assert_eq!(
            f.run(&["run", "a.wasm", "--allow", "console"]).stdout,
            b"Result: i32(42)\n"
        );
    }
}
