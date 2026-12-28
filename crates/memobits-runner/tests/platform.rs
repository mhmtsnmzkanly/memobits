//! Exercise the actual executable, independently of the project compiler.
use memobits_package_abi::{
    artifact::{Allocator, Header, Kind},
    PackageIdentity,
};
use std::{fs, process::Command};

fn guest(body: &str) -> Vec<u8> {
    let module = wat::parse_str(format!(
        r#"(module
            (import "memobits:custom" "wire_kind" (func $kind (result i32)))
            (import "memobits:custom" "wire_begin" (func $begin (param i32 i32 i32 i32 i32 i32 i32 i32)))
            (import "memobits:custom" "wire_finish" (func $finish))
            (memory 1 257)
            (func (export "main") (result i32) {body}))"#
    )).unwrap();
    Header {
        package: PackageIdentity {
            name: "timer".into(),
            version: None,
        },
        host: "cli".into(),
        entry: Some("main::main".into()),
        kind: Kind::Application,
        allocator: Allocator::Growable,
        stack_size: 4096,
        dependencies: vec![],
        dependency_memory: Default::default(),
        required: vec!["custom".into()],
        optional: vec![],
    }
    .append(&module)
    .unwrap()
}

#[test]
fn platform_enforces_grants_and_turn_limits_in_both_builds() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("timer.wasm");
    let timer = guest(
        r#"
        call $kind
        if call $kind return end
        i32.const 300 i32.const 1 i32.const 10 i32.const 0
        i32.const 0 i32.const 0 i32.const 0 i32.const 0 call $begin call $finish
        i32.const 0"#,
    );
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let run = |policy: &str, extra: &[&str]| {
            fs::write(dir.path().join("policy.json"), policy).unwrap();
            Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
                .current_dir(dir.path())
                .args([
                    "platform",
                    "timer.wasm",
                    "--engine",
                    engine,
                    "--policy",
                    "policy.json",
                ])
                .args(extra)
                .output()
                .unwrap()
        };
        fs::write(&file, &timer).unwrap();
        let allowed = r#"{"grants":["timer"],"limits":{"pages":257,"turns":2},"stopOnResult":50}"#;
        let ok = run(allowed, &[]);
        assert_eq!(ok.stdout, b"Result: i32(50)\n", "{ok:?}");
        assert_eq!(run(allowed, &["--exit-code"]).status.code(), Some(50));
        let denied = run(
            r#"{"grants":[],"limits":{"pages":257},"stopOnResult":3}"#,
            &[],
        );
        assert_eq!(denied.stdout, b"Result: i32(3)\n", "{denied:?}");
        for (policy, reason) in [
            (r#"{"grants":[]}"#, "memory"),
            (
                r#"{"grants":["timer"],"limits":{"pages":257,"turns":1}}"#,
                "turn budget",
            ),
            (
                r#"{"grants":["timer"],"limits":{"pages":257},"idleMs":1}"#,
                "idle timeout",
            ),
        ] {
            let failed = run(policy, &[]);
            assert!(!failed.status.success());
            assert!(
                String::from_utf8_lossy(&failed.stderr).contains(reason),
                "{failed:?}"
            );
        }
        assert!(!run(allowed, &["--fuel", "1"]).status.success());
        let deny = "i32.const 300 i32.const 7 i32.const 10 i32.const 0 i32.const 0 i32.const 0 i32.const 0 i32.const 0 call $begin call $finish";
        let shutdown = "i32.const 1404 i32.const 0 i32.const 0 i32.const 0 i32.const 0 i32.const 0 i32.const 0 i32.const 0 call $begin call $finish";
        let one = r#"{"grants":[],"limits":{"pages":257,"queue":1},"stopOnResult":42}"#;
        for (batch, reason) in [
            (format!("{deny} {deny}"), "platform event queue exceeded"),
            (
                format!("{shutdown} {deny}"),
                "shutdown must be the final command",
            ),
        ] {
            fs::write(&file, guest(&format!("{batch} i32.const 42"))).unwrap();
            let failed = run(one, &[]);
            assert!(!failed.status.success(), "{failed:?}");
            assert!(
                String::from_utf8_lossy(&failed.stderr).contains(reason),
                "{failed:?}"
            );
        }
        fs::write(&file, guest(&format!("{deny} {shutdown} i32.const 17"))).unwrap();
        let stopped = run(one, &[]);
        assert!(stopped.status.success(), "{stopped:?}");
        assert_eq!(stopped.stdout, b"Result: i32(17)\n");
        fs::write(&file,guest("i32.const 1404 i32.const 0 i32.const 0 i32.const 0 i32.const 0 i32.const 0 i32.const 0 i32.const 0 call $begin i32.const 50")).unwrap();
        let failed = run(allowed, &[]);
        assert!(
            String::from_utf8_lossy(&failed.stderr).contains("unfinished wire command"),
            "{failed:?}"
        );
    }
}
