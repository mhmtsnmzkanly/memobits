use memobits_package_abi::{
    artifact::{Allocator, Header, Kind},
    PackageIdentity,
};
use std::{fs, process::Command};

#[test]
fn standalone_checks_the_envelope_and_denied_imports_cannot_do_io() {
    let dir = std::env::temp_dir().join(format!("mb-runner-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let file = dir.join("guest.wasm");
    // Deliberately bypass the compiler wrapper to exercise the runtime boundary.
    let wasm = wat::parse_str(
        r#"(module
        (import "memobits:console" "write_i32" (func $write (param i32)))
        (func (export "main") (result i32) i32.const 5 call $write i32.const 42))"#,
    )
    .unwrap();
    let mut h = Header {
        package: PackageIdentity {
            name: "guest".into(),
            version: None,
        },
        host: "cli".into(),
        entry: Some("main::main".into()),
        kind: Kind::Application,
        allocator: Allocator::Growable,
        stack_size: 4096,
        dependencies: vec![],
        required: vec![],
        optional: vec!["console".into()],
    };
    for engine in [
        "run",
        #[cfg(feature = "wasmtime")]
        "exec",
    ] {
        let help = Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
            .args([engine, "--help"])
            .output()
            .unwrap();
        assert!(help.status.success());
        assert_eq!(
            String::from_utf8_lossy(&help.stdout).contains("exec"),
            cfg!(feature = "wasmtime")
        );
        let run = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
                .current_dir(&dir)
                .args([engine, "guest.wasm"])
                .args(args)
                .output()
                .unwrap()
        };
        fs::write(&file, &wasm).unwrap();
        assert!(!run(&["--allow", "all"]).status.success());
        fs::write(&file, h.append(&wasm).unwrap()).unwrap();
        for host in ["core", "unknown"] {
            h.host = host.into();
            fs::write(&file, h.append(&wasm).unwrap()).unwrap();
            let rejected = run(&["--allow", "all"]);
            assert!(!rejected.status.success());
            assert!(rejected.stdout.is_empty());
        }
        h.host = "cli".into();
        fs::write(&file, h.append(&wasm).unwrap()).unwrap();
        let denied = run(&[]);
        assert!(!denied.status.success());
        assert!(denied.stdout.is_empty());
        let allowed = run(&["--allow", "console"]);
        assert_eq!(
            allowed.stdout, b"Host i32: 5\nResult: i32(42)\n",
            "{allowed:?}"
        );
        assert!(!run(&["--allow", "other"]).status.success());
        assert!(!run(&["--fuel", "0"]).status.success());
        assert!(
            String::from_utf8_lossy(&run(&["--entry", "--no-fuel-limit"]).stderr).contains("Usage")
        );
        assert!(!run(&["--project", "project.toml"]).status.success());
        std::mem::swap(&mut h.optional, &mut h.required);
        fs::write(&file, h.append(&wasm).unwrap()).unwrap();
        let missing = run(&[]);
        assert!(missing.stdout.is_empty());
        assert!(String::from_utf8_lossy(&missing.stderr).contains("missing required capability"));
        std::mem::swap(&mut h.optional, &mut h.required);
    }
    for command in ["build", "test", "check", "init"] {
        assert!(!Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
            .current_dir(&dir)
            .arg(command)
            .output()
            .unwrap()
            .status
            .success());
    }
    fs::remove_file(file).unwrap();
    fs::remove_dir(dir).unwrap();
}
