use memobits_package_abi::{
    artifact::{Allocator, Header, Kind},
    PackageIdentity,
};
use std::{fs, process::Command};

#[test]
fn standalone_reports_its_target_and_provider_without_an_artifact() {
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
            .arg("--version")
            .args(args)
            .output()
            .unwrap()
    };
    let text = run(&[]);
    assert!(text.status.success() && text.stderr.is_empty());
    assert!(text
        .stdout
        .starts_with(concat!("mb-runtime ", env!("CARGO_PKG_VERSION"), " ").as_bytes()));
    let result = run(&["--json"]);
    assert!(result.status.success() && result.stderr.is_empty());
    let report: serde_json::Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(report["tool"], "mb-runtime");
    assert_eq!(report["target"], env!("MEMOBITS_TARGET"));
    assert_eq!(
        report["formats"]["provider"],
        memobits_host::PROVIDER_VERSION
    );
    assert_eq!(
        report["profile"],
        if cfg!(feature = "wasmtime") {
            "default"
        } else {
            "light"
        }
    );
    let invalid = run(&["--json", "extra"]);
    assert!(!invalid.status.success() && invalid.stdout.is_empty());
}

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
        dependency_memory: Default::default(),
        required: vec![],
        optional: vec!["console".into()],
    };
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let help = Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
            .args(["run", "--engine", engine, "--help"])
            .output()
            .unwrap();
        assert!(help.status.success());
        assert!(!String::from_utf8_lossy(&help.stdout).contains("exec"));
        let run = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
                .current_dir(&dir)
                .args(["run", "--engine", engine, "guest.wasm"])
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
        let status = run(&["--allow", "console", "--exit-code"]);
        assert_eq!(status.status.code(), Some(42), "{status:?}");
        assert_eq!(status.stdout, b"Host i32: 5\n");
        let duplicate = run(&["--exit-code", "--exit-code", "--allow", "console"]);
        assert!(duplicate.stdout.is_empty());
        assert!(!duplicate.status.success());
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

fn library(name: &str) -> Header {
    Header {
        package: PackageIdentity {
            name: name.into(),
            version: None,
        },
        host: "cli".into(),
        entry: None,
        kind: Kind::Library,
        allocator: Allocator::Growable,
        stack_size: 4096,
        dependencies: vec![],
        dependency_memory: Default::default(),
        required: vec![],
        optional: vec![],
    }
}

fn link(
    parent: &mut Header,
    child: &Header,
    external: bool,
) -> memobits_package_abi::BundledDependency {
    use memobits_package_abi::artifact::{digest, Dependency};
    let wasm = child.append(b"\0asm\x01\0\0\0").unwrap();
    parent.dependencies = vec![Dependency {
        package: library("child").package,
        sha256: digest(&wasm),
        external,
    }];
    memobits_package_abi::BundledDependency {
        module: "memobits:package:child".into(),
        exports: vec![],
        wasm,
    }
}

#[test]
fn a_matching_digest_cannot_substitute_a_different_package() {
    use memobits_runner::verify_linked;
    for external in [false, true] {
        let mut parent = library("root");
        let dep = link(&mut parent, &library("other"), external);
        assert!(verify_linked(&parent, &[dep], external)
            .unwrap_err()
            .to_string()
            .contains("identity"));
        let mut child = library("child");
        let dep = link(&mut parent, &child, external);
        verify_linked(&parent, &[dep], external).unwrap();
        child.required.push("console".into());
        let dep = link(&mut parent, &child, external);
        // A dual-purpose application can export a pure function.
        verify_linked(&parent, &[dep], external).unwrap();
    }
}

#[test]
fn external_locator_must_be_present_and_match_the_artifact() {
    let dir = std::env::temp_dir().join(format!("mb-runner-locator-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let file = dir.join("guest.wasm");
    let locator = file.with_extension("json");
    let mut root = library("root");
    link(&mut root, &library("child"), true);
    let wasm = root.append(b"\0asm\x01\0\0\0").unwrap();
    assert!(memobits_runner::verify(&file, &wasm, &root).is_err());
    let json = root.locator_json("guest.wasm", &wasm).unwrap();
    fs::write(&locator, &json).unwrap();
    memobits_runner::verify(&file, &wasm, &root).unwrap();
    fs::write(
        &locator,
        String::from_utf8(json).unwrap().replace("child", "other"),
    )
    .unwrap();
    assert!(memobits_runner::verify(&file, &wasm, &root).is_err());
    fs::remove_file(locator).unwrap();
    fs::remove_dir(dir).unwrap();
}

fn console_package(header: Option<&Header>) -> Vec<u8> {
    let child = wat::parse_str(
        r#"(module
      (import "memobits:console" "console_granted" (func $query (result i32)))
      (func (export "answer") (result i32) call $query))"#,
    )
    .unwrap();
    let root = wat::parse_str(
        r#"(module
      (import "memobits:package:child" "answer" (func $answer (result i32)))
      (func (export "main") (result i32) call $answer))"#,
    )
    .unwrap();
    bundle_child(header, &child, &root)
}

fn bundle_child(header: Option<&Header>, child: &[u8], root: &[u8]) -> Vec<u8> {
    use memobits_package_abi::{
        append_bundled_dependency, FunctionSignature, PackageExport, PackageInterface, ValueType,
    };
    let api = PackageInterface::new(
        library("child").package,
        vec![PackageExport {
            alias: "answer".into(),
            target: "api::answer".into(),
            signature: FunctionSignature {
                parameters: vec![],
                result: Some(ValueType::I32),
            },
        }],
    )
    .unwrap();
    let mut child = api.append_to_wasm(child).unwrap();
    if let Some(h) = header {
        child = h.append(&child).unwrap();
    }
    append_bundled_dependency(root, "memobits:package:child", &["answer".into()], &child).unwrap()
}

#[test]
fn linked_console_imports_obey_both_library_requests_and_startup_grants() {
    use memobits_runtime::{run_with_capabilities, RunOptions, RunValue};
    for engine in [
        run_with_capabilities
            as fn(
                &[u8],
                &str,
                &RunOptions,
                &[memobits_host::HostCapability],
            ) -> Result<RunValue, memobits_runtime::RunError>,
        #[cfg(feature = "wasmtime")]
        memobits_runtime::exec_with_capabilities,
    ] {
        let mut child = library("child");
        let call = |header: Option<&Header>, caps: &[memobits_host::HostCapability]| {
            engine(
                &console_package(header),
                "main",
                &RunOptions::default(),
                caps,
            )
        };
        let allowed = memobits_host::console::GRANTS;
        let denied = &[memobits_host::HostCapability::ConsoleDenied];
        assert!(call(None, allowed).is_err());
        assert!(call(Some(&child), allowed).is_err());
        child.required.push("console".into());
        assert!(call(Some(&child), denied).is_err());
        assert_eq!(call(Some(&child), allowed), Ok(RunValue::I32(1)));
        std::mem::swap(&mut child.required, &mut child.optional);
        assert!(call(Some(&child), &[]).is_err());
        assert_eq!(call(Some(&child), denied), Ok(RunValue::I32(0)));
        assert_eq!(call(Some(&child), allowed), Ok(RunValue::I32(1)));
    }
}

#[test]
fn denied_raw_console_imports_trap_without_side_effects() {
    use memobits_runtime::{run_with_capabilities, RunOptions, RunValue};
    for (name, params, result, args) in [
        ("write_byte", "(param i32)", "", "i32.const 65"),
        (
            "write_bytes",
            "(param i32 i32)",
            "(result i32)",
            "i32.const 0 i32.const 1",
        ),
        (
            "write_error",
            "(param i32 i32)",
            "",
            "i32.const 0 i32.const 1",
        ),
        ("flush", "(param i32)", "", "i32.const 1"),
        ("is_terminal", "(param i32)", "(result i32)", "i32.const 1"),
    ] {
        let wasm = wat::parse_str(format!(
            r#"(module
            (import "memobits:console" "{name}" (func $op {params} {result}))
            (memory (export "memory") 1) (data (i32.const 0) "A")
            (func (export "main") {result} {args} call $op))"#
        ))
        .unwrap();
        for engine in [
            run_with_capabilities
                as fn(
                    &[u8],
                    &str,
                    &RunOptions,
                    &[memobits_host::HostCapability],
                ) -> Result<RunValue, memobits_runtime::RunError>,
            #[cfg(feature = "wasmtime")]
            memobits_runtime::exec_with_capabilities,
        ] {
            let error = engine(
                &wasm,
                "main",
                &RunOptions::default(),
                &[memobits_host::HostCapability::ConsoleDenied],
            )
            .unwrap_err();
            assert!(
                error.to_string().contains("permission denied"),
                "{name}: {error}"
            );
        }
    }
}

#[test]
fn raw_argument_reads_require_a_grant_even_with_guest_arguments() {
    let path = std::env::temp_dir().join(format!("mb-args-{}.wasm", std::process::id()));
    let mut h = library("inputs");
    h.kind = Kind::Application;
    h.entry = Some("main::main".into());
    h.optional.push("args".into());
    let wasm = wat::parse_str(
        r#"(module
        (import "memobits:args" "count" (func $count (result i32)))
        (func (export "main") (result i32) call $count))"#,
    )
    .unwrap();
    fs::write(&path, h.append(&wasm).unwrap()).unwrap();
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let run = |flags: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
                .args(["run", "--engine", engine])
                .arg(&path)
                .args(flags)
                .args(["--", "--allow", "args", ""])
                .output()
                .unwrap()
        };
        let denied = run(&[]);
        assert!(!denied.status.success());
        assert!(denied.stdout.is_empty());
        let allowed = run(&["--allow", "args"]);
        assert_eq!(allowed.stdout, b"Result: i32(3)\n", "{allowed:?}");
    }
    fs::remove_file(path).unwrap();
}

#[test]
fn raw_file_creation_needs_an_explicit_target_and_valid_memory() {
    let dir = std::env::temp_dir().join(format!("mb-files-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut header = library("files");
    header.kind = Kind::Application;
    header.entry = Some("main::main".into());
    header.optional.push("fs_write".into());
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        for (ptr, grant, expected) in [(3, false, false), (65535, true, false), (3, true, true)] {
            let wasm=wat::parse_str(format!(r#"(module
                (import "memobits:fs_write" "create" (func $create (param i32 i32 i32 i32) (result i32)))
                (memory (export "__mb_entry_memory_v1") 1)
                (data (i32.const 0) "outhello")
                (func (export "main") (result i32)
                   i32.const 0 i32.const 3 i32.const {ptr} i32.const 5 call $create))"#)).unwrap();
            fs::write(dir.join("app.wasm"), header.append(&wasm).unwrap()).unwrap();
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_mb-runtime"));
            cmd.current_dir(&dir)
                .args(["run", "--engine", engine, "app.wasm", "--allow", "all"]);
            if grant {
                cmd.args(["--allow-write", "out=target.txt"]);
            }
            let out = cmd.output().unwrap();
            assert_eq!(out.status.success(), expected, "{out:?}");
            let target = dir.join("target.txt");
            assert_eq!(target.exists(), expected);
            if expected {
                assert_eq!(fs::read(&target).unwrap(), b"hello");
                fs::remove_file(target).unwrap();
            }
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn scripted_services_are_repeatable_and_check_physical_types() {
    use memobits_host::{
        inputs::Access,
        samples::{Samples, Source},
        Host,
    };
    use memobits_runtime::{run_with_host, RunError, RunOptions, RunValue};
    let wasm = wat::parse_str(
        r#"(module
        (import "memobits:wall" "unix_ms" (func $wall (result i64)))
        (import "memobits:monotonic" "elapsed_ns" (func $elapsed (result i64)))
        (import "memobits:random" "next_u32" (func $random (result i32)))
        (func (export "main") (result i64)
           call $wall call $elapsed i64.add call $random i64.extend_i32_u i64.add))"#,
    )
    .unwrap();
    let bad = wat::parse_str(
        r#"(module
        (import "memobits:wall" "unix_ms" (func $bad (result i32)))
        (func (export "main") (result i32) call $bad))"#,
    )
    .unwrap();
    for engine in [
        run_with_host as fn(&[u8], &str, &RunOptions, &Host) -> Result<RunValue, RunError>,
        #[cfg(feature = "wasmtime")]
        memobits_runtime::exec_with_host,
    ] {
        let mut host = Host {
            samples: Samples {
                wall: Access::Granted(Source::script(vec![-1, 0])),
                monotonic: Access::Granted(Source::script(vec![1, 2])),
                random: Access::Granted(Source::script(vec![42, u32::MAX])),
            },
            ..Host::default()
        };
        let invoke =
            |bytes: &[u8], host: &Host| engine(bytes, "main", &RunOptions::default(), host);
        assert!(matches!(
            invoke(&bad, &host),
            Err(RunError::UnsupportedImport { .. })
        ));
        assert_eq!(invoke(&wasm, &host).unwrap(), RunValue::I64(42));
        assert_eq!(invoke(&wasm, &host).unwrap(), RunValue::I64(4294967297));
        assert!(invoke(&wasm, &host).is_err());
        host.samples = Samples::native(Some(true), Some(true), Some(false));
        assert!(invoke(&wasm, &host).is_err());
    }
}

#[test]
fn custom_grants_cover_only_declared_dependencies_and_preflight_the_entire_graph() {
    use memobits_host::{
        custom::{Kind, Registry, Value},
        inputs::Access,
        Host,
    };
    use memobits_runtime::{run_with_host, RunError, RunOptions, RunValue};
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    let child = wat::parse_str(
        r#"(module
   (import "memobits:custom" "score" (func $score (result i32)))
   (func $begin call $score drop) (start $begin)
   (func (export "answer") (result i32) call $score))"#,
    )
    .unwrap();
    let root = |extra: &str| {
        wat::parse_str(format!(
            r#"(module
  (import "memobits:package:child" "answer" (func $answer (result i32)))
  {extra}
  (func (export "main") (result i32) call $answer))"#
        ))
        .unwrap()
    };
    for engine in [
        run_with_host as fn(&[u8], &str, &RunOptions, &Host) -> Result<RunValue, RunError>,
        #[cfg(feature = "wasmtime")]
        memobits_runtime::exec_with_host,
    ] {
        let count = Arc::new(AtomicUsize::new(0));
        let calls = count.clone();
        let mut registry = Registry::default();
        registry
            .register("score", &[], Some(Kind::I32), move |_| {
                calls.fetch_add(1, Ordering::Relaxed);
                Ok(Some(Value::I32(42)))
            })
            .unwrap();
        let mut host = Host {
            custom: Access::Granted(registry),
            ..Host::default()
        };
        let invoke = |child_header: &Header, extra: &str, host: &Host| {
            engine(
                &bundle_child(Some(child_header), &child, &root(extra)),
                "main",
                &RunOptions::default(),
                host,
            )
        };
        let mut header = library("child");
        assert!(invoke(&header, "", &host).is_err());
        header.required.push("custom".into());
        let conflict = r#"(import "memobits:custom" "score" (func (result i64)))"#;
        assert!(invoke(&header, conflict, &host).is_err());
        assert_eq!(count.load(Ordering::Relaxed), 0);
        assert_eq!(invoke(&header, "", &host).unwrap(), RunValue::I32(42));
        assert_eq!(count.load(Ordering::Relaxed), 2);
        host.custom = Access::Denied;
        assert!(invoke(&header, "", &host).is_err());
        header.optional = std::mem::take(&mut header.required);
        assert!(invoke(&header, "", &host).is_err());
        assert_eq!(count.load(Ordering::Relaxed), 2);

        let unary = wat::parse_str(
            r#"(module
              (import "memobits:custom" "echo" (func $echo (param i32) (result i32)))
              (func (export "answer") (result i32) i32.const 7 call $echo))"#,
        )
        .unwrap();
        let bytes = bundle_child(Some(&header), &unary, &root(""));
        let mut registry = Registry::default();
        registry
            .register("echo", &[Kind::I32], Some(Kind::I32), |args| {
                Ok(Some(args[0]))
            })
            .unwrap();
        host.custom = Access::Granted(registry);
        assert_eq!(
            engine(&bytes, "main", &RunOptions::default(), &host),
            Ok(RunValue::I32(7))
        );
        host.custom = Access::Denied;
        assert!(matches!(
            engine(&bytes, "main", &RunOptions::default(), &host),
            Err(RunError::Trap(_))
        ));
        let mut registry = Registry::default();
        registry
            .register("echo", &[Kind::I32], Some(Kind::I32), |_| {
                Ok(Some(Value::I64(7)))
            })
            .unwrap();
        host.custom = Access::Granted(registry);
        assert!(matches!(
            engine(&bytes, "main", &RunOptions::default(), &host),
            Err(RunError::Trap(_))
        ));
    }
}

#[test]
fn http_exchanges_are_per_execution_and_cancelled_on_traps() {
    use memobits_host::{
        http::{Destinations, Event, Exchange, Transport},
        inputs::Access,
        Host,
    };
    use memobits_runtime::{run_with_host, RunError, RunOptions, RunValue};
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    };
    struct Pending(Arc<AtomicUsize>);
    struct Adapter(Arc<AtomicUsize>);
    impl Transport for Adapter {
        fn start(&self, _: &str, _: std::time::Instant) -> Box<dyn Exchange> {
            Box::new(Pending(self.0.clone()))
        }
    }
    impl Exchange for Pending {
        fn poll(&mut self) -> Event {
            Event::Pending
        }
    }
    impl Drop for Pending {
        fn drop(&mut self) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    let wasm = wat::parse_str(
        r#"(module
    (import "memobits:http" "start" (func $start (param i32)(result i32)))
    (func (export "main")(result i32) i32.const 7 call $start)
    (func (export "fail")(result i32) i32.const 7 call $start drop unreachable))"#,
    )
    .unwrap();
    for engine in [
        run_with_host as fn(&[u8], &str, &RunOptions, &Host) -> Result<RunValue, RunError>,
        #[cfg(feature = "wasmtime")]
        memobits_runtime::exec_with_host,
    ] {
        let count = Arc::new(AtomicUsize::new(0));
        let mut grants = Destinations::default();
        grants.grant(7, "https://service.example/report").unwrap();
        let provider = grants.bind(Adapter(count.clone())).unwrap();
        let mut host = Host::default();
        host.inputs.http = Access::Denied;
        assert!(engine(&wasm, "main", &RunOptions::default(), &host).is_err());
        assert_eq!(count.load(Ordering::Relaxed), 0);
        host.inputs.http = Access::Granted(provider);
        assert!(engine(&wasm, "fail", &RunOptions::default(), &host).is_err());
        assert_eq!(count.load(Ordering::Relaxed), 1);
        for expected in 2..=3 {
            assert_eq!(
                engine(&wasm, "main", &RunOptions::default(), &host).unwrap(),
                RunValue::I32(1)
            );
            assert_eq!(count.load(Ordering::Relaxed), expected);
        }
    }
}

#[test]
fn every_provider_distinguishes_absence_from_denied_raw_calls() {
    use memobits_host::{
        inputs::{Access, Inputs},
        samples::Samples,
        Host, HostCapability,
    };
    use memobits_runtime::{run_with_host, RunError, RunOptions, RunValue};
    let denied = Host {
        capabilities: vec![HostCapability::ConsoleDenied],
        inputs: Inputs {
            args: Access::Denied,
            env: Access::Denied,
            reads: Access::Denied,
            writes: Access::Denied,
            http: Access::Denied,
        },
        samples: Samples::native(Some(false), Some(false), Some(false)),
        custom: Access::Denied,
    };
    for (service, operation, arity, result) in [
        ("console", "read_scalar", 0, "i32"),
        ("console", "write_i32", 1, ""),
        ("console", "write_scalar", 1, ""),
        ("console", "write_str", 2, ""),
        ("console", "write_error", 2, ""),
        ("console", "write_byte", 1, ""),
        ("console", "write_bytes", 2, "i32"),
        ("console", "flush", 1, ""),
        ("console", "is_terminal", 1, "i32"),
        ("console", "read_line_len", 0, "i32"),
        ("console", "read_line_copy", 2, ""),
        ("console", "read_into", 2, "i32"),
        ("console", "read_line_into", 2, "i32"),
        ("args", "count", 0, "i32"),
        ("args", "get_len", 1, "i32"),
        ("args", "get_copy", 3, ""),
        ("env", "get_copy", 4, ""),
        ("fs_read", "get_copy", 4, ""),
        ("env", "get_len", 2, "i32"),
        ("fs_read", "get_len", 2, "i32"),
        ("fs_write", "create", 4, "i32"),
        ("wall", "unix_ms", 0, "i64"),
        ("monotonic", "elapsed_ns", 0, "i64"),
        ("random", "next_u32", 0, "i32"),
        ("custom", "compute", 1, "i32"),
        ("http", "start", 1, "i32"),
        ("http", "poll", 1, "i32"),
        ("http", "close", 1, "i32"),
        ("http", "body_len", 1, "i32"),
        ("http", "body_copy", 3, ""),
    ] {
        let query = if service == "console" {
            "console_granted"
        } else {
            "granted"
        };
        // Invalid pointers ensure denial precedes any access to guest memory.
        let params = "(param i32) ".repeat(arity);
        let args = "i32.const -1 ".repeat(arity);
        let wasm = wat::parse_str(format!(
            r#"(module
            (import "memobits:{service}" "{query}" (func $query (result i32)))
            (import "memobits:{service}" "{operation}" (func $op {params} (result {result})))
            (func (export "check") (result i32) call $query call $query i32.or)
            (func (export "raw") (result {result}) {args} call $op))"#
        ))
        .unwrap();
        for engine in [
            run_with_host as fn(&[u8], &str, &RunOptions, &Host) -> Result<RunValue, RunError>,
            #[cfg(feature = "wasmtime")]
            memobits_runtime::exec_with_host,
        ] {
            let run = |entry, host: &Host| engine(&wasm, entry, &RunOptions::default(), host);
            assert!(
                matches!(
                    run("check", &Host::default()),
                    Err(RunError::UnsupportedImport { .. })
                ),
                "{service}.{operation}"
            );
            assert_eq!(
                run("check", &denied),
                Ok(RunValue::I32(0)),
                "{service}.{operation}"
            );
            let error = run("raw", &denied).unwrap_err();
            assert!(
                error.to_string().contains("permission denied"),
                "{service}.{operation}: {error}"
            );
        }
    }
}

#[test]
fn frozen_application_header_survives_upgrade_with_bounded_execution() {
    // This wire fixture is independent of the current Header encoder.
    let bytes = wat::parse_str(r#"(module
        (@custom "memobits.artifact" "\02\04args\01\050.1.0\00\03cli\01\0amain::main\00\80\50\01\07console\00\00\00")
        (import "memobits:console" "write_i32" (func $write (param i32)))
        (memory 1 1)
        (func (export "main") (result i32)
            (local $n i32)
            (loop $again
                i32.const 1 memory.grow i32.const -1 i32.ne if unreachable end
                memory.size i32.const 1 i32.ne if unreachable end
                local.get $n i32.const 1 i32.add local.tee $n
                i32.const 64 i32.lt_u br_if $again)
            i32.const 42 call $write
            i32.const 7)
        (func (export "spin") (loop $forever br $forever)))"#).unwrap();
    let header = Header::read(&bytes).unwrap().unwrap();
    assert_eq!(header.required, ["console"]);
    let dir = std::env::temp_dir().join(format!("mb-upgrade-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let file = dir.join("old.wasm");
    let offset = bytes.windows(6).position(|v| v == b"\x02\x04args").unwrap();
    let mut future = bytes.clone();
    future[offset] = 3;
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let invoke = |args: &[&str]| {
            Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
                .current_dir(&dir)
                .args(["run", "--engine", engine, "old.wasm"])
                .args(args)
                .output()
                .unwrap()
        };
        fs::write(&file, &bytes).unwrap();
        let denied = invoke(&[]);
        assert!(!denied.status.success());
        assert!(denied.stdout.is_empty());
        let exhausted = invoke(&["--allow", "console", "--entry", "spin", "--fuel", "1000"]);
        assert!(!exhausted.status.success());
        assert!(exhausted.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&exhausted.stderr).contains("fuel exhausted"),
            "{exhausted:?}"
        );
        for _ in 0..2 {
            let ok = invoke(&["--allow", "console"]);
            assert!(ok.status.success(), "{ok:?}");
            assert_eq!(ok.stdout, b"Host i32: 42\nResult: i32(7)\n");
            assert!(ok.stderr.is_empty());
        }
        for malformed in [&future[..], &bytes[..offset + 3], &bytes[..7]] {
            fs::write(&file, malformed).unwrap();
            let bad = invoke(&["--allow", "console"]);
            assert!(!bad.status.success(), "{bad:?}");
            assert!(bad.stdout.is_empty());
        }
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn runtime_detects_components_without_executing_on_an_incompatible_engine() {
    let file = std::env::temp_dir().join(format!("mb-autodetect-{}.wasm", std::process::id()));
    let component = wat::parse_str(
        r#"(component
        (core module $m (func (export "main") (result i32) i32.const 42))
        (core instance $i (instantiate $m))
        (func (export "main") (result s32) (canon lift (core func $i "main"))))"#,
    )
    .unwrap();
    let header = Header {
        package: PackageIdentity {
            name: "demo".into(),
            version: None,
        },
        host: "cli".into(),
        entry: Some("main::main".into()),
        kind: Kind::Application,
        allocator: Allocator::Growable,
        stack_size: 4096,
        dependencies: vec![],
        dependency_memory: Default::default(),
        required: vec![],
        optional: vec![],
    };
    fs::write(&file, header.append(&component).unwrap()).unwrap();
    let run = |cmd: &str, flags: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
            .arg(cmd)
            .arg(&file)
            .args(flags)
            .output()
            .unwrap()
    };
    let selected = run("run", &[]);
    let denied = run("run", &["--engine", "wasmi"]);
    let obsolete = run("exec", &[]);
    fs::remove_file(&file).unwrap();
    assert!(!obsolete.status.success());
    assert!(!denied.status.success() && denied.stdout.is_empty());
    #[cfg(feature = "wasmtime")]
    assert_eq!(selected.stdout, b"Result: i32(42)\n", "{selected:?}");
    #[cfg(not(feature = "wasmtime"))]
    for result in [selected, denied] {
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(!result.status.success() && result.stdout.is_empty());
        assert!(error.contains("Components require Wasmtime"));
        assert!(error.contains("mb build --core"));
    }
}

#[test]
fn standalone_unsigned_display_preserves_guest_arguments_and_defaults() {
    let dir = std::env::temp_dir().join(format!("mb-unsigned-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let file = dir.join("bits.wasm");
    let mut header = library("bits");
    header.kind = Kind::Application;
    header.entry = Some("main::main".into());
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_mb-runtime"))
            .arg("run")
            .arg(&file)
            .args(args)
            .output()
            .unwrap()
    };
    let flag = "--display-unsigned";
    for args in [[flag, flag], [flag, "--exit-code"], ["--exit-code", flag]] {
        let rejected = run(&args);
        assert!(!rejected.status.success() && rejected.stdout.is_empty());
        assert!(String::from_utf8_lossy(&rejected.stderr).contains(flag));
    }
    for (ty, value, signed, unsigned) in [
        ("i32", "-1", "i32(-1)", "u32(4294967295)"),
        ("i64", "-1", "i64(-1)", "u64(18446744073709551615)"),
        ("f64", "1.5", "f64(1.5)", "f64(1.5)"),
    ] {
        let wasm = wat::parse_str(format!(
            r#"(module (func (export "main") (result {ty}) {ty}.const {value}))"#
        ))
        .unwrap();
        fs::write(&file, header.append(&wasm).unwrap()).unwrap();
        let default = run(&["--", flag]);
        assert!(default.status.success(), "{default:?}");
        assert_eq!(default.stdout, format!("Result: {signed}\n").as_bytes());
        for engine in [
            "wasmi",
            #[cfg(feature = "wasmtime")]
            "wasmtime",
        ] {
            let explicit = run(&["--engine", engine, flag]);
            assert!(explicit.status.success(), "{explicit:?}");
            assert_eq!(explicit.stdout, format!("Result: {unsigned}\n").as_bytes());
        }
    }
    fs::remove_file(file).unwrap();
    fs::remove_dir(dir).unwrap();
}
