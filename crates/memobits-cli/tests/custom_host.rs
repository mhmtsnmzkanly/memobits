mod common;
use common::Fixture;
use memobits_runner::{Engine, Launch, Registry, RunOptions, RunValue, Scalar, Value};
use std::sync::{
    atomic::{AtomicUsize, Ordering},
    Arc,
};

fn build(mode: &str, body: &str) -> Fixture {
    let f = Fixture::new("custom-host");
    f.write(
        "project.toml",
        format!(
            r#"[package]
name='custom-host'
[host.cli]
entry='main::main'
permissions.{mode}=['custom']
[host.cli.custom]
score={{params=['i32','i64','f32','f64'],result='i32'}}
observe={{params=['i32'],result='unit'}}
"#
        ),
    );
    f.write(
        "src/main.mb",
        format!("use host::cli::custom as app; fn main() -> i32 {{ {body} }}"),
    );
    let out = f.run(&["build", "--core"]);
    assert!(out.status.success(), "{out:?}");
    f
}
fn engines() -> Vec<Engine> {
    vec![
        Engine::Interpreter,
        #[cfg(feature = "wasmtime")]
        Engine::Wasmtime,
    ]
}

#[test]
fn typed_custom_calls_release_captures_on_success_trap_and_validation_failure() {
    let f = build(
        "required",
        r#"app::observe(7); app::score(2, 3, 4.5f32, 6.25f64)"#,
    );
    let wasm = f.0.join(f.app_path());
    assert!(!f.run(&["run", "--allow", "all"]).status.success());
    let targets = engines()
        .into_iter()
        .map(|e| (wasm.clone(), e))
        .collect::<Vec<_>>();
    #[cfg(feature = "wasmtime")]
    let targets = {
        let mut targets = targets;
        let out = f.run(&["build", "--output", "callbacks.wasm"]);
        assert!(out.status.success(), "{out:?}");
        targets.push((f.0.join("callbacks.wasm"), Engine::Wasmtime));
        targets
    };
    for (wasm, engine) in targets {
        for mode in ["ok", "error", "wrong", "missing", "bad_result", "panic"] {
            let calls = Arc::new(AtomicUsize::new(0));
            let mut registry = Registry::default();
            let observed = calls.clone();
            registry
                .register("observe", &[Scalar::I32], None, move |args| {
                    if args != [Value::I32(7)] {
                        return Err("wrong observation".into());
                    }
                    observed.fetch_add(1, Ordering::Relaxed);
                    Ok(None)
                })
                .unwrap();
            if mode != "missing" {
                let shape = [Scalar::I32, Scalar::I64, Scalar::F32, Scalar::F64];
                registry
                    .register(
                        "score",
                        if mode == "wrong" { &[] } else { &shape },
                        Some(Scalar::I32),
                        move |args| {
                            if args
                                != [
                                    Value::I32(2),
                                    Value::I64(3),
                                    Value::F32(4.5),
                                    Value::F64(6.25),
                                ]
                            {
                                return Err("wrong arguments".into());
                            }
                            match mode {
                                "error" => Err("host failure".into()),
                                "panic" => panic!("host panic"),
                                "bad_result" => Ok(Some(Value::I64(42))),
                                _ => Ok(Some(Value::I32(42))),
                            }
                        },
                    )
                    .unwrap();
            }
            let result = Launch::default().with_custom(registry).run(
                &wasm,
                "main",
                engine,
                &RunOptions::default(),
            );
            if mode == "ok" {
                assert_eq!(result.unwrap(), RunValue::I32(42));
            } else {
                assert!(result.is_err(), "{mode}");
            }
            assert_eq!(
                calls.load(Ordering::Relaxed),
                usize::from(!matches!(mode, "wrong" | "missing")),
                "{mode}"
            );
            assert_eq!(Arc::strong_count(&calls), 1, "{mode}");
        }
    }
}

#[test]
fn optional_custom_calls_short_circuit_without_registration() {
    let f = build(
        "optional",
        r#"let n := try app::score(2, 3, 4.5f32, 6.25f64) else err {return err.code as i32;}; n"#,
    );
    for engine in engines() {
        let wasm = f.0.join(f.app_path());
        assert_eq!(
            Launch::default()
                .run(&wasm, "main", engine, &RunOptions::default())
                .unwrap(),
            RunValue::I32(1)
        );
        let mut registry = Registry::default();
        registry
            .register(
                "score",
                &[Scalar::I32, Scalar::I64, Scalar::F32, Scalar::F64],
                Some(Scalar::I32),
                |_| Ok(Some(Value::I32(42))),
            )
            .unwrap();
        assert_eq!(
            Launch::default()
                .with_custom(registry)
                .run(&wasm, "main", engine, &RunOptions::default())
                .unwrap(),
            RunValue::I32(42)
        );
    }
}

#[test]
fn manifest_rejects_invalid_types_and_reserved_names() {
    for declaration in [
        "granted={params=[],result='i32'}",
        "bad={params=['string'],result='i64'}",
        "bad={params=['unit'],result='unit'}",
        "bad={params=[],result='bytes'}",
        "",
    ] {
        let text=format!("[package]\nname='bad'\n[host.cli]\nentry='main::main'\npermissions.required=['custom']\n[host.cli.custom]\n{declaration}\n");
        assert!(
            memobits_project::Manifest::parse(&text).is_err(),
            "{declaration}"
        );
    }
}
