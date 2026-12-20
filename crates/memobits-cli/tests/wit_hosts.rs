mod common;
use common::Fixture;
use memobits_runner::wit;
use std::fs;

#[test]
fn checked_wit_contract_matches_every_operation() {
    let mut resolve = wit_parser::Resolve::default();
    let package = resolve.push_str("host.wit", wit::CONTRACT).unwrap();
    let package = &resolve.packages[package];
    assert_eq!(package.name.to_string(), "memobits:host@1.0.0");
    let scalar = |ty| match ty {
        wit::Scalar::S32 => wit_parser::Type::S32,
        wit::Scalar::U32 => wit_parser::Type::U32,
        wit::Scalar::S64 => wit_parser::Type::S64,
    };
    let mut count = 0;
    for (name, id) in &package.interfaces {
        for (member, func) in &resolve.interfaces[*id].functions {
            let op = wit::from_component(&format!("memobits:host/{name}@1.0.0"), member).unwrap();
            assert_eq!(
                func.params,
                op.param
                    .into_iter()
                    .map(|p| ("value".into(), scalar(p)))
                    .collect::<Vec<_>>()
            );
            assert_eq!(func.result, op.result.map(scalar));
            assert_eq!(wit::from_core(op.module, op.name).unwrap().member, member);
            count += 1;
        }
    }
    assert_eq!(count, wit::OPERATIONS.len());
}

#[test]
fn component_host_interfaces_are_versioned_and_keep_independent_grants() {
    let f = Fixture::new("wit-hosts");
    f.write("project.toml","[package]\nname='wit-hosts'\n[host.cli]\nentry='main::main'\npermissions.required=['args','monotonic','wall','random']\npermissions.optional=['console','env','fs_read','fs_write','http']\n");
    f.write("src/main.mb",r#"use host::{args, monotonic, wall, random, console, env, fs_read, fs_write, http};
fn main() -> i32 {
    if !args::Permission::args() || args::count() != 2 {return 1;}
    if env::Permission::env() || fs_read::Permission::fs_read() || fs_write::Permission::fs_write() || http::Permission::http() {return 2;}
    let start := monotonic::elapsed_ns();
    let now := wall::unix_ms();
    let sample := random::next_u32();
    if monotonic::elapsed_ns() < start {return 3;}
    if console::Permission::console() {
        try console::write_byte(65) else err {return 4;};
        try console::flush(1) else err {return 5;};
        let terminal := try console::is_terminal(1) else err {return 6;};
    }
    42
}"#);
    let built = f.run(&["build", "--component", "--output", "app.wasm"]);
    assert!(built.status.success(), "{built:?}");
    let wasm = fs::read(f.0.join("app.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&wasm).unwrap()
    else {
        panic!("expected component")
    };
    let imports = &resolve.worlds[world].imports;
    assert_eq!(imports.len(), 9);
    for item in imports.values() {
        let wit_parser::WorldItem::Interface { id, .. } = item else {
            panic!("expected an interface")
        };
        assert_eq!(
            resolve.packages[resolve.interfaces[*id].package.unwrap()]
                .name
                .to_string(),
            "memobits:host@1.0.0"
        );
    }
    let core = f.run(&["build", "--output", "core.wasm"]);
    assert!(core.status.success(), "{core:?}");
    for grant in ["args,wall,random,monotonic", "all"] {
        for command in [
            &["run"][..],
            &["run", "core.wasm"],
            #[cfg(feature = "wasmtime")]
            &["exec", "core.wasm"],
            #[cfg(feature = "wasmtime")]
            &["exec", "app.wasm"],
        ] {
            let out = f.run(&[command, &["--allow", grant, "--", "a", "b"]].concat());
            assert!(out.status.success(), "{out:?}");
            let prefix = if grant == "all" { "A" } else { "" };
            assert_eq!(
                String::from_utf8_lossy(&out.stdout),
                format!("{prefix}Result: i32(42)\n"),
                "{out:?}"
            );
        }
    }
}

#[test]
fn memory_dependent_imports_cannot_replace_component_artifacts() {
    let f = Fixture::new("wit-shape");
    f.write("project.toml","[package]\nname='wit-shape'\n[host.cli]\nentry='main::main'\npermissions.required=['args']\n");
    f.write(
        "src/main.mb",
        "use host::args; fn main() -> i32 { if args::get(0).is_some() {1} else {2} }",
    );
    f.write("app.wasm", "existing");
    let out = f.run(&["build", "--component", "--output", "app.wasm"]);
    assert!(!out.status.success());
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("unsupported component host import"),
        "{out:?}"
    );
    assert_eq!(fs::read(f.0.join("app.wasm")).unwrap(), b"existing");
}
