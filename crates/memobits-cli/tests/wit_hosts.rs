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
    let matches = |expected, actual| {
        use wit_parser::{Type, TypeDefKind};
        match (expected, actual) {
            (wit::ValueType::S32, Type::S32)
            | (wit::ValueType::U32, Type::U32)
            | (wit::ValueType::S64, Type::S64)
            | (wit::ValueType::Text, Type::String) => true,
            (wit::ValueType::Bytes, Type::Id(id)) => {
                matches!(resolve.types[id].kind, TypeDefKind::List(Type::U8))
            }
            (wit::ValueType::Line, Type::Id(id)) => {
                matches!(resolve.types[id].kind,TypeDefKind::Option(Type::Id(inner)) if matches!(resolve.types[inner].kind,TypeDefKind::List(Type::U8)))
            }
            _ => false,
        }
    };
    let mut count = 0;
    for (name, id) in &package.interfaces {
        for (member, func) in &resolve.interfaces[*id].functions {
            let op = wit::from_component(&format!("memobits:host/{name}@1.0.0"), member).unwrap();
            assert_eq!(func.params.len(), op.parameters().count());
            for ((name, actual), (key, expected)) in func.params.iter().zip(op.parameters()) {
                assert_eq!(name, key);
                assert!(matches(expected, *actual));
            }
            assert_eq!(func.result.is_some(), op.result.is_some());
            if let (Some(ty), Some(expected)) = (func.result, op.result) {
                assert!(matches(expected, ty));
            }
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
    f.write("src/main.mb",r#"use host::cli::{args, time, random, io, env, fs, http};
fn main() -> i32 {
    if !args::Permission::args() || args::count() != 2 {return 1;}
    if env::Permission::env() || fs::ReadPermission::fs_read() || fs::WritePermission::fs_write() || http::Permission::http() {return 2;}
    let start := time::elapsed_ns();
    let now := time::unix_ms();
    let sample := random::next_u32();
    if time::elapsed_ns() < start {return 3;}
    if io::Permission::console() {
        try io::write_byte(65) else err {return 4;};
        try io::flush(1) else err {return 5;};
        let terminal := try io::is_terminal(1) else err {return 6;};
    }
    42
}"#);
    let built = f.run(&["build", "--output", "app.wasm"]);
    assert!(built.status.success(), "{built:?}");
    let wasm = fs::read(f.0.join("app.wasm")).unwrap();
    let wit_parser::decoding::DecodedWasm::Component(resolve, world) =
        wit_parser::decoding::decode(&wasm).unwrap()
    else {
        panic!("expected component")
    };
    let mut printed = wit_parser::Resolve::default();
    let text = fs::read_to_string(f.0.join("app.wit")).unwrap();
    let package = printed.push_str("app.wit", &text).unwrap();
    let printed_world = printed.select_world(&[package], None).unwrap();
    let names = |r: &wit_parser::Resolve, w: wit_parser::WorldId| {
        let w = &r.worlds[w];
        let keys = |map: &wit_parser::World| {
            (
                map.imports
                    .keys()
                    .map(|k| r.name_world_key(k))
                    .collect::<Vec<_>>(),
                map.exports
                    .keys()
                    .map(|k| r.name_world_key(k))
                    .collect::<Vec<_>>(),
            )
        };
        (w.name.clone(), keys(w))
    };
    assert_eq!(names(&resolve, world), names(&printed, printed_world));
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
    let core = f.run(&["build", "--core", "--output", "core.wasm"]);
    assert!(core.status.success(), "{core:?}");
    for grant in ["args,wall,random,monotonic", "all"] {
        for command in [
            &["run"][..],
            &["run", "core.wasm"],
            #[cfg(feature = "wasmtime")]
            &["run", "--engine", "wasmtime", "core.wasm"],
            #[cfg(feature = "wasmtime")]
            &["run", "--engine", "wasmtime", "app.wasm"],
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

#[cfg(feature = "wasmtime")]
#[test]
fn component_text_buffers_and_file_grants_round_trip() {
    let f = Fixture::new("wit-transfer");
    f.write("project.toml","[package]\nname='transfer'\n[host.cli]\nentry='main::main'\npermissions.required=['console','args','env','fs_read','fs_write']\n");
    f.write(
        "src/main.mb",
        r#"use host::cli::{io,fs,env,args};
    fn main() -> i32 {
        let argument := args::get(0) ?? "missing"; io::println(argument.borrow());
        if env::get("PATH").is_none() {return 1;}
        let input := fs::read("source") ?? "missing";
        if fs::create("report",input.borrow()) != 1 {return 2;}
        let line := io::read_line() ?? "missing"; io::print(line.borrow());
        var data: array<u8, 2> = [0;2];
        if io::read_into(data.share()) != 2 {return 3;}
        io::write_bytes(data.borrow());
        io::flush(1);
        42
    }"#,
    );
    f.write("in", "héllo");
    let build = f.run(&["build", "--output", "app.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert!(!f
        .run(&["run", "--engine", "wasmtime", "app.wasm"])
        .status
        .success());
    assert!(!f.0.join("out").exists());
    let run = f.run_with_stdin(
        &[
            "run",
            "--engine",
            "wasmtime",
            "app.wasm",
            "--allow",
            "console,args",
            "--allow-env",
            "PATH",
            "--allow-read",
            "source=in",
            "--allow-write",
            "report=out",
            "--",
            "世界",
        ],
        b"line\nAB",
    );
    assert!(run.status.success(), "{run:?}");
    assert_eq!(run.stdout, "世界\nlineABResult: i32(42)\n".as_bytes());
    assert_eq!(fs::read_to_string(f.0.join("out")).unwrap(), "héllo");
}

#[test]
fn generated_world_tracks_the_artifact_and_preserves_user_files() {
    let f = Fixture::new("wit-publication");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let component = ["build", "--output", "demo.wasm"];
    let core = ["build", "--core", "--output", "demo.wasm"];
    let bytes = |name: &str| fs::read(f.0.join(name)).unwrap();
    assert!(f.run(&component).status.success());
    let old = ["demo.wasm", "demo.json", "demo.wit"].map(bytes);
    f.write("src/main.mb", "fn main() -> i32 { missing() }");
    assert!(!f.run(&component).status.success());
    assert_eq!(old, ["demo.wasm", "demo.json", "demo.wit"].map(bytes));
    f.write("src/main.mb", "fn main() -> i32 { 43 }");
    f.write("demo.wit", "// user changes");
    for args in [&core[..], &component[..]] {
        assert!(!f.run(args).status.success());
        assert_eq!(bytes("demo.wasm"), old[0]);
        assert_eq!(bytes("demo.json"), old[1]);
        assert_eq!(bytes("demo.wit"), b"// user changes");
    }
    fs::write(f.0.join("demo.wit"), &old[2]).unwrap();
    assert!(f.run(&core).status.success());
    assert!(!f.0.join("demo.wit").exists());
    assert!(f.run(&component).status.success());
    assert_eq!(bytes("demo.wit"), old[2]);
    assert!(f.run(&["build"]).status.success());
    assert!(f.0.join("target/cli/demo.component.wit").is_file());
    assert!(f.run(&["clean"]).status.success());
    assert!(!f.0.join("target/cli/demo.component.wit").exists());
}

#[test]
fn default_component_lifts_outcomes_from_host_adapter_memory() {
    let f = Fixture::new("host-outcome-memory");
    f.write("project.toml","[package]\nname='demo'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n");
    f.write(
        "src/main.mb",
        r#"use host::cli::io;
fn main() -> i32 ! Error { io::write_str("ok "); Ok(42) }"#,
    );
    let result = f.run(&["build", "--output", "demo.wasm"]);
    assert!(result.status.success(), "{result:?}");
    assert!(f.0.join("demo.wit").is_file());
    #[cfg(feature = "wasmtime")]
    assert_eq!(
        f.run(&[
            "run",
            "--engine",
            "wasmtime",
            "demo.wasm",
            "--allow",
            "console"
        ])
        .stdout,
        b"ok Result: Ok(i32(42))\n"
    );
}

#[test]
fn run_chooses_the_encoding_even_when_the_filename_suggests_core() {
    let f = Fixture::new("encoding-selection");
    f.write(
        "project.toml",
        "[package]\nname='demo'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    assert!(f.run(&["build", "--output", "core.wasm"]).status.success());
    let out = f.run(&["run", "core.wasm"]);
    #[cfg(feature = "wasmtime")]
    assert_eq!(out.stdout, b"Result: i32(42)\n", "{out:?}");
    #[cfg(not(feature = "wasmtime"))]
    assert!(
        !out.status.success()
            && String::from_utf8_lossy(&out.stderr).contains("Components require Wasmtime"),
        "{out:?}"
    );
    let denied = f.run(&["run", "core.wasm", "--engine", "wasmi"]);
    assert!(!denied.status.success() && denied.stdout.is_empty());
    assert!(f
        .run(&["build", "--core", "--output", "demo.component.wasm"])
        .status
        .success());
    assert_eq!(
        f.run(&["run", "demo.component.wasm"]).stdout,
        b"Result: i32(42)\n"
    );
}
