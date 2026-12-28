mod common;
use common::Fixture;
use std::fs;

#[test]
fn initialized_application_runs_and_tests_its_entry() {
    let f = Fixture::new("memobits-starter");
    assert!(f.run(&["init"]).status.success());
    assert!(f.run(&["fmt", "--check"]).status.success());
    assert!(f.run(&["check"]).status.success());
    assert_eq!(f.run(&["run"]).stdout, b"Result: i32(42)\n");
    let tested = f.run(&["test"]);
    assert!(tested.status.success(), "{tested:?}");
    assert!(String::from_utf8_lossy(&tested.stdout).contains("1 passed"));

    let starter = fs::read_to_string(f.0.join("src/main.mb")).unwrap();
    f.write("src/main.mb", starter.replacen("42", "41", 1));
    let failed = f.run(&["test"]);
    assert!(!failed.status.success(), "{failed:?}");
    assert!(String::from_utf8_lossy(&failed.stdout).contains("1 failed"));
}

#[test]
fn host_selection_changes_output_entry_and_transitive_source_policy() {
    let f = Fixture::new("memobits-host-selection");
    f.write(
        "project.toml",
        r#"[package]
name = "packet"
[host.cli]
entry = "main::start"
[host.core]
entry = "main::compute"
[host.core.dependencies.codec]
type = "source"
path = "lib/project.toml"
external = true
import = ["api::answer"]
"#,
    );
    f.write(
        "src/main.mb",
        "fn start() -> i32 { 1 } fn compute() -> i32 { 42 }",
    );
    f.write(
        "lib/project.toml",
        r#"[package]
name = "codec"
[host.cli.exports]
other = "api::other"
[host.core]
strip = true
[host.core.exports]
answer = "api::answer"
"#,
    );
    f.write(
        "lib/src/api.mb",
        "pub fn answer(i: i32) -> i32 { 42 / i } pub fn other() -> i32 { 0 }",
    );
    let cli = f.run(&["build", "--core"]);
    assert!(cli.status.success(), "{cli:?}");
    assert_eq!(
        f.run(&["run", "target/cli/packet.wasm"]).stdout,
        b"Result: i32(1)\n"
    );
    f.write(
        "src/main.mb",
        "use codec::answer; fn compute() -> i32 { answer(1) }",
    );
    let core = f.run(&["build", "--core", "--host", "core"]);
    assert!(core.status.success(), "{core:?}");
    let path = "target/core/packet.wasm";
    assert_eq!(f.run(&["run", path]).stdout, b"Result: i32(42)\n");
    let child = fs::read(f.0.join(format!("{path}.dependencies/dependency-0000.wasm"))).unwrap();
    assert!(!child
        .windows(memobits_runtime::TRAP_SECTION.len())
        .any(|w| w == memobits_runtime::TRAP_SECTION.as_bytes()));
    assert!(!f
        .run(&["build", "--core", "--host", "absent"])
        .status
        .success());
}

#[test]
fn header_requests_do_not_grant_access_and_locator_carries_no_permissions() {
    let f = Fixture::new("memobits-host-permissions");
    f.write(
        "project.toml",
        r#"[package]
name = "print"
[host.cli]
entry = "main::start"
permissions.required = ["console"]
"#,
    );
    f.write(
        "src/main.mb",
        "use host::cli::io::write_i32; fn start() -> i32 { write_i32(1); 42 }",
    );
    let out = f.run(&["build", "--core"]);
    assert!(out.status.success(), "{out:?}");
    let file = "target/cli/print.wasm";
    let path = f.0.join(file);
    let wasm = fs::read(&path).unwrap();
    let header = memobits_package_abi::artifact::Header::read(&wasm)
        .unwrap()
        .unwrap();
    assert_eq!(header.required, ["console"]);
    let json = fs::read_to_string(path.with_extension("json")).unwrap();
    assert!(!json.contains("console"));
    assert!(!json.contains("required"));
    let denied = f.run(&["run"]);
    assert!(denied.stdout.is_empty());
    assert!(String::from_utf8_lossy(&denied.stderr).contains("--allow console"));
    let allowed = f.run(&["run", "--allow", "console"]);
    assert_eq!(allowed.stdout, b"Host i32: 1\nResult: i32(42)\n");
    fs::remove_file(f.0.join("project.toml")).unwrap();
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let refused = f.run(&["run", "--engine", engine, file]);
        assert!(!refused.status.success());
        assert!(refused.stdout.is_empty());
        assert!(String::from_utf8_lossy(&refused.stderr).contains("--allow console"));
        let result = f.run(&["run", "--engine", engine, file, "--allow", "all"]);
        assert_eq!(result.stdout, allowed.stdout);
        assert!(!f
            .run(&["run", "--engine", engine, file, "--allow", "bogus"])
            .status
            .success());
    }
    fs::write(
        path.with_extension("json"),
        json.replace("print.wasm", "../other.wasm"),
    )
    .unwrap();
    let rejected = f.run(&["run", file, "--allow", "all"]);
    assert!(!rejected.status.success());
    assert!(rejected.stdout.is_empty());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("locator"));
}

#[test]
fn refuse_to_replace_unrelated_artifact_companions() {
    let f = Fixture::new("memobits-preserve-output");
    assert!(f.run(&["init"]).status.success());
    f.write("data.json", "unrelated");
    f.write("tests.wasm.dependencies/notes.txt", "notes");
    f.write("old.wasm/keep", "keep");
    for (output, other, contents) in [
        ("data.wasm", "data.json", "unrelated"),
        ("tests.wasm", "tests.wasm.dependencies/notes.txt", "notes"),
        ("old.wasm", "old.wasm/keep", "keep"),
    ] {
        for mode in [
            vec!["build", "--core", "--output", output],
            vec!["build", "--tests", "--output", output],
        ] {
            assert!(!f.run(&mode).status.success());
            assert_eq!(fs::read_to_string(f.0.join(other)).unwrap(), contents);
        }
    }
}

#[test]
fn external_packages_are_linked_and_verified_in_tests() {
    let f = Fixture::new("memobits-linked-tests");
    f.write("project.toml","[package]\nname='root'\n[host.cli]\nentry='main::main'\n[dependencies.codec]\ntype='source'\npath='lib'\nexternal=true\nimport=['api::answer']\n");
    f.write(
        "lib/project.toml",
        "[package]\nname='codec'\n[exports]\nanswer='api::answer'\n",
    );
    f.write("lib/src/api.mb", "pub fn answer(i: i32) -> i32 { 42 / i }");
    f.write("src/main.mb","use codec::answer; fn main() -> i32 { answer(1) } test fn works() { assert(answer(1) == 42); }");
    let source = f.run(&["test"]);
    assert!(source.status.success(), "{source:?}");
    let built = f.run(&["build", "--tests", "--output", "t.wasm"]);
    assert!(built.status.success(), "{built:?}");
    assert_eq!(f.run(&["test", "t.wasm"]).stdout, source.stdout);
    let dir = f.0.join("t.wasm.dependencies");
    fs::rename(dir.join("dependency-0000.wasm"), dir.join("other.wasm")).unwrap();
    let manifest = dir.join("manifest.json");
    let forged = fs::read_to_string(&manifest)
        .unwrap()
        .replace("dependency-0000.wasm", "other.wasm");
    fs::write(manifest, forged).unwrap();
    let invalid = f.run(&["test", "t.wasm"]);
    assert!(!invalid.status.success());
    assert!(invalid.stdout.is_empty());
    assert!(f
        .run(&["build", "--core", "--output", "app.wasm"])
        .status
        .success());
    assert!(!f.run(&["test", "app.wasm"]).status.success());
}

#[test]
fn a_flattened_external_closure_needs_only_the_outer_locator() {
    let f = Fixture::new("memobits-nested-locators");
    let mut previous = None;
    for name in ["base", "mid", "outer", "app"] {
        let (target, signature) = if name == "app" {
            ("[host.cli]\nentry='api::main'", "fn main() -> i32")
        } else {
            ("[exports]\nanswer='api::answer'", "pub fn answer() -> i32")
        };
        let mut manifest = format!("[package]\nname='{name}'\n{target}\n");
        let body = if let Some(child) = previous {
            manifest.push_str(&format!("[dependencies.child]\ntype='binary'\npath='{child}.wasm'\nexternal=true\nimport=[]\n"));
            format!("use child::answer as prior; {signature} {{ prior() }}")
        } else {
            format!("{signature} {{ 42 }}")
        };
        f.write("project.toml", manifest);
        f.write("src/api.mb", body);
        let out = format!("{name}.wasm");
        let mut args = vec!["build", "--core", "--output", &out];
        if name != "app" {
            args.push("--lib");
        }
        let result = f.run(&args);
        assert!(result.status.success(), "{name}: {result:?}");
        previous = Some(name);
    }
    assert_eq!(f.run(&["run", "app.wasm"]).stdout, b"Result: i32(42)\n");
    let build = f.run(&["build", "--output", "linked.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert!(!f.0.join("linked.wasm.dependencies").exists());
    #[cfg(feature = "wasmtime")]
    assert_eq!(
        f.run(&["run", "--engine", "wasmtime", "linked.wasm"])
            .stdout,
        b"Result: i32(42)\n"
    );
    let json = fs::read_to_string(f.0.join("outer.json")).unwrap();
    f.write("outer.json", json.replace("outer.wasm", "other.wasm"));
    assert!(!f.run(&["build", "--core"]).status.success());
}

#[test]
fn project_commands_respect_existing_files_and_the_selected_target() {
    let f = Fixture::new("memobits-management");
    assert!(f.run(&["init", "app"]).status.success());
    let manifest = "app/project.toml";
    let source = "app/src/main.mb";
    f.write(
        source,
        "fn main() -> i32 { 10 } fn second() -> i32 { 20 } test fn works() { assert(true); }",
    );
    assert!(!f.run(&["init", "app"]).status.success());
    assert!(fs::read_to_string(f.0.join(source))
        .unwrap()
        .contains("second"));
    let mut text = fs::read_to_string(f.0.join(manifest)).unwrap();
    text.push_str("\n[host.core]\nentry='main::second'\n");
    f.write(manifest, text);
    let run = |cmd: &str| f.run(&[cmd, "--project", manifest, "--host", "core"]);
    assert_eq!(run("info").stdout, run("project").stdout);
    assert_eq!(run("deps").stdout, b"Dependencies (0)\n");
    assert_eq!(run("run").stdout, b"Result: i32(20)\n");
    assert!(run("test").status.success());
    assert!(f.run(&["check", "syntax", source]).status.success());
    let check_lock = || f.run(&["check", "lock", "--project", manifest]);
    assert!(!check_lock().status.success());
    let lock = f.0.join("app/memobits.lock");
    assert!(!lock.exists());
    fs::write(&lock, "stale").unwrap();
    assert!(!check_lock().status.success());
    assert_eq!(fs::read_to_string(lock).unwrap(), "stale");
    fs::remove_file(f.0.join("app/memobits.lock")).unwrap();
    assert!(run("build").status.success());
    assert!(f
        .run(&["build", "--core", "--project", manifest])
        .status
        .success());
    f.write("app/target/core/keep.txt", "keep");
    assert!(run("clean").status.success());
    for file in ["app.wasm", "app.json"] {
        assert!(!f.0.join("app/target/core").join(file).exists());
        assert!(f.0.join("app/target/cli").join(file).is_file());
    }
    assert!(f.0.join("app/target/core/keep.txt").is_file());
}

#[test]
fn optional_console_grants_are_fixed_and_missing_calls_return_permission_errors() {
    let f = Fixture::new("memobits-optional");
    f.write("project.toml","[package]\nname='maybe'\n[host.cli]\nentry='main::main'\npermissions.optional=['console']\n");
    f.write(
        "src/main.mb",
        r#"
use host::cli::io::write_i32;
fn main() -> i32 {
    let granted := host::cli::io::Permission::console();
    try write_i32(9) else err {
        if granted { return -1; }
        if err.code == 1 { return 42; }
        return -2;
    };
    if host::cli::io::Permission::console() { 10 } else { -3 }
}
"#,
    );
    let built = f.run(&["build", "--core"]);
    assert!(built.status.success(), "{built:?}");
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        for mut args in [
            vec!["run", "--engine", engine],
            vec!["run", "--engine", engine, "target/cli/maybe.wasm"],
        ] {
            let denied = f.run(&args);
            assert_eq!(denied.stdout, b"Result: i32(42)\n", "{denied:?}");
            args.extend(["--allow", "console"]);
            let granted = f.run(&args);
            assert_eq!(
                granted.stdout, b"Host i32: 9\nResult: i32(10)\n",
                "{granted:?}"
            );
        }
    }
    #[cfg(feature = "wasmtime")]
    {
        let built = f.run(&["build", "--output", "component.wasm"]);
        assert!(built.status.success(), "{built:?}");
        assert_eq!(
            f.run(&["run", "--engine", "wasmtime", "component.wasm"])
                .stdout,
            b"Result: i32(42)\n"
        );
        assert_eq!(
            f.run(&[
                "run",
                "--engine",
                "wasmtime",
                "component.wasm",
                "--allow",
                "console"
            ])
            .stdout,
            b"Host i32: 9\nResult: i32(10)\n"
        );
    }
    f.write(
        "src/main.mb",
        "use host::console::write_i32; fn main() -> i32 { write_i32(1); 1 }",
    );
    let invalid = f.run(&["check"]);
    assert!(!invalid.status.success());
    assert!(
        String::from_utf8_lossy(&invalid.stderr).contains("host::cli::io"),
        "{invalid:?}"
    );
}

#[test]
fn missing_optional_grants_never_touch_console_buffers() {
    let f = Fixture::new("memobits-optional-buffer");
    f.write("project.toml","[package]\nname='maybe'\n[host.cli]\nentry='main::main'\npermissions.optional=['console']\n");
    f.write(
        "src/main.mb",
        r#"
use host::cli::io::read_into;
use host::cli::io::read_line_into;
use host::cli::io::read_scalar;
use host::cli::io::read_line;
use host::cli::io::write_str;
use host::cli::io::write_scalar;
fn main() -> i32 { 42 }
test fn denied() {
    var data: array<u8, 4> = [1, 2, 3, 4];
    var count: i32 = 0;
    try read_into(data.share()) else err { count += 1; 0 };
    try read_line_into(data.share()) else err { count += 1; 0 };
    try read_scalar() else err { count += 1; 0 };
    let line := try read_line() else err { count += 1; None };
    try write_str("hidden") else err { count += 1; () };
    try write_scalar(65) else err { count += 1; () };
    assert(data[0] == 1);
    assert(data[3] == 4);
    assert(count == 6);
}
"#,
    );
    let tests = f.run(&["test"]);
    assert!(tests.status.success(), "{tests:?}");
    assert!(!String::from_utf8_lossy(&tests.stdout).contains("hidden"));
}

#[test]
fn clean_skips_a_custom_output_named_like_another_target() {
    let f = Fixture::new("memobits-clean-target");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    for file in [
        "target/cli/app.tests.wasm",
        "target/cli/app.component.wasm",
        "target/cli/app.lib.wasm",
    ] {
        assert!(f
            .run(&["build", "--core", "--output", file])
            .status
            .success());
        assert!(f.run(&["clean"]).status.success());
        assert!(f.0.join(file).is_file());
        assert!(f.0.join(file).with_extension("json").is_file());
    }
    assert!(f
        .run(&["build", "--tests", "--output", "tests.wasm"])
        .status
        .success());
    assert!(!f.run(&["test", "tests.wasm", "--locked"]).status.success());
}

#[test]
fn deps_and_locks_keep_the_declared_transitive_source_graph() {
    let f = Fixture::new("memobits-source-edges");
    f.write("project.toml","[package]\nname='app'\n[host.cli]\nentry='main::main'\n[host.core]\nentry='main::main'\n[host.core.dependencies.mid]\ntype='source'\npath='mid'\nexternal=true\nimport=['api::answer']\n");
    f.write("mid/project.toml","[package]\nname='mid'\ndefault_host='core'\n[exports]\nanswer='api::answer'\n[host.core.dependencies.leaf]\ntype='source'\npath='../leaf'\nimport=['api::value']\n");
    f.write(
        "leaf/project.toml",
        "[package]\nname='leaf'\n[exports]\nvalue='api::value'\n",
    );
    f.write("leaf/src/api.mb", "pub fn value() -> i32 { 42 }");
    f.write(
        "mid/src/api.mb",
        "use leaf::value; pub fn answer() -> i32 { value() }",
    );
    f.write("src/main.mb","use mid::answer; fn main() -> i32 { answer() } test fn works() { assert(answer() == 42); }");
    let deps = f.run(&["deps", "--host", "core"]);
    assert!(deps.status.success(), "{deps:?}");
    let text = String::from_utf8(deps.stdout).unwrap();
    assert!(
        text.contains("app::mid") && text.contains("mid::leaf"),
        "{text}"
    );
    assert_eq!(text.matches("(source)").count(), 2);
    assert!(f.run(&["lock", "--host", "core"]).status.success());
    let check = || f.run(&["check", "lock", "--host", "core"]);
    assert!(check().status.success());
    let tests = f.run(&["test", "--host", "core", "--locked"]);
    assert!(tests.status.success(), "{tests:?}");
    f.write(
        "leaf/src/api.mb",
        "// changed\npub fn value() -> i32 { 42 }",
    );
    assert!(!check().status.success());
    for cmd in ["test", "build", "check", "run"] {
        let out = f.run(&[cmd, "--host", "core", "--locked"]);
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("does not match"),
            "{out:?}"
        );
    }
}

#[test]
fn a_bundled_root_dependency_can_satisfy_an_external_child() {
    let f = Fixture::new("memobits-mixed-placement");
    f.write(
        "base/project.toml",
        "[package]\nname='base'\n[exports]\nvalue='api::value'\n",
    );
    f.write("base/src/api.mb", "pub fn value() -> i32 { 21 }");
    f.write("mid/project.toml","[package]\nname='mid'\n[exports]\nanswer='api::answer'\n[dependencies.base]\ntype='binary'\npath='../base.wasm'\nexternal=true\nimport=[]\n");
    f.write(
        "mid/src/api.mb",
        "use base::value; pub fn answer() -> i32 { value() }",
    );
    for name in ["base", "mid"] {
        let out = f.run(&[
            "build",
            "--core",
            "--lib",
            "--project",
            &format!("{name}/project.toml"),
            "--output",
            &format!("{name}.wasm"),
        ]);
        assert!(out.status.success(), "{out:?}");
    }
    f.write("project.toml","[package]\nname='app'\n[host.cli]\nentry='main::main'\n[dependencies.mid]\ntype='binary'\npath='mid.wasm'\nexternal=true\nimport=[]\n[dependencies.base]\ntype='binary'\npath='base.wasm'\nexternal=false\nimport=[]\n");
    f.write("src/main.mb","use mid::answer; use base::value; fn main() -> i32 { answer()+value() } test fn works() { assert(main()==42); }");
    for (cmd, file) in [("run", "app.wasm"), ("test", "tests.wasm")] {
        let direct = f.run(&[cmd]);
        assert!(direct.status.success(), "{direct:?}");
        let mut args = vec!["build", "--output", file];
        if cmd == "test" {
            args.push("--tests");
        } else {
            args.push("--core");
        }
        for _ in 0..2 {
            let built = f.run(&args);
            assert!(built.status.success(), "{built:?}");
            let out = f.run(&[cmd, file]);
            assert_eq!(out.stdout, direct.stdout, "{out:?}");
        }
    }
}

#[test]
fn generated_permission_calls_do_not_bind_user_names_in_nested_entries() {
    let f = Fixture::new("memobits-hygiene");
    f.write("project.toml","[package]\nname='nested'\n[host.cli]\nentry='nested::local::main'\npermissions.optional=['console']\n");
    for name in ["Ok", "Err", "console_granted", "answer"] {
        f.write(
            "src/nested/local.mb",
            format!(
                r#"
use host::cli::io::write_i32;
fn console_granted() -> u32 {{ 0 }}
fn main() -> i32 {{
    let {name}: i32 = 7; try write_i32({name}) else err {{ return 1; }};
    if host::cli::io::Permission::console() {{ 42 }} else {{ 2 }}
}}
"#
            ),
        );
        let denied = f.run(&["run"]);
        assert_eq!(denied.stdout, b"Result: i32(1)\n", "{denied:?}");
        let granted = f.run(&["run", "--allow", "console"]);
        assert_eq!(
            granted.stdout, b"Host i32: 7\nResult: i32(42)\n",
            "{granted:?}"
        );
    }
}

#[test]
fn optional_success_and_error_constructors_ignore_module_bindings() {
    let f = Fixture::new("memobits-shadowed-permission");
    f.write(
        "project.toml",
        "[package]\nname='app'\n[host.cli]\nentry='main::main'\npermissions.optional=['console']\n",
    );
    for shadow in [
        "fn Err(v: Permission) -> () ! Permission { Ok(()) }",
        "fn Ok(v: ()) -> () ! Permission { Err(Permission { code: 9 }) }",
    ] {
        f.write("src/main.mb",format!("{shadow}\nuse host::cli::io::{{Permission, write_i32}};\nfn main() -> u32 {{ try write_i32(10) else e {{ return e.code; }}; 42 }}"));
        assert_eq!(f.run(&["run"]).stdout, b"Result: u32(1)\n");
        assert_eq!(
            f.run(&["run", "--allow", "console"]).stdout,
            b"Host i32: 10\nResult: u32(42)\n"
        );
    }
}

#[test]
fn invalid_console_imports_keep_source_diagnostics_without_internal_names() {
    let f = Fixture::new("memobits-malformed-console");
    let write = "extern fn write_i32(x: i32) -> () ! Permission;";
    for (kind, decl) in [
        ("optional", format!("{write} {write}")),
        (
            "optional",
            format!("{write} extern fn write_scalar(x: u32);"),
        ),
        ("required", "extern fn console_granted() -> u32;".into()),
        ("optional", "extern fn console_granted() -> u32;".into()),
    ] {
        f.write("project.toml",format!("[package]\nname='app'\n[host.cli]\nentry='main::main'\npermissions.{kind}=['console']\n"));
        f.write("src/main.mb", format!("{decl}\nfn main() -> i32 {{ 42 }}"));
        let checked = f.run(&["check"]);
        let text = String::from_utf8_lossy(&checked.stderr);
        assert_eq!(checked.status.code(), Some(1), "{text}");
        assert!(
            text.contains("ME004") && text.contains("main.mb:1"),
            "{text}"
        );
        for internal in ["TE018", "NE001", "NE003", "\0", "invalid span"] {
            assert!(!text.contains(internal), "{text}");
        }
    }
}

#[test]
fn repeated_source_aliases_lower_once_and_respect_the_shared_selection() {
    let f = Fixture::new("memobits-source-aliases");
    f.write(
        "project.toml",
        r#"[package]
name = "app"
[host.cli]
entry = "main::main"
[dependencies.left]
type = "source"
path = "lib"
import = ["api::answer"]
[dependencies.right]
type = "source"
path = "lib/project.toml"
import = ["api::answer"]
"#,
    );
    f.write(
        "lib/project.toml",
        "[package]\nname='codec'\n[exports]\nanswer='api::answer'\nextra='api::extra'\n",
    );
    f.write(
        "lib/src/api.mb",
        "pub fn answer() -> i32 { 21 } pub fn extra() -> i32 { 2 }",
    );
    f.write(
        "src/main.mb",
        "use left::answer as a; use right::answer as b; fn main() -> i32 { a() + b() }",
    );
    let manifest = fs::read_to_string(f.0.join("project.toml")).unwrap();
    for external in [false, true] {
        f.write(
            "project.toml",
            manifest.replace("import =", &format!("external = {external}\nimport =")),
        );
        let run = f.run(&["run"]);
        assert!(run.status.success(), "{run:?}");
        assert!(String::from_utf8_lossy(&run.stdout).contains("42"));
    }
    f.write(
        "project.toml",
        manifest.replacen("import =", "external = true\nimport =", 1),
    );
    let mixed = f.run(&["check"]);
    assert!(!mixed.status.success());
    assert!(
        String::from_utf8_lossy(&mixed.stderr).contains("mix inline and external placement"),
        "{mixed:?}"
    );
    f.write("src/main.mb", "fn main() -> i32 { call() }");
    for (name, valid) in [("answer", true), ("api::extra", false), ("extra", false)] {
        f.write(
            "project.toml",
            format!("{manifest}\n[prelude]\ncall='left::{name}'\n"),
        );
        let check = f.run(&["check"]);
        assert_eq!(check.status.success(), valid, "{name} {check:?}");
    }
    f.write("project.toml", &manifest);
    f.write(
        "src/main.mb",
        "use left::api::extra; fn main() -> i32 { extra() }",
    );
    let hidden = f.run(&["check"]);
    assert!(!hidden.status.success());
    assert!(
        String::from_utf8_lossy(&hidden.stderr).contains("not a selected export"),
        "{hidden:?}"
    );
    f.write(
        "src/main.mb",
        "use left::extra; fn main() -> i32 { extra() }",
    );
    assert!(!f.run(&["check"]).status.success());
    f.write(
        "project.toml",
        manifest.replacen("api::answer", "api::extra", 1),
    );
    let check = f.run(&["check"]);
    assert!(!check.status.success());
    assert!(
        String::from_utf8_lossy(&check.stderr).contains("select different exports"),
        "{check:?}"
    );
}

#[test]
fn diamond_preserves_the_nominal_identity_of_a_shared_dependency() {
    let f = Fixture::new("memobits-diamond");
    f.write("project.toml", "[package]\nname='app'\n[host.cli]\nentry='main::main'\n[dependencies.left]\ntype='source'\npath='left'\nimport=[]\n[dependencies.right]\ntype='source'\npath='right'\nimport=[]\n");
    f.write(
        "src/main.mb",
        "use left::create; use right::read; fn main() -> i32 { read(create()) }",
    );
    f.write("common/project.toml", "[package]\nname='common'\n[exports]\nPoint='api::Point'\nmake='api::make'\nget='api::get'\n");
    f.write("common/src/api.mb", "pub type Point { pub x: i32 } pub fn make() -> Point { Point { x: 42 } } pub fn get(p: Point) -> i32 { p.x }");
    f.write(
        "left/src/api.mb",
        "use base::Point; use base::make; pub fn create() -> Point { make() }",
    );
    f.write(
        "right/src/api.mb",
        "use leaf::Point; use leaf::get; pub fn read(p: Point) -> i32 { get(p) }",
    );
    for external in [false, true] {
        for (side, alias, export) in [("left", "base", "create"), ("right", "leaf", "read")] {
            f.write(format!("{side}/project.toml"), format!("[package]\nname='{side}'\n[exports]\n{export}='api::{export}'\n[dependencies.{alias}]\ntype='source'\npath='../common'\nimport=[]\nexternal={external}\n"));
        }
        let run = f.run(&["run"]);
        assert!(run.status.success(), "{external} {run:?}");
        assert!(String::from_utf8_lossy(&run.stdout).contains("42"));
    }
}

#[test]
fn an_unused_alias_cannot_activate_a_transitive_extension() {
    let f = Fixture::new("memobits-transitive-extension");
    f.write(
        "lib/project.toml",
        "[package]\nname='common'\n[exports]\nPoint='api::Point'\n",
    );
    f.write("lib/src/api.mb", "pub type Point { pub x: i32 } pub extend Point { pub fn doubled(borrow self) -> i32 { self.x * 2 } }");
    f.write("left/project.toml", "[package]\nname='wrapper'\n[exports]\nmake='api::make'\n[dependencies.base]\ntype='source'\npath='../lib'\nimport=[]\n");
    f.write(
        "left/src/api.mb",
        "use base::Point; pub fn make() -> Point { Point { x: 21 } }",
    );
    for alias in ["aaa", "zzz"] {
        f.write("project.toml",format!("[package]\nname='app'\n[host.cli]\nentry='main::main'\n[dependencies.left]\ntype='source'\npath='left'\nimport=[]\n[dependencies.{alias}]\ntype='source'\npath='lib'\nimport=[]\n"));
        let app = "use left; use left::make; fn main() -> i32 { let p := make(); p.doubled() }";
        f.write("src/main.mb", app);
        let check = f.run(&["check"]);
        assert!(!check.status.success());
        assert!(
            String::from_utf8_lossy(&check.stderr).contains("doubled"),
            "{check:?}"
        );
        f.write("src/main.mb", format!("use {alias}; {app}"));
        let run = f.run(&["run"]);
        assert!(run.status.success(), "{run:?}");
        assert!(String::from_utf8_lossy(&run.stdout).contains("42"));
    }
}

#[test]
fn exported_alias_binds_its_public_name_without_an_explicit_as() {
    let f = Fixture::new("memobits-export-name");
    f.write(
        "lib/project.toml",
        "[package]\nname='lib'\n[exports]\nmeaning='api::answer'\n",
    );
    f.write("lib/src/api.mb", "pub fn answer() -> i32 { 42 }");
    f.write(
        "src/main.mb",
        "use lib::meaning; fn main() -> i32 { meaning() }",
    );
    for external in [false, true] {
        f.write("project.toml",format!("[package]\nname='app'\n[host.cli]\nentry='main::main'\n[dependencies.lib]\ntype='source'\npath='lib'\nimport=[]\nexternal={external}\n"));
        let run = f.run(&["run"]);
        assert!(run.status.success(), "{run:?}");
        assert!(String::from_utf8_lossy(&run.stdout).contains("42"));
    }
}

#[test]
fn external_wrapper_cannot_hide_conflicting_source_placement() {
    let f = Fixture::new("memobits-nested-placement");
    f.write(
        "common/project.toml",
        "[package]\nname='common'\n[exports]\nanswer='api::answer'\n",
    );
    f.write("common/src/api.mb", "pub fn answer() -> i32 { 42 }");
    f.write(
        "left/src/api.mb",
        "use base::answer; pub fn get() -> i32 { answer() }",
    );
    f.write("src/main.mb", "use left::get; fn main() -> i32 { get() }");
    for external in [false, true] {
        f.write("left/project.toml",format!("[package]\nname='wrapper'\n[exports]\nget='api::get'\n[dependencies.base]\ntype='source'\npath='../common'\nimport=[]\nexternal={external}\n"));
        f.write("project.toml",format!("[package]\nname='app'\n[host.cli]\nentry='main::main'\n[dependencies.left]\ntype='source'\npath='left'\nimport=[]\nexternal=true\n[dependencies.right]\ntype='source'\npath='common'\nimport=[]\nexternal={}\n",!external));
        for cmd in ["deps", "check", "run", "build"] {
            let out = f.run(&[cmd]);
            assert!(!out.status.success());
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("mix inline and external placement"),
                "{out:?}"
            );
        }
    }
}

#[test]
fn namespaced_and_direct_console_share_permissions_and_component_bindings() {
    let f = Fixture::new("mb-console-namespace");
    f.write("project.toml","[package]\nname='mixed'\n[host.cli]\nentry='main::main'\npermissions.optional=['console']\n");
    f.write(
        "src/main.mb",
        r#"
use host::cli::{io};
use host::cli::io::write_i32;
use host::cli::io::Permission;
fn report() -> () ! Permission { io::write_i32(7) }
fn main() -> i32 {
    try report() else err { return err.code as i32; };
    try write_i32(8) else err { return -1; };
    if host::cli::io::Permission::console() { 42 } else { -2 }
}
"#,
    );
    for (file, component) in [("mixed.wasm", false), ("component.wasm", true)] {
        if component && !cfg!(feature = "wasmtime") {
            continue;
        }
        let mut build = vec!["build", "--output", file];
        if !component {
            build.push("--core");
        }
        let out = f.run(&build);
        assert!(out.status.success(), "{out:?}");
        for engine in [
            "wasmi",
            #[cfg(feature = "wasmtime")]
            "wasmtime",
        ] {
            if component && engine == "wasmi" {
                continue;
            }
            let denied = f.run(&["run", "--engine", engine, file]);
            assert_eq!(denied.stdout, b"Result: i32(1)\n", "{denied:?}");
            let granted = f.run(&["run", "--engine", engine, file, "--allow", "console"]);
            assert_eq!(
                granted.stdout, b"Host i32: 7\nHost i32: 8\nResult: i32(42)\n",
                "{granted:?}"
            );
        }
    }
}

#[test]
fn console_paths_work_outside_entry_and_follow_selected_host() {
    let f = Fixture::new("mb-console-path");
    f.write("project.toml","[package]\nname='display'\n[host.cli]\nentry='main::main'\nallocator='fixed'\npermissions.required=['console']\n[host.core]\nentry='main::main'\n");
    f.write(
        "src/main.mb",
        "use log; fn main() -> i32 { log::emit(); 42 }",
    );
    f.write(
        "src/log.mb",
        r#"use host::cli::io;
use host::cli::io::write_i32;
pub fn emit() { io::write_str("ok"); write_i32(7); host::cli::io::write_scalar(65); }"#,
    );
    let out = f.run(&["run", "--host", "cli", "--allow", "console"]);
    assert_eq!(out.stdout, b"okHost i32: 7\nAResult: i32(42)\n", "{out:?}");
    let core = f.run(&["check", "--host", "core"]);
    assert!(!core.status.success());
    assert!(
        String::from_utf8_lossy(&core.stderr).contains("unavailable for target 'core'"),
        "{core:?}"
    );
    f.write(
        "src/log.mb",
        "use host::cli::io; pub fn emit() { io::read_line(); }",
    );
    let fixed = f.run(&["check", "--host", "cli"]);
    assert!(!fixed.status.success());
    assert!(String::from_utf8_lossy(&fixed.stderr).contains("read_line"));
    f.write(
        "project.toml",
        "[package]\nname='display'\n[host.cli]\nentry='main::main'\n",
    );
    let missing = f.run(&["check"]);
    assert!(!missing.status.success());
    assert!(String::from_utf8_lossy(&missing.stderr).contains("permissions.required"));
}

#[test]
fn console_shares_raw_imports_but_keeps_ownership_adapters() {
    let f = Fixture::new("mb-console-adapters");
    f.write("project.toml","[package]\nname='both'\n[host.cli]\nentry='main::main'\npermissions.required=['console']\n");
    f.write(
        "src/main.mb",
        r#"
use host::cli::io;
use host::cli::io::Permission;
use host::cli::io::read_line;
use host::cli::io::write_owned as write_str;
fn main() -> i32 {
    if !host::cli::io::Permission::console() { return 1; }
    let first := read_line() ?? "empty";
    let second := io::read_line() ?? "empty";
    write_str(first);
    io::write_str(second.borrow());
    io::write_str(second.borrow());
    42
}"#,
    );
    for engine in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        let out = f.run_with_stdin(
            &["run", "--engine", engine, "--allow", "console"],
            b"A\nB\n",
        );
        assert_eq!(out.stdout, b"ABBResult: i32(42)\n", "{out:?}");
    }
}

#[test]
fn ordinary_host_module_names_are_not_provider_imports() {
    let f = Fixture::new("mb-console-local-host");
    f.write(
        "project.toml",
        "[package]\nname='local'\n[host.cli]\nentry='main::main'\n",
    );
    f.write(
        "src/main.mb",
        "use host; fn main() -> i32 { host::answer() }",
    );
    f.write("src/host.mb", "pub fn answer() -> i32 { 42 }");
    let out = f.run(&["run"]);
    assert_eq!(out.stdout, b"Result: i32(42)\n", "{out:?}");
    f.write("src/host/console.mb", "pub fn answer() -> i32 { 1 }");
    let reserved = f.run(&["check"]);
    assert!(!reserved.status.success());
    assert!(
        String::from_utf8_lossy(&reserved.stderr).contains("reserved"),
        "{reserved:?}"
    );
}

#[test]
fn cli_services_preserve_streams_and_require_both_file_grants() {
    let f = Fixture::new("cli-services");
    f.write("project.toml","[package]\nname='files'\n[host.cli]\nentry='main::main'\npermissions.required=['console','fs_write']\n");
    for command in [
        "wasmi",
        #[cfg(feature = "wasmtime")]
        "wasmtime",
    ] {
        for op in ["move", "rename"] {
            f.write(
                "src/main.mb",
                format!(
                    r#"use host::cli::{{io,fs}};
                fn main() -> u32 {{
                    io::write("a"); io::print("b"); io::writeln("c"); io::println("d");
                    io::flush(1); io::flush(2);
                    fs::{op}("source","target")
                }}"#
                ),
            );
            f.write("in", "keep");
            let base = [
                "run",
                "--engine",
                command,
                "--allow",
                "console",
                "--allow-write",
                "target=out",
            ];
            let denied = f.run(&base);
            assert!(denied.status.success(), "{denied:?}");
            assert_eq!(denied.stdout, b"abc\nd\nResult: u32(0)\n");
            let allowed = [&base[..], &["--allow-move", "source=in"]].concat();
            f.write("out", "original");
            assert_eq!(f.run(&allowed).stdout, b"abc\nd\nResult: u32(0)\n");
            assert_eq!(fs::read(f.0.join("out")).unwrap(), b"original");
            fs::remove_file(f.0.join("out")).unwrap();
            assert_eq!(f.run(&allowed).stdout, b"abc\nd\nResult: u32(1)\n");
            assert!(!f.0.join("in").exists());
            assert_eq!(fs::read(f.0.join("out")).unwrap(), b"keep");
            f.write(
                "src/main.mb",
                r#"use host::cli::fs; fn main() -> u32 { fs::delete("target") }"#,
            );
            assert_eq!(f.run(&base).stdout, b"Result: u32(0)\n");
            assert!(f.0.join("out").exists());
            let delete = f.run(&[
                "run",
                "--engine",
                command,
                "--allow",
                "console",
                "--allow-delete",
                "target=out",
            ]);
            assert_eq!(delete.stdout, b"Result: u32(1)\n", "{delete:?}");
            assert!(!f.0.join("out").exists());
        }
    }
}

#[test]
fn cli_io_specializes_each_buffer_width_and_preserves_raw_bytes() {
    let f = Fixture::new("cli-buffers");
    for permission in ["required", "optional"] {
        f.write("project.toml",format!("[package]\nname='buffers'\n[host.cli]\nentry='main::main'\npermissions.{permission}=['console']\n"));
        let call = |s: &str| {
            if permission == "required" {
                s.to_string()
            } else {
                format!("try {s} else err {{ return err.code; }}")
            }
        };
        f.write(
            "src/main.mb",
            format!(
                r#"use host::cli::io;
        fn main() -> u32 {{
            var buffer: array<u8, 2> = [0; 2];
            let suffix: array<u8, 3> = [67, 68, 69];
            let read := {};
            let a := {};
            let b := {};
            read + a + b
        }}"#,
                call("io::read_into(buffer.share())"),
                call("io::write_bytes(buffer.borrow())"),
                call("io::write_bytes(suffix.borrow())")
            ),
        );
        let run = f.run_with_stdin(&["run", "--allow", "console"], b"AB");
        assert!(run.status.success(), "{run:?}");
        assert_eq!(run.stdout, b"ABCDEResult: u32(7)\n");
    }
}

#[test]
fn component_package_permissions_must_be_covered_by_the_root() {
    let f = Fixture::new("component-policy");
    f.write("lib/project.toml","[package]\nname='logger'\n[host.cli]\npermissions.required=['console']\n[exports]\nlog='api::log'\n");
    f.write(
        "lib/src/api.mb",
        "use host::cli::io; pub fn log() -> i32 { io::write_i32(7); 42 }",
    );
    let built = f.run(&[
        "build",
        "--core",
        "--lib",
        "--project",
        "lib/project.toml",
        "--output",
        "log.wasm",
    ]);
    assert!(built.status.success(), "{built:?}");
    f.write(
        "src/main.mb",
        "use logger::log; use host::cli::io; fn main() -> i32 { io::flush(1); log() }",
    );
    for (ty, path) in [("source", "lib"), ("binary", "log.wasm")] {
        let output = format!("{ty}-linked.wasm");
        for kind in ["optional", "required"] {
            f.write("project.toml",format!("[package]\nname='app'\n[host.cli]\nentry='main::main'\npermissions.{kind}=['console']\n[dependencies.logger]\ntype='{ty}'\npath='{path}'\nmemory='isolated'\nimport=[]\n"));
            let build = f.run(&["build", "--output", &output]);
            if kind == "optional" {
                assert!(
                    !build.status.success()
                        && String::from_utf8_lossy(&build.stderr).contains("permissions"),
                    "{build:?}"
                );
                assert!(!f.0.join(&output).exists());
            } else {
                assert!(build.status.success(), "{build:?}");
                #[cfg(feature = "wasmtime")]
                {
                    assert!(!f
                        .run(&["run", "--engine", "wasmtime", &output])
                        .status
                        .success());
                    assert_eq!(
                        f.run(&["run", "--engine", "wasmtime", &output, "--allow", "console"])
                            .stdout,
                        b"Host i32: 7\nResult: i32(42)\n"
                    );
                }
            }
        }
    }
}

#[test]
fn rendered_help_tracks_core_execution_and_file_authority() {
    let f = Fixture::new("rendered-help");
    let help = f.run(&["--help"]);
    assert!(help.status.success());
    let text = String::from_utf8(help.stdout).unwrap();
    for line in [
        "mb platform FILE.wasm --policy POLICY.json [--engine wasmi|wasmtime] [--fuel N] [--exit-code]",
        "--core           Build a Core Wasm module instead of a Component",
        "--exit-code      run or platform: use the guest status and omit the result line",
        "--allow-write NAME=PATH  Permit creation of a new file only",
        "--allow-delete NAME=PATH Permit deletion of a named file",
        "--allow-move NAME=PATH   Permit a move source (destination needs --allow-write)",
    ] {
        assert!(text.lines().any(|s| s.trim() == line), "missing {line}");
    }
    assert!(!text
        .split_whitespace()
        .any(|word| word.trim_end_matches(':') == "exec"));
    f.write(
        "project.toml",
        "[package]\nname='sample'\n[host.cli]\nentry='main::main'\n",
    );
    f.write("src/main.mb", "fn main() -> i32 { 42 }");
    let build = f.run(&["build", "--core", "--output", "sample.wasm"]);
    assert!(build.status.success(), "{build:?}");
    assert!(wasmparser::Parser::is_core_wasm(
        &fs::read(f.0.join("sample.wasm")).unwrap()
    ));
    let result = f.run(&["run", "sample.wasm", "--exit-code"]);
    assert_eq!(result.status.code(), Some(42), "{result:?}");
    assert!(result.stdout.is_empty());
    assert!(!f.run(&["exec", "sample.wasm"]).status.success());
    for flag in ["--allow-move", "--allow-delete"] {
        let bad = f.run(&["run", flag, "missing-assignment"]);
        assert!(!bad.status.success(), "{bad:?}");
        assert!(
            String::from_utf8_lossy(&bad.stderr).contains("NAME=PATH"),
            "{bad:?}"
        );
    }
}
