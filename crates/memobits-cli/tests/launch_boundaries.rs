mod common;
use common::Fixture;

#[test]
fn core_launch_checks_named_files_before_entry_in_both_engines() {
    let fixture = Fixture::new("launch-boundaries");
    fixture.write(
        "project.toml",
        "[package]\nname='boundary'\n[host.cli]\nentry='main::main'\npermissions.required=['fs_read','console','args']\n",
    );
    fixture.write("input.txt", "héllo");
    fixture.write(
        "src/main.mb",
        r#"
use host::cli::{fs, args, io};
fn main() -> i32 {
    io::write_str("entered");
    io::write_error("diagnostic");
    if args::count() != 1 || !(args::get(0) ?? "").starts_with("démo") { return 1; }
    let Some(value) := fs::read("source") else { return 9; };
    io::write_str(value.borrow());
    17
}
"#,
    );
    let build = fixture.run(&["build", "--core", "--output", "boundary.wasm"]);
    assert!(build.status.success(), "{build:?}");
    for engine in ["wasmi", "wasmtime"] {
        if engine == "wasmtime" && !cfg!(feature = "wasmtime") {
            continue;
        }
        let run = |flags: &[&str]| {
            fixture.run(
                &[
                    &[
                        "run",
                        "--engine",
                        engine,
                        "boundary.wasm",
                        "--project",
                        "project.toml",
                    ][..],
                    flags,
                ]
                .concat(),
            )
        };
        let denied = run(&["--allow", "all", "--allow-cwd", "WORKDIR", "--", "démo"]);
        assert!(!denied.status.success(), "{denied:?}");
        assert!(denied.stdout.is_empty(), "{denied:?}");
        assert!(
            String::from_utf8_lossy(&denied.stderr).contains("fs_read"),
            "{denied:?}"
        );
        let missing = run(&[
            "--allow",
            "all",
            "--allow-read",
            "source=missing.txt",
            "--",
            "démo",
        ]);
        assert!(!missing.status.success(), "{missing:?}");
        assert!(missing.stdout.is_empty(), "{missing:?}");
        assert!(!missing.stderr.is_empty(), "{missing:?}");
        assert!(
            !String::from_utf8_lossy(&missing.stderr).contains("diagnostic"),
            "{missing:?}"
        );
        let wrong = run(&[
            "--allow",
            "all",
            "--allow-read",
            "other=input.txt",
            "--exit-code",
            "--",
            "démo",
        ]);
        assert_eq!(wrong.status.code(), Some(9), "{wrong:?}");
        assert_eq!(wrong.stdout, b"entered");
        assert_eq!(wrong.stderr, b"diagnostic");
        let allowed = run(&[
            "--allow",
            "all",
            "--allow-read",
            "source=input.txt",
            "--exit-code",
            "--",
            "démo",
        ]);
        assert_eq!(allowed.status.code(), Some(17), "{allowed:?}");
        assert_eq!(allowed.stdout, "enteredhéllo".as_bytes());
        assert_eq!(allowed.stderr, b"diagnostic");
    }
}
