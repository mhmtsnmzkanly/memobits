mod common;
use common::Fixture;
use std::fs;

fn project(mode: &str, body: &str) -> Fixture {
    let f = Fixture::new("file-grants");
    f.write("project.toml",format!("[package]\nname='files'\n[host.cli]\nentry='main::main'\npermissions.{mode}=['fs_read','fs_write']\n"));
    f.write(
        "src/main.mb",
        format!("use host::{{fs_read,fs_write}}; fn main() -> i32 {{ {body} }}"),
    );
    f.write("input.txt", "héllo");
    f
}

#[test]
fn reads_and_creations_use_only_named_targets() {
    let f = project(
        "required",
        r#"
 if fs_read::get("../input.txt").is_some() {return 1;}
 if fs_read::get("input.txt").is_some() {return 2;}
 if fs_write::create("../output", "bad") != 0 {return 3;}
 if fs_write::create("source", "bad") != 0 {return 4;}
 let value := fs_read::get("source") ?? "missing";
 if fs_write::create("report", value.borrow()) != 1 {return 5;}
 if fs_write::create("report", "again") != 0 {return 6;}
 if fs_read::get("report").is_some() {return 7;}
 42"#,
    );
    let built = f.run(&["build"]);
    assert!(built.status.success(), "{built:?}");
    for engine in [
        "run",
        #[cfg(feature = "wasmtime")]
        "exec",
    ] {
        for target in [&[][..], &["target/cli/files.wasm"][..]] {
            let out = f.run(
                &[
                    &[engine][..],
                    target,
                    &[
                        "--allow-read",
                        "source=input.txt",
                        "--allow-write",
                        "report=output.txt",
                    ],
                ]
                .concat(),
            );
            assert_eq!(out.stdout, b"Result: i32(42)\n", "{out:?}");
            assert_eq!(fs::read_to_string(f.0.join("output.txt")).unwrap(), "héllo");
            fs::remove_file(f.0.join("output.txt")).unwrap();
        }
    }
    for flags in [
        &["--allow", "all"][..],
        &["--allow-read", "source=input.txt"],
        &["--allow-write", "report=output.txt"],
    ] {
        let denied = f.run(&[&["run"][..], flags].concat());
        assert!(!denied.status.success());
        assert!(!f.0.join("output.txt").exists());
    }
}

#[test]
fn optional_grants_are_independent_and_never_overwrite() {
    let f = project(
        "optional",
        r#"
 let created := try fs_write::create("out","demo") else err {return 1;};
 let file := try fs_read::get("in") else err {return 2;};
 if created == 0 && file.is_some() {42} else {0}"#,
    );
    for (flags, result) in [
        (&["run", "--allow", "all"][..], 1),
        (&["run", "--allow-write", "out=result"], 2),
        (
            &[
                "run",
                "--allow-write",
                "out=result",
                "--allow-read",
                "in=input.txt",
            ],
            42,
        ),
    ] {
        let out = f.run(flags);
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            format!("Result: i32({result})\n"),
            "{out:?}"
        );
    }
    assert_eq!(fs::read(f.0.join("result")).unwrap(), b"demo");
}

#[test]
fn malformed_grants_invalid_text_and_aggregate_overflow_stop_startup() {
    let f = project("required", "42");
    f.write("bad", [255u8]);
    f.write("large", vec![b'x'; 1 << 20]);
    for grants in [
        &["../name=input.txt"][..],
        &["a/b=input.txt"],
        &["a\\b=input.txt"],
        &[".=input.txt"],
        &["a="],
        &["=input.txt"],
        &["in=bad"],
        &["in=."],
        &["in=input.txt", "--allow-read", "in=bad"],
        &["in=large", "--allow-read", "second=input.txt"],
    ] {
        let out = f.run(
            &[
                &["run", "--allow-write", "out=report", "--allow-read"][..],
                grants,
            ]
            .concat(),
        );
        assert!(!out.status.success(), "{grants:?} {out:?}");
        assert!(!f.0.join("report").exists());
    }
}

#[cfg(unix)]
#[test]
fn symlinks_are_neither_read_nor_overwritten() {
    let f = project("required", r#"fs_write::create("out","bad") as i32"#);
    std::os::unix::fs::symlink("input.txt", f.0.join("link")).unwrap();
    let out = f.run(&[
        "run",
        "--allow-read",
        "in=link",
        "--allow-write",
        "out=result",
    ]);
    assert!(!out.status.success());
    let out = f.run(&[
        "run",
        "--allow-read",
        "in=input.txt",
        "--allow-write",
        "out=link",
    ]);
    assert_eq!(out.stdout, b"Result: i32(0)\n", "{out:?}");
    assert_eq!(fs::read_to_string(f.0.join("input.txt")).unwrap(), "héllo");
}
