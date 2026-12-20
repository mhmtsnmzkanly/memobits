mod common;
use common::Fixture;
#[test]
fn time_and_randomness_are_independent_and_support_fixed_memory() {
    let f = Fixture::new("sample-grants");
    for mode in ["required", "optional"] {
        f.write("project.toml",format!("[package]\nname='sample'\n[host.cli]\nallocator='fixed'\nentry='main::main'\npermissions.{mode}=['wall','monotonic','random']\n"));
        let body = if mode == "required" {
            r#"
    let start := time::elapsed_ns();
    let now := time::unix_ms();
    let bits := random::next_u32();
    if time::elapsed_ns() < start { return 0; }
    42"#
        } else {
            r#"
    let start := try time::elapsed_ns() else err {return 1;};
    let now := try time::unix_ms() else err {return 2;};
    let bits := try random::next_u32() else err {return 3;};
    42"#
        };
        f.write(
            "src/main.mb",
            format!("use host::cli::{{time, random}}; fn main() -> i32 {{ {body} }}"),
        );
        let build = f.run(&["build", "--core"]);
        assert!(build.status.success(), "{build:?}");
        for engine in [
            "wasmi",
            #[cfg(feature = "wasmtime")]
            "wasmtime",
        ] {
            for (grant, value) in [
                ("wall,random", 1),
                ("monotonic,random", 2),
                ("wall,monotonic", 3),
                ("random,monotonic,wall", 42),
                ("all", 42),
            ] {
                let out = f.run(&[
                    "run",
                    "--engine",
                    engine,
                    "target/cli/sample.wasm",
                    "--allow",
                    grant,
                ]);
                if mode == "required" && value != 42 {
                    assert!(!out.status.success());
                    assert!(out.stdout.is_empty());
                } else {
                    assert_eq!(
                        String::from_utf8_lossy(&out.stdout),
                        format!("Result: i32({value})\n"),
                        "{out:?}"
                    );
                }
            }
        }
    }
}
