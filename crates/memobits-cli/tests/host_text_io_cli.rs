mod common;

use common::Fixture;
fn fixture() -> Fixture {
    let fixture = Fixture::new("memobits-host-text-io");
    fixture.write(
        "project.toml",
        include_str!("../../../examples/apps/text-io/project.toml"),
    );
    fixture.write(
        "src/main.mb",
        include_str!("../../../examples/apps/text-io/src/main.mb"),
    );
    fixture
}

const TEXT: &[u8] = "café\r\n第二\nlast".as_bytes();

fn assert_echo(output: &std::process::Output, expected: &[u8], context: &str) {
    assert!(output.status.success(), "{context}: {output:?}");
    assert_eq!(output.stdout, expected, "{context}");
    assert!(output.stderr.is_empty(), "{context}: {output:?}");
}

#[test]
fn console_text_io_preserves_utf8_line_endings_and_eof_across_execution_modes() {
    let fixture = fixture();
    let expected = [TEXT, b"Result: i32(0)\n"].concat();

    let source = fixture.run_with_stdin(&["run", "--allow", "console"], TEXT);
    assert_echo(&source, &expected, "source / Wasmi");

    let build = fixture.run(&["build", "--core", "--output", "core.wasm"]);
    assert!(build.status.success(), "{build:?}");
    let core = fixture.run_with_stdin(
        &[
            "run",
            "core.wasm",
            "--project",
            "project.toml",
            "--allow",
            "console",
        ],
        TEXT,
    );
    assert_echo(&core, &expected, "core Wasm / Wasmi");

    #[cfg(feature = "wasmtime")]
    {
        let exec = fixture.run_with_stdin(
            &[
                "run",
                "--engine",
                "wasmtime",
                "core.wasm",
                "--project",
                "project.toml",
                "--allow",
                "console",
            ],
            TEXT,
        );
        assert_echo(&exec, &expected, "core Wasm / Wasmtime");

        let component_build = fixture.run(&["build", "--output", "text.component.wasm"]);
        assert!(component_build.status.success(), "{component_build:?}");
        let component = fixture.run_with_stdin(
            &[
                "run",
                "--engine",
                "wasmtime",
                "text.component.wasm",
                "--project",
                "project.toml",
                "--allow",
                "console",
            ],
            TEXT,
        );
        assert_echo(&component, &expected, "Component / Wasmtime");
    }
}

#[test]
fn console_text_io_rejects_invalid_and_truncated_utf8() {
    let fixture = fixture();
    let build = fixture.run(&["build", "--core", "--output", "core.wasm"]);
    assert!(build.status.success(), "{build:?}");

    let modes = vec![
        vec!["run".to_owned()],
        vec![
            "run".to_owned(),
            "core.wasm".to_owned(),
            "--project".to_owned(),
            "project.toml".to_owned(),
        ],
    ];
    #[cfg(feature = "wasmtime")]
    let modes = {
        let mut modes = modes;
        let component_build = fixture.run(&["build", "--output", "text.component.wasm"]);
        assert!(component_build.status.success(), "{component_build:?}");
        modes.push(vec![
            "run".to_owned(),
            "--engine".to_owned(),
            "wasmtime".to_owned(),
            "core.wasm".to_owned(),
            "--project".to_owned(),
            "project.toml".to_owned(),
        ]);
        modes.push(vec![
            "run".to_owned(),
            "--engine".to_owned(),
            "wasmtime".to_owned(),
            "text.component.wasm".to_owned(),
            "--project".to_owned(),
            "project.toml".to_owned(),
        ]);
        modes
    };

    for (input, label) in [(&b"\xff"[..], "invalid"), (&b"\xe2\x82"[..], "truncated")] {
        for mode in &modes {
            let args = mode
                .iter()
                .map(String::as_str)
                .chain(["--allow", "console"])
                .collect::<Vec<_>>();
            let output = fixture.run_with_stdin(&args, input);
            assert!(!output.status.success(), "{label}, {mode:?}: {output:?}");
            assert!(output.stdout.is_empty(), "{label}, {mode:?}: {output:?}");
            assert!(
                String::from_utf8_lossy(&output.stderr).contains("RE007"),
                "{label}, {mode:?}: {output:?}"
            );
        }
    }
}
