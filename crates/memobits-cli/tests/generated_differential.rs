//! Deterministic generated programs across Core optimization and engine modes.
mod common;
use common::Fixture;
#[path = "../../memobits-wasm/tests/generated_cases/mod.rs"]
mod generated_cases;

#[test]
fn generated_choices_agree_with_host_reference_in_each_engine() {
    let fixture = Fixture::new("generated-differential");
    fixture.write(
        "project.toml",
        "[package]\nname='generated'\n[host.cli]\nentry='app::main'\n",
    );
    let mut source = String::from(generated_cases::DECLARATIONS);
    for seed in 0..32 {
        let (body, expected) = generated_cases::case(seed);
        source.push_str(&format!("fn case_{seed}() -> i32 {{ {body} }}\n"));
        source.push_str(&format!(
            "fn check_{seed}() -> bool {{ case_{seed}() == {expected} }}\n"
        ));
    }
    source.push_str("fn main() -> i32 { ");
    for seed in 0..32 {
        source.push_str(&format!("if !check_{seed}() {{ return -{}; }} ", seed + 1));
    }
    source.push_str("42 }");
    fixture.write("src/app.mb", &source);
    let engines: &[&str] = if cfg!(feature = "wasmtime") {
        &["wasmi", "wasmtime"]
    } else {
        &["wasmi"]
    };
    for flags in [
        &["build", "--core"][..],
        &[
            "build",
            "--core",
            "--fold-constants",
            "--dead-code",
            "--inline-comparisons",
            "--fixed-indices",
            "--return-copies",
        ][..],
    ] {
        let build = fixture.run(flags);
        assert!(build.status.success(), "{flags:?}: {build:?}");
        // A fresh process gets a new hash seed. Remove both outputs so
        // retaining an old publication cannot mask unstable generation.
        let artifact = fixture.0.join(fixture.app_path());
        let locator = artifact.with_extension("json");
        let first = [artifact, locator].map(|path| {
            let bytes = std::fs::read(&path).unwrap();
            std::fs::remove_file(&path).unwrap();
            (path, bytes)
        });
        let again = fixture.run(flags);
        assert!(again.status.success(), "{flags:?}: {again:?}");
        for (path, bytes) in first {
            assert!(
                std::fs::read(&path).unwrap() == bytes,
                "unstable {path:?}: {flags:?}"
            );
        }
        for engine in engines {
            let run = fixture.run(&[
                "run",
                "--engine",
                engine,
                &fixture.app_path(),
                "--fuel",
                "10000000",
            ]);
            assert!(run.status.success(), "{engine}: {run:?}");
            assert_eq!(
                String::from_utf8_lossy(&run.stdout).trim(),
                "Result: i32(42)"
            );
            assert!(run.stderr.is_empty(), "{run:?}");
        }
    }
}

#[test]
fn live_view_conflicts_keep_the_same_diagnostic_in_fresh_processes() {
    let fixture = Fixture::new("generated-conflicts");
    fixture.write(
        "project.toml",
        "[package]\nname='conflicts'\n[host.cli]\nentry='app::main'\n",
    );
    for count in [2, 5, 11] {
        let views = (0..count)
            .map(|i| format!("s.view({i}, 1)"))
            .collect::<Vec<_>>()
            .join(", ");
        fixture.write(
            "src/app.mb",
            format!(
                r#"fn main() -> i32 {{
                var s := "abcdefghijkl";
                let views := [{views}];
                s.push_str("!");
                match views[0] {{ Some(v) => v.len() as i32, None => 0 }}
            }}"#
            ),
        );
        let first = fixture.run(&["check"]);
        assert_eq!(first.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&first.stderr).contains("BE005"));
        for _ in 0..3 {
            let next = fixture.run(&["check"]);
            assert_eq!(next.status.code(), first.status.code());
            assert_eq!(next.stdout, first.stdout);
            assert_eq!(next.stderr, first.stderr);
        }
    }
}

#[test]
fn generic_template_errors_follow_source_order_across_processes() {
    let fixture = Fixture::new("template-errors");
    fixture.write(
        "project.toml",
        "[package]\nname='templates'\n[host.cli]\nentry='app::main'\n",
    );
    fixture.write(
        "src/app.mb",
        "fn zebra<T,T>(v:T) -> T { v }\nfn alpha<T,T>(v:T) -> T { v }\nfn beta<T,T>(v:T) -> T { v }\nfn main() -> i32 { 42 }",
    );
    let mut previous = None;
    for _ in 0..8 {
        let result = fixture.run(&["check"]);
        assert_eq!(result.status.code(), Some(1));
        let errors = String::from_utf8_lossy(&result.stderr);
        let offsets = ["zebra", "alpha", "beta"].map(|name| {
            errors
                .find(&format!("generic function 'app::{name}' is invalid"))
                .unwrap_or_else(|| panic!("{errors}"))
        });
        assert!(
            offsets[0] < offsets[1] && offsets[1] < offsets[2],
            "{errors}"
        );
        if let Some(first) = &previous {
            assert_eq!(&result.stderr, first);
        } else {
            previous = Some(result.stderr);
        }
    }
}
