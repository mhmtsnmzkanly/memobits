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
