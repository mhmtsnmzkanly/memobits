mod common;

#[test]
fn measurements_are_opt_in_and_preserve_artifacts_and_errors() {
    let f = common::Fixture::new("phase-report");
    f.write(
        "project.toml",
        "[package]\nname='phases'\n[host.cli]\nentry='main::main'\n",
    );
    let build = |setting| {
        std::process::Command::new(env!("CARGO_BIN_EXE_mb"))
            .current_dir(&f.0)
            .env("MEMOBITS_PHASES", setting)
            .args(["build", "--core", "--output", "app.wasm"])
            .output()
            .unwrap()
    };
    for (source, valid) in [
        ("fn main() -> i32 { 42 }", true),
        ("fn main() -> i32 { true }", false),
    ] {
        f.write("src/main.mb", source);
        let plain = build("0");
        assert_eq!(plain.status.success(), valid);
        let artifact = std::fs::read(f.0.join("app.wasm")).unwrap();
        let measured = build("1");
        assert_eq!(plain.status, measured.status);
        assert_eq!(plain.stdout, measured.stdout);
        assert_eq!(artifact, std::fs::read(f.0.join("app.wasm")).unwrap());
        assert!(f.run(&["run", "app.wasm"]).status.success());
        if cfg!(feature = "compiler-metrics") {
            let extra = measured
                .stderr
                .strip_prefix(plain.stderr.as_slice())
                .unwrap();
            let report = std::str::from_utf8(extra).unwrap();
            let mut phases = std::collections::BTreeMap::new();
            for line in report.lines() {
                let fields = line.split_whitespace().collect::<Vec<_>>();
                assert_eq!(fields.len(), 5);
                assert_eq!(fields[0], "mb-phase");
                let counters = fields[2..]
                    .iter()
                    .map(|s| s.parse::<u128>().unwrap())
                    .collect::<Vec<_>>();
                assert!(phases.insert(fields[1], counters).is_none());
            }
            assert_eq!(phases.len(), 12);
            assert!(phases["Lex"][1] > 0 && phases["Parse"][2] > 0);
            assert_eq!(phases["Encode"][1] > 0, valid);
        } else {
            assert_eq!(plain.stderr, measured.stderr);
        }
    }
}
