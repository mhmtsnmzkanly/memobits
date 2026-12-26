//! Measure repeated checks of an already resolved test target or dump its IR for comparison.
use memobits_analysis::{check_resolved_types, lower_resolved};
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::time::Instant;

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().expect("expected time or ir");
    assert!(matches!(mode.as_str(), "time" | "ir"));
    for path in args {
        let project = Project::load(&path, None).unwrap();
        let resolution = resolve(&project, Target::Test);
        assert!(
            resolution.diagnostics.is_empty(),
            "{:?}",
            resolution.diagnostics
        );
        let reference = lower_resolved(&project, &resolution).unwrap();
        if mode == "ir" {
            println!("{reference:?}");
            continue;
        }
        for trial in 0..13 {
            let mut ns = [0; 2];
            for stage in [trial % 2, 1 - trial % 2] {
                let start = Instant::now();
                if stage == 0 {
                    let diagnostics = check_resolved_types(&project, &resolution);
                    ns[stage] = start.elapsed().as_nanos();
                    assert!(diagnostics.is_empty(), "{diagnostics:?}");
                } else {
                    let program = lower_resolved(&project, &resolution).unwrap();
                    ns[stage] = start.elapsed().as_nanos();
                    assert_eq!(program, reference);
                }
            }
            if trial >= 3 {
                println!("{path},{trial},{},{}", ns[0], ns[1]);
            }
        }
    }
}
