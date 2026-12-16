//! Time ownership independently of loading and lowering on an application.
use memobits_analysis::lower_resolved;
use memobits_ownership::{check_loans, check_ownership};
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::time::Instant;

fn main() {
    for path in std::env::args().skip(1) {
        let project = Project::load(&path, None).unwrap();
        let resolved = resolve(&project, Target::Application);
        assert!(resolved.diagnostics.is_empty());
        let program = lower_resolved(&project, &resolved).unwrap();
        for trial in 0..15 {
            let mut times = [0; 2];
            for i in [trial % 2, 1 - trial % 2] {
                let start = Instant::now();
                let errors = [check_loans, check_ownership][i](&program);
                times[i] = start.elapsed().as_micros();
                assert!(errors.is_empty(), "{errors:?}");
            }
            if trial >= 3 {
                println!("{path},{trial},{},{}", times[0], times[1]);
            }
        }
    }
}
