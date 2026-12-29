use memobits_compiler::{incremental::Session, Request};
use memobits_project::{PackageGraph, Project};
use memobits_resolve::Target;
use std::{collections::BTreeMap, path::Path};

#[test]
fn package_calls_inside_casts_and_tuples_match_cold_checks() {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/apps/pid-robot");
    let project = Project::load(directory, None).unwrap();
    let path = project
        .modules
        .iter()
        .find(|m| m.name == "main")
        .unwrap()
        .path
        .clone();
    let graph = PackageGraph::load(project).unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for (body, valid) in [
        ("portable::sin(1.0) as i32", true),
        ("let (x, _) := (portable::sin(1.0), true); x as i32", true),
        (
            "let ((x, _), _) := ((portable::sin(1.0), true), 1); x as i32",
            true,
        ),
        // tan is public in the same module but absent from the selected exports.
        ("portable::tan(1.0) as i32", false),
        ("(portable::sin(1.0), portable::tan(1.0)).0 as i32", false),
        ("(portable::sin(1.0) as i32, true).0", true),
    ] {
        let source = format!("use portable; fn main() -> i32 {{ {body} }}");
        let sources = BTreeMap::from([(path.clone(), source)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let cold = request().check();
        let warm = session.check(request());
        if !valid {
            assert_eq!(cold.resolution.diagnostics.len(), 1);
            assert_eq!(cold.resolution.diagnostics[0].code.to_string(), "ME002");
        }
        assert!(warm.resolution() == &cold.resolution, "{body}");
        assert_eq!(
            warm.editor_diagnostics(),
            cold.editor_diagnostics(),
            "{body}"
        );
        assert_eq!(
            warm.program(),
            cold.program.as_ref().map_err(Vec::as_slice),
            "{body}"
        );
        assert_eq!(
            cold.program.is_ok(),
            valid,
            "{body}: {:?}",
            cold.editor_diagnostics()
        );
    }
}
