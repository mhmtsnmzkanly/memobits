//! Release probe for the in-memory editor path. No project files are modified.
use memobits_compiler::{incremental::Session, Request};
use memobits_project::{PackageGraph, Project};
use memobits_resolve::Target;
use std::{collections::BTreeMap, time::Instant};

fn main() {
    let root = std::env::args().nth(1).expect("project directory");
    let project = Project::load(root, None).unwrap();
    let path = project
        .modules
        .iter()
        .find(|m| m.name == "main")
        .unwrap()
        .path
        .clone();
    let source = std::fs::read_to_string(&path).unwrap();
    let graph = PackageGraph::load(project).unwrap();
    let compilation = graph.compilation();
    let mut session = Session::default();
    for i in 0..34 {
        let text = format!("{source}\nfn measure_revision()->i32 {{ {} }}\n", 40 + i);
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        let start = Instant::now();
        let revision = session.check(request());
        let micros = start.elapsed().as_micros();
        let program = revision.program().unwrap();
        let count = program.functions.len();
        if i == 1 || i == 33 {
            assert_eq!(program, &request().check().program.unwrap());
        }
        assert!(!session.reuse.semantic);
        if i >= 3 {
            println!("{micros} {} {count}", session.reuse.ownership_functions);
        }
    }
}
