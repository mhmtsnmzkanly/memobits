//! Release probe for the in-memory editor path. No project files are modified.
use memobits_compiler::{incremental::Session, Request};
use memobits_project::{PackageGraph, Project};
use memobits_resolve::Target;
use std::{collections::BTreeMap, time::Instant};

fn main() {
    let root = std::env::args().nth(1).expect("project directory");
    let mode = std::env::args().nth(2);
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
        let ty = if i % 2 == 0 { "i32" } else { "u32" };
        let edit = match mode.as_deref() {
            None => format!("fn measure_revision()->i32 {{ {} }}", 40 + i),
            Some("signature") => format!("fn measure_revision()->{ty} {{ 42 }}"),
            Some("type") => format!("type MeasureRow {{ number: {ty} }} fn measure_revision(row: MeasureRow)->MeasureRow {{ row }}"),
            _ => panic!("expected signature or type"),
        };
        let text = format!("{source}\n{edit}\n");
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
            if mode.is_some() {
                println!(
                    "{micros} {} {count} {}",
                    session.reuse.ownership_functions, session.reuse.structural_functions
                );
            } else {
                println!("{micros} {} {count}", session.reuse.ownership_functions);
            }
        }
    }
}
