//! Release probe for the in-memory editor path. No project files are modified.
use memobits_compiler::{incremental::Session, Request};
use memobits_project::{PackageGraph, Project};
use memobits_resolve::Target;
use std::{collections::BTreeMap, time::Instant};

fn main() {
    let root = std::env::args().nth(1).expect("project directory");
    // Keep the original positional interface for verification.py.
    let mut args = std::env::args().skip(2);
    let first = args.next();
    let (protocol, mode) = match first.as_deref() {
        Some(protocol @ ("replay" | "timing" | "historical")) => {
            (protocol, args.next().unwrap_or_else(|| "body".into()))
        }
        mode => ("historical", mode.unwrap_or("body").to_owned()),
    };
    assert!(args.next().is_none());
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
    let replay = protocol == "replay";
    // Replay also breaks the helper and restores the exact last valid source.
    for index in 0..if replay { 36 } else { 34 } {
        let i = index.min(33);
        let ty = if i % 2 == 0 { "i32" } else { "u32" };
        let edit = match mode.as_str() {
            _ if index == 34 => "fn measure_revision()->i32 { true }".into(),
            "body" => format!("fn measure_revision()->i32 {{ {} }}", 40 + i),
            "signature" => format!("fn measure_revision()->{ty} {{ 42 }}"),
            "type" => format!("type MeasureRow {{ number: {ty} }} fn measure_revision(row: MeasureRow)->MeasureRow {{ row }}"),
            _ => panic!("expected body, signature or type"),
        };
        let text = format!("{source}\n{edit}\n");
        let sources = BTreeMap::from([(path.clone(), text)]);
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        };
        if replay {
            let revision = session.check(request());
            let fresh = request().check();
            assert_eq!(
                revision.program(),
                fresh.program.as_ref().map_err(Vec::as_slice),
                "revision {index}"
            );
            assert_eq!(
                revision.editor_diagnostics(),
                fresh.editor_diagnostics(),
                "revision {index}"
            );
            assert_eq!(
                revision.resolution().warnings,
                fresh.resolution.warnings,
                "revision {index}"
            );
            assert_eq!(revision.program().is_err(), index == 34, "revision {index}");
            if index == 34 {
                assert!(!revision.editor_diagnostics().is_empty());
            }
            if index == 35 {
                assert_eq!(session.reuse.structural_functions, 0);
                assert_eq!(session.reuse.ownership_functions, 0);
            }
            continue;
        }
        let start = Instant::now();
        let revision = session.check(request());
        let micros = start.elapsed().as_micros();
        let program = revision.program().unwrap();
        let count = program.functions.len();
        if protocol == "historical" && (i == 1 || i == 33) {
            assert_eq!(program, &request().check().program.unwrap());
        }
        assert!(!session.reuse.semantic);
        if i >= 3 {
            if protocol == "timing" {
                let reuse = &session.reuse;
                println!(
                    "{micros} {} {count} {} {} {}",
                    reuse.ownership_functions,
                    reuse.structural_functions,
                    reuse.checked_bodies,
                    reuse.declaration_edit as u8
                );
            } else if mode != "body" {
                println!(
                    "{micros} {} {count} {}",
                    session.reuse.ownership_functions, session.reuse.structural_functions
                );
            } else {
                println!("{micros} {} {count}", session.reuse.ownership_functions);
            }
        }
    }
    if replay {
        println!("replayed 36");
    }
}
