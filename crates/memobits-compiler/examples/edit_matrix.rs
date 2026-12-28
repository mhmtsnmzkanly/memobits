//! Linux Session::check probe. Use benchmarks/optimizer/edit_matrix.py with a private fixture.
use memobits_compiler::{incremental::Session, Request};
use memobits_project::{PackageGraph, Project};
use memobits_resolve::Target;
use std::{collections::BTreeMap, fs, time::Instant};

fn rss() -> u64 {
    fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("VmRSS:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse()
        .unwrap()
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mode = args.next().unwrap();
    let rounds: usize = args.next().unwrap().parse().unwrap();
    let scenario = args.next().unwrap();
    assert!(matches!(mode.as_str(), "oracle" | "live" | "fresh"));
    let project = Project::load(".", None).unwrap();
    let path = project
        .modules
        .iter()
        .find(|m| m.name == "main")
        .unwrap()
        .path
        .clone();
    let graph = PackageGraph::load(project).unwrap();
    let compilation = graph.compilation();
    let variants = ["input0", "input1"]
        .map(|file| BTreeMap::from([(path.clone(), fs::read_to_string(file).unwrap())]));
    let mut session = Session::default();
    println!("iteration,variant,ns,rss_kib,functions,errors,parse_hits,semantic,local_edit,body_edit,checked_hits,structural_hits,ownership_hits,declaration_edit,relocated_functions,repaired");
    for i in 0..rounds {
        let v = i % 2;
        if scenario == "resource" {
            fs::write("tag.bin", [40 + v as u8]).unwrap();
        }
        let request = || Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &variants[v],
        };
        let valid = scenario != "recovery" || v == 0;
        if mode == "fresh" {
            let start = Instant::now();
            let checked = request().check();
            let ns = start.elapsed().as_nanos();
            assert_eq!(
                checked.program.is_ok(),
                valid,
                "{:?}",
                checked.program.as_ref().err()
            );
            let (count, errors) = match &checked.program {
                Ok(p) => (p.functions.len(), 0),
                Err(e) => (0, e.len()),
            };
            println!(
                "{i},{v},{ns},{},{count},{errors},0,0,0,0,0,0,0,0,0,0",
                rss()
            );
            continue;
        }
        let start = Instant::now();
        let result = session.check(request());
        let ns = start.elapsed().as_nanos();
        assert_eq!(
            result.program().is_ok(),
            valid,
            "{:?}",
            result.program().err()
        );
        if mode == "oracle" {
            let fresh = request().check();
            assert_eq!(
                result.program(),
                fresh.program.as_ref().map_err(Vec::as_slice)
            );
            assert!(result.resolution() == &fresh.resolution);
            assert_eq!(result.editor_diagnostics(), fresh.editor_diagnostics());
        }
        let (count, errors) = match result.program() {
            Ok(p) => (p.functions.len(), 0),
            Err(e) => (0, e.len()),
        };
        let r = session.reuse;
        assert_eq!(
            r.semantic,
            i > 0
                && (matches!(scenario.as_str(), "exact" | "trivia")
                    || (scenario == "recovery" && v == 0))
        );
        println!(
            "{i},{v},{ns},{},{count},{errors},{},{},{},{},{},{},{},{},{},{}",
            rss(),
            r.modules,
            r.semantic as u8,
            r.local_edit as u8,
            r.body_edit as u8,
            r.checked_bodies,
            r.structural_functions,
            r.ownership_functions,
            r.declaration_edit as u8,
            r.relocated_functions,
            r.repaired as u8
        );
    }
}
