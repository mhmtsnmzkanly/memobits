//! A client without a filesystem project, CLI, runtime or editor dependency.
use memobits_compiler::{backend_options, emit, Output, Request};
use memobits_diagnostics::{Category, Diagnostic};
use memobits_ir::FunctionId;
use memobits_project::{Manifest, Module, PackageGraph, Project};
use memobits_resolve::{Resolution, Target};
use std::collections::BTreeMap;

fn project() -> Project {
    Project {
        manifest_path: "virtual/project.toml".into(),
        source_root: "virtual/src".into(),
        manifest: Manifest::parse("[package]\nname='virtual'\n[host.cli]\nentry='main::main'\n")
            .unwrap(),
        modules: vec![Module {
            name: "main".into(),
            path: "virtual/src/main.mb".into(),
        }],
    }
}

// The pre-extraction editor path is the oracle for ordered errors and spans.
fn original(project: &Project, resolution: &Resolution) -> Vec<Diagnostic> {
    if !resolution.diagnostics.is_empty() {
        return resolution.diagnostics.clone();
    }
    let mut errors = memobits_analysis::check_resolved_types(project, resolution);
    if errors.is_empty() {
        return match memobits_analysis::lower_resolved(project, resolution) {
            Ok(program) => memobits_ownership::check_ownership(&program),
            Err(errors) => errors,
        };
    }
    if let Err(recovered) = memobits_analysis::lower_resolved_for_check(
        project,
        resolution,
        memobits_ownership::check_ownership,
    ) {
        errors.extend(
            recovered
                .into_iter()
                .filter(|d| d.code.category() == Category::Borrow),
        );
    }
    errors
}

#[test]
fn in_memory_revisions_keep_editor_diagnostics_and_emit_only_valid_programs() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), "fn main() {}".into())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    for (index, text) in [
        "fn main(",
        "fn main() -> i32 { true }",
        "fn main() { let a := \"x\".concat(\"\"); let b := a; a.len(); }",
        "fn bad() -> i32 { true } fn main() { let a := \"x\".concat(\"\"); let b := a; a.len(); }",
        "fn main() { let text := \"x\".concat(\"\"); let values := [text; 2]; }",
        "fn main() -> i32 { 42 }",
    ]
    .into_iter()
    .enumerate()
    {
        let sources = BTreeMap::from([(path.clone(), text.into())]);
        let checked = Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        }
        .check();
        let errors = checked.editor_diagnostics();
        assert_eq!(errors, original(&compilation.project, &checked.resolution));
        if index == 3 {
            assert!(errors.iter().any(|d| d.code.category() == Category::Borrow));
            assert!(errors.iter().any(|d| d.code.category() == Category::Type));
        }
        if index == 4 {
            assert!(memobits_analysis::check_resolved_types(
                &compilation.project,
                &checked.resolution
            )
            .is_empty());
            assert!(errors.iter().any(|d| d.code.to_string() == "TE017"));
        }
        if index < 5 {
            assert!(!errors.is_empty());
            assert!(checked.program.is_err());
        } else {
            assert!(errors.is_empty());
            let program = checked.program.unwrap();
            let exports = BTreeMap::from([("main".to_owned(), FunctionId(0))]);
            let options = backend_options(&compilation.project, &program, &exports).unwrap();
            let wasm = emit(
                &program,
                Output::Application(FunctionId(0)),
                &options,
                false,
            )
            .unwrap();
            assert!(wasm.bytes.starts_with(b"\0asm"));
        }
    }
}

#[test]
fn trap_and_operand_spans_follow_the_exact_utf8_revision() {
    let project = project();
    let path = project.modules[0].path.clone();
    let graph = PackageGraph::declared_with_overrides(
        project,
        BTreeMap::from([(path.clone(), "fn main() {}".into())]),
    )
    .unwrap();
    let compilation = graph.compilation();
    for prefix in ["// π\r\n", "// longer revision 🌙\n\n"] {
        let text = format!("{prefix}fn main() -> i32 {{ let n := 2; 84 / n }}");
        let sources = BTreeMap::from([(path.clone(), text.clone())]);
        let checked = Request {
            compilation: &compilation,
            target: Target::Application,
            sources: &sources,
        }
        .check();
        let program = checked.program.unwrap();
        let source = &checked.resolution.modules["main"];
        assert_eq!(source.text, text);
        let slice = |span: memobits_diagnostics::Span| {
            assert_eq!(span.source, source.id);
            text.get(span.start..span.end)
                .expect("UTF-8 range inside the current revision")
        };
        let mut operands = 0;
        for function in &program.functions {
            slice(function.span);
            for local in &function.locals {
                slice(local.span);
            }
            for block in &function.blocks {
                let mut check_operand = |op: &memobits_ir::Operand| {
                    if let Some(span) = op.span {
                        slice(span);
                        operands += 1;
                    }
                };
                for instruction in &block.instructions {
                    if let Some(span) = instruction.span {
                        slice(span);
                    }
                    instruction.kind.for_each_operand(&mut check_operand);
                }
                if let Some(span) = block.terminator.span {
                    slice(span);
                }
                block.terminator.kind.for_each_operand(check_operand);
            }
        }
        assert!(operands > 0);
        for component in [false, true] {
            let artifact = emit(
                &program,
                Output::Application(FunctionId(0)),
                &Default::default(),
                component,
            )
            .unwrap();
            let locations = artifact
                .trap_sites
                .into_iter()
                .map(slice)
                .collect::<Vec<_>>();
            assert!(locations.contains(&"84 / n"), "{locations:?}");
        }
    }
}
