use super::diagnostics::{diagnostic, print_warnings, render_source_diagnostics};
use memobits_diagnostics::Span;
use memobits_ir::{FunctionId, Program};
use memobits_project::Project;
use memobits_resolve::{resolve, Target};
use std::collections::BTreeMap;

pub(super) fn backend_options(project: &Project) -> memobits_wasm::CompileOptions {
    memobits_wasm::CompileOptions {
        stack_size: project.manifest.stack_size(),
    }
}

fn canonical_function_id(program: &Program, target: &str) -> Option<FunctionId> {
    let target = target.strip_prefix("self::").unwrap_or(target);
    let (module, name) = target.rsplit_once("::")?;
    program
        .functions
        .iter()
        .position(|function| {
            function.path.module.join("::") == module && function.path.name == name
        })
        .map(|index| FunctionId(index as u32))
}

pub(super) fn is_type_export(resolution: &memobits_resolve::Resolution, target: &str) -> bool {
    let target = target.strip_prefix("self::").unwrap_or(target);
    let Some((module, name)) = target.rsplit_once("::") else {
        return false;
    };
    resolution.modules.get(module).is_some_and(|source| {
        source.syntax.items.iter().any(|item| {
            matches!(&item.kind, memobits_syntax::ItemKind::Type { name: type_name, .. } if type_name == name)
        })
    })
}

pub(super) fn build_exports(
    project: &Project,
    resolution: &memobits_resolve::Resolution,
    program: &Program,
    library: bool,
) -> Result<BTreeMap<String, FunctionId>, String> {
    let mut exports = BTreeMap::new();
    if library {
        for (alias, target) in &project.manifest.export {
            let Some(function) = canonical_function_id(program, target) else {
                if is_type_export(resolution, target) {
                    return Err(diagnostic(
                        6,
                        format!("type export '{alias}' is unsupported by the Wasm backend"),
                    ));
                }
                return Err(diagnostic(
                    6,
                    format!("library export '{alias}' does not identify a lowered function"),
                ));
            };
            exports.insert(alias.clone(), function);
        }
    } else {
        let entry = project
            .manifest
            .package
            .entry
            .as_deref()
            .ok_or_else(|| diagnostic(6, "application build requires package.entry"))?;
        let function = canonical_function_id(program, entry).ok_or_else(|| {
            diagnostic(
                6,
                format!("application entry '{entry}' is not a lowered function"),
            )
        })?;
        exports.insert("main".into(), function);
    }
    Ok(exports)
}

/// Export-name prefix of a test in a test artifact; the rest is the qualified
/// test name `module::name`.
pub(super) const TEST_EXPORT_PREFIX: &str = "test::";

fn build_test_exports(
    resolution: &memobits_resolve::Resolution,
    program: &Program,
) -> Result<BTreeMap<String, FunctionId>, String> {
    let mut exports = BTreeMap::new();
    for (module, source) in &resolution.modules {
        for item in &source.syntax.items {
            let memobits_syntax::ItemKind::Function {
                test: true, name, ..
            } = &item.kind
            else {
                continue;
            };
            let function = canonical_function_id(program, &format!("{module}::{name}"))
                .ok_or_else(|| {
                    diagnostic(
                        6,
                        format!("test '{module}::{name}' is not a lowered function"),
                    )
                })?;
            exports.insert(format!("{TEST_EXPORT_PREFIX}{module}::{name}"), function);
        }
    }
    Ok(exports)
}

/// Resolve every project module, check it with its tests, and compile the test
/// artifact. Returns the Wasm bytes and the number of tests it exports.
pub(super) fn compile_tests(project: &Project) -> Result<(Vec<u8>, usize), String> {
    let resolution = resolve(project, Target::Test);
    print_warnings(&resolution.warnings, &resolution);
    if !resolution.diagnostics.is_empty() {
        return Err(render_source_diagnostics(
            &resolution.diagnostics,
            &resolution,
        ));
    }
    let program = memobits_analysis::lower_resolved(project, &resolution)
        .map_err(|diagnostics| render_source_diagnostics(&diagnostics, &resolution))?;
    let exports = build_test_exports(&resolution, &program)?;
    let options = backend_options(project);
    let bytes = compile_with_locations(&program, &exports, &options, &resolution, true)?;
    Ok((bytes, exports.len()))
}

/// Resolve a trap-site span to a position with its source line.
fn locate(
    span: Span,
    resolution: &memobits_resolve::Resolution,
) -> memobits_runtime::SourceLocation {
    let blank = memobits_runtime::SourceLocation {
        file: String::new(),
        line: 0,
        column: 0,
        width: 1,
        text: String::new(),
    };
    let Some(module) = resolution.modules.values().find(|m| m.id == span.source) else {
        return blank;
    };
    let text = &module.text;
    if span.start > span.end
        || span.end > text.len()
        || !text.is_char_boundary(span.start)
        || !text.is_char_boundary(span.end)
    {
        return blank;
    }
    let line_start = text[..span.start].rfind('\n').map_or(0, |n| n + 1);
    let line_end = text[span.start..]
        .find('\n')
        .map_or(text.len(), |n| span.start + n);
    memobits_runtime::SourceLocation {
        file: module.path.to_str().unwrap_or("<source>").to_owned(),
        line: (text[..span.start].bytes().filter(|&b| b == b'\n').count() + 1) as u32,
        column: (text[line_start..span.start].chars().count() + 1) as u32,
        width: text[span.start..span.end.min(line_end)]
            .chars()
            .count()
            .max(1) as u32,
        text: text[line_start..line_end].trim_end_matches('\r').to_owned(),
    }
}

/// Compile and attach the trap location table as the `memobits.traps` custom
/// section, so source runs and built artifacts report trap locations alike.
pub(super) fn compile_with_locations(
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
    options: &memobits_wasm::CompileOptions,
    resolution: &memobits_resolve::Resolution,
    library: bool,
) -> Result<Vec<u8>, String> {
    let compiled = if library {
        memobits_wasm::compile_traced(program, exports, options)
    } else {
        memobits_wasm::compile_application_traced(program, exports["main"], options)
    }
    .map_err(|diagnostics| render_source_diagnostics(&diagnostics, resolution))?;
    if compiled.trap_sites.is_empty() {
        return Ok(compiled.bytes);
    }
    let table = memobits_runtime::TrapTable {
        locations: compiled
            .trap_sites
            .iter()
            .map(|span| locate(*span, resolution))
            .collect(),
    };
    Ok(memobits_runtime::with_trap_table(&compiled.bytes, &table))
}
