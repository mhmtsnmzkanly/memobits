//! Compiler phases for a caller-supplied package graph and source snapshot.
//! Filesystem discovery, presentation, packaging and execution stay with clients.
pub mod passes;

use memobits_diagnostics::{Category, Diagnostic};
use memobits_ir::{FunctionId, Program};
use memobits_ownership::check_ownership;
use memobits_project::{PackageCompilation, Project};
use memobits_resolve::{Resolution, Target};
use std::collections::BTreeMap;
use std::path::PathBuf;

/// An immutable source revision. Paths use the identities from the project graph.
/// Files without an override are read by the resolver.
pub struct Request<'a> {
    pub compilation: &'a PackageCompilation,
    pub target: Target,
    pub sources: &'a BTreeMap<PathBuf, String>,
}

/// The resolution owns source identities, text, warnings and resolution errors.
/// A program is available only after successful type and ownership checks.
pub struct Checked<'a> {
    project: &'a Project,
    pub resolution: Resolution,
    pub program: Result<Program, Vec<Diagnostic>>,
}

impl<'a> Request<'a> {
    pub fn resolve(&self) -> Resolution {
        memobits_resolve::resolve_packages_with_source_overrides(
            self.compilation,
            self.target,
            self.sources,
        )
    }

    pub fn check(&self) -> Checked<'a> {
        let resolution = self.resolve();
        let program = check(&self.compilation.project, &resolution);
        Checked {
            project: &self.compilation.project,
            resolution,
            program,
        }
    }
}

/// Lower while collecting independent ownership errors in recoverable bodies.
/// Emission validates and checks ownership itself. Inspection clients use check.
pub fn lower(project: &Project, resolution: &Resolution) -> Result<Program, Vec<Diagnostic>> {
    memobits_analysis::lower_resolved_for_check(project, resolution, check_ownership)
}

pub fn check(project: &Project, resolution: &Resolution) -> Result<Program, Vec<Diagnostic>> {
    if !resolution.diagnostics.is_empty() {
        return Err(resolution.diagnostics.clone());
    }
    let program = lower(project, resolution)?;
    let diagnostics = check_ownership(&program);
    if diagnostics.is_empty() {
        Ok(program)
    } else {
        Err(diagnostics)
    }
}

impl Checked<'_> {
    /// Preserve the editor's type-only diagnostics on incomplete input.
    /// Successful revisions already carried out type checking during lowering.
    pub fn editor_diagnostics(&self) -> Vec<Diagnostic> {
        let Err(errors) = &self.program else {
            return Vec::new();
        };
        if !self.resolution.diagnostics.is_empty()
            || errors.iter().all(|d| d.code.category() == Category::Borrow)
        {
            return errors.clone();
        }
        let mut primary = memobits_analysis::check_resolved_types(self.project, &self.resolution);
        if primary.is_empty() {
            return memobits_analysis::lower_resolved(self.project, &self.resolution)
                .map(|program| check_ownership(&program))
                .unwrap_or_else(|errors| errors);
        }
        primary.extend(
            errors
                .iter()
                .filter(|d| d.code.category() == Category::Borrow)
                .cloned(),
        );
        primary
    }
}

/// Resolve a graph with no editor overlays.
pub fn resolve(compilation: &PackageCompilation, target: Target) -> Resolution {
    Request {
        compilation,
        target,
        sources: &BTreeMap::new(),
    }
    .resolve()
}

pub enum Output<'a> {
    Application(FunctionId),
    Library(&'a BTreeMap<String, FunctionId>),
}

/// Emit Wasm and trap spans without attaching paths or starting a runtime.
pub fn emit(
    program: &Program,
    output: Output<'_>,
    options: &memobits_wasm::CompileOptions,
    component: bool,
) -> Result<memobits_wasm::Compiled, Vec<Diagnostic>> {
    match (output, component) {
        (Output::Library(exports), true) => {
            memobits_wasm::compile_component_traced(program, exports, options)
        }
        (Output::Application(entry), true) => {
            memobits_wasm::compile_component_application_traced(program, entry, options)
        }
        (Output::Library(exports), false) => {
            memobits_wasm::compile_package_traced(program, exports, options)
        }
        (Output::Application(entry), false) => {
            memobits_wasm::compile_package_application_traced(program, entry, options)
        }
    }
}

/// Apply the project stack and allocation policy to the selected exports.
pub fn backend_options(
    project: &Project,
    program: &Program,
    exports: &BTreeMap<String, FunctionId>,
) -> Result<memobits_wasm::CompileOptions, String> {
    let fixed_heap_pages = if project.manifest.alloc() {
        None
    } else if let Some(pages) = project.manifest.build.fixed_heap_pages {
        Some(pages)
    } else {
        Some(memobits_wasm::estimate_fixed_heap_pages(program, exports)?)
    };
    Ok(memobits_wasm::CompileOptions {
        stack_size: project.manifest.stack_size(),
        fixed_heap_pages,
    })
}
