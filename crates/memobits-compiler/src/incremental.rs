//! A caller-owned, compiler session with bounded repair history. Always re-resolve the
//! graph so imports, changed resources and disk errors remain observable.
mod relocate;

use super::*;
use memobits_analysis::BodyEdit;
use memobits_ownership::CheckedRevision;
use memobits_wasm::{CompileOptions, Compiled};
use std::sync::Arc;

#[derive(Default, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Reuse {
    pub modules: usize,
    /// Whole parse hits moved to a different source ID, included in modules.
    pub rebased_modules: usize,
    pub semantic: bool,
    pub local_edit: bool,
    pub body_edit: bool,
    /// A checked in-place change to a scalar signature or a record's fields.
    pub declaration_edit: bool,
    /// Reused functions whose source spans moved within a module.
    pub relocated_functions: usize,
    /// A successful edit reused evidence from before a failed revision.
    pub repaired: bool,
    pub checked_bodies: usize,
    pub structural_functions: usize,
    pub ownership_functions: usize,
    pub artifact: bool,
    pub wasm_functions: usize,
}

#[derive(Default)]
pub struct Session {
    code: memobits_wasm::BodyCache,
    parses: memobits_resolve::ParseCache,
    last: Option<Revision>,
    // Only populated while the visible revision is invalid. No artifact
    // survives a failed check, even when the edit is undone exactly.
    recovery: Option<Revision>,
    artifact: Option<(Emission, Compiled)>,
    pub reuse: Reuse,
}

pub struct Revision {
    project: Arc<Project>,
    target: Target,
    resolution: Resolution,
    editor_errors: std::sync::OnceLock<Vec<Diagnostic>>,
    checked: Result<CheckedRevision, Vec<Diagnostic>>,
}

impl Revision {
    pub fn resolution(&self) -> &Resolution {
        &self.resolution
    }
    pub fn program(&self) -> Result<&Program, &[Diagnostic]> {
        self.checked
            .as_ref()
            .map(CheckedRevision::program)
            .map_err(Vec::as_slice)
    }
    pub fn editor_diagnostics(&self) -> Vec<Diagnostic> {
        self.editor_errors
            .get_or_init(|| match &self.checked {
                Ok(revision) => memobits_wasm::revision_layout_diagnostics(revision),
                Err(errors) => super::editor_errors(&self.project, &self.resolution, errors),
            })
            .clone()
    }
}

#[derive(PartialEq, Eq)]
enum Exports {
    Application(FunctionId),
    Library(BTreeMap<String, FunctionId>),
    Session(BTreeMap<String, FunctionId>),
}

#[derive(PartialEq, Eq)]
struct Emission {
    exports: Exports,
    options: CompileOptions,
    component: bool,
}

impl Session {
    pub fn check(&mut self, request: Request<'_>) -> &Revision {
        let target = request.target;
        let project = &request.compilation.project;
        let resolution = self
            .parses
            .resolve(request.compilation, target, request.sources);
        self.reuse = Reuse {
            modules: self.parses.hits(),
            rebased_modules: self.parses.rebased(),
            ..Reuse::default()
        };
        let same_project = |r: &Revision| r.target == target && r.project.as_ref() == project;
        let matches_last = self.last.as_ref().is_some_and(same_project);
        if matches_last
            && self
                .last
                .as_ref()
                .is_some_and(|r| r.resolution == resolution)
        {
            self.reuse.semantic = true;
        } else {
            let repairing = self.recovery.is_some();
            if repairing {
                self.last = self.recovery.take();
            }
            // A repair can select a different project from the visible error.
            let baseline = self.last.as_ref().filter(|r| {
                if repairing {
                    same_project(r)
                } else {
                    matches_last
                }
            });
            let old = baseline.and_then(|r| r.checked.as_ref().ok());
            let checked = if resolution.diagnostics.is_empty() {
                let mut failed_local = false;
                let edits = baseline.and_then(|r| {
                    let program = r.program().ok()?;
                    memobits_analysis::check_body_edits(
                        project,
                        &r.resolution,
                        &resolution,
                        program,
                        |program| CheckedRevision::check(program, old).ok(),
                    )
                    .or_else(|| {
                        let (next, moved, reused) = relocate::program(
                            &r.resolution,
                            &resolution,
                            program,
                            &mut failed_local,
                        )?;
                        let checked = CheckedRevision::check(next, old).ok()?;
                        self.reuse.relocated_functions = moved;
                        Some(BodyEdit::Ordinary(checked, reused))
                    })
                });
                let result = match edits {
                    Some(BodyEdit::TextOnly) => {
                        self.reuse.semantic = true;
                        self.reuse.repaired = repairing;
                        let revision = self.last.as_mut().expect("matched revision");
                        revision.resolution = resolution;
                        return revision;
                    }
                    Some(BodyEdit::Local(checked, count)) => {
                        self.reuse.checked_bodies = count;
                        self.reuse.local_edit = true;
                        Ok(checked)
                    }
                    Some(BodyEdit::Ordinary(checked, count)) => {
                        self.reuse.checked_bodies = count;
                        self.reuse.body_edit = true;
                        Ok(checked)
                    }
                    Some(BodyEdit::Declaration(checked, count)) => {
                        self.reuse.checked_bodies = count;
                        self.reuse.declaration_edit = true;
                        Ok(checked)
                    }
                    None => {
                        let reused = baseline.filter(|_| !failed_local).and_then(|r| {
                            let (program, count, moved) =
                                memobits_analysis::relower_independent_edits(
                                    project,
                                    &r.resolution,
                                    &resolution,
                                    r.program().ok()?,
                                )?;
                            let checked = CheckedRevision::check(program, old).ok()?;
                            self.reuse.checked_bodies = count;
                            self.reuse.relocated_functions = moved;
                            Some(checked)
                        });
                        match reused {
                            Some(checked) => Ok(checked),
                            None => super::lower(project, &resolution)
                                .and_then(|program| CheckedRevision::check(program, old)),
                        }
                    }
                };
                result.map(|(checked, reused)| {
                    self.reuse.structural_functions = checked.structural_reuse();
                    self.reuse.ownership_functions = reused;
                    checked
                })
            } else {
                Err(resolution.diagnostics.clone())
            };
            let project =
                baseline.map_or_else(|| Arc::new(project.clone()), |r| Arc::clone(&r.project));
            self.artifact = None;
            if checked.is_err() {
                self.recovery = self.last.take().filter(|r| r.checked.is_ok());
            } else {
                self.reuse.repaired = repairing
                    && (self.reuse.local_edit
                        || self.reuse.body_edit
                        || self.reuse.declaration_edit
                        || self.reuse.checked_bodies > 0
                        || self.reuse.structural_functions > 0);
            }
            self.last = Some(Revision {
                project,
                target,
                resolution,
                checked,
                editor_errors: Default::default(),
            });
        }
        self.last.as_ref().expect("checked revision")
    }

    /// Both the export kind and the complete named export map contribute to
    /// artifact identity. Borrowing the output prevents stale mutation.
    pub fn compile(
        &mut self,
        request: Request<'_>,
        output: Output<'_>,
        options: CompileOptions,
        component: bool,
    ) -> Result<&Compiled, Vec<Diagnostic>> {
        self.check(request);
        // Compare borrowed exports before allocating an owned key.
        if self.artifact.as_ref().is_some_and(|(old, _)| {
            old.options == options
                && old.component == component
                && match (&old.exports, &output) {
                    (Exports::Application(a), Output::Application(b)) => a == b,
                    (Exports::Library(a), Output::Library(b))
                    | (Exports::Session(a), Output::Session(b)) => a == *b,
                    _ => false,
                }
        }) {
            self.reuse.artifact = true;
        } else {
            let key = Emission {
                exports: match output {
                    Output::Application(id) => Exports::Application(id),
                    Output::Library(names) => Exports::Library(names.clone()),
                    Output::Session(names) => Exports::Session(names.clone()),
                },
                options,
                component,
            };
            let program = self
                .last
                .as_ref()
                .expect("checked revision")
                .program()
                .map_err(|errs| errs.to_vec())?;
            let abi = if component {
                memobits_wasm::ExportAbi::Component
            } else {
                memobits_wasm::ExportAbi::Package
            };
            let compiled = memobits_wasm::compile_core_cached(
                program,
                output,
                &options,
                abi,
                Some(&mut self.code),
            )?;
            self.reuse.wasm_functions = self.code.hits();
            self.artifact = Some((key, compiled));
        }
        Ok(&self.artifact.as_ref().expect("compiled revision").1)
    }
}
