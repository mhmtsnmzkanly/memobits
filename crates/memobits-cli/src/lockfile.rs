use super::errors::{CliError, CliResult};
use memobits_project::{Lockfile, PackageGraph};
use std::{fs, path::PathBuf};

pub(super) fn path(graph: &PackageGraph) -> PathBuf {
    graph
        .root
        .project
        .manifest_path
        .parent()
        .unwrap_or_else(|| std::path::Path::new("."))
        .join("memobits.lock")
}

/// Keep the graph whose inputs were compared to the lock for compilation.
pub(super) fn load_source(
    project: memobits_project::Project,
    required: bool,
    exports: Option<&mut memobits_project::ExportCache>,
) -> CliResult<PackageGraph> {
    let check = required
        || project
            .manifest_path
            .with_file_name("memobits.lock")
            .try_exists()
            .map_err(|error| CliError::file("memobits.lock", error))?;
    let graph = match exports {
        Some(cache) => PackageGraph::declared_cached(project, Default::default(), cache),
        None => PackageGraph::declared(project),
    }
    .map_err(super::diagnostics::project_error)?;
    if check {
        validate(&graph, required)?;
    }
    Ok(graph)
}

pub(super) fn validate(graph: &PackageGraph, required: bool) -> CliResult<()> {
    let path = path(graph);
    if !path.exists() {
        if required {
            return Err(CliError::project(memobits_project::Error::Invalid(
                "--locked requires memobits.lock; run `mb lock` first".into(),
            )));
        }
        return Ok(());
    }
    let contents =
        fs::read_to_string(&path).map_err(|error| CliError::file(path.display(), error))?;
    let actual = Lockfile::decode(&contents).map_err(CliError::project)?;
    let expected = Lockfile::from_graph(graph).map_err(CliError::project)?;
    if actual != expected {
        return Err(CliError::project(memobits_project::Error::Invalid(
            "memobits.lock does not match the current package graph or inputs; run `mb lock` to refresh it".into(),
        )));
    }
    Ok(())
}

pub(super) fn write(graph: &PackageGraph) -> CliResult<()> {
    let path = path(graph);
    let contents = Lockfile::from_graph(graph)
        .and_then(|lock| lock.encode())
        .map_err(CliError::project)?;
    super::artifacts::write_atomically(&path, contents.as_bytes())
}
