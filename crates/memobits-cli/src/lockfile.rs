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

/// Compare the same decoded records as --check. Package versions can coexist,
/// so matching by name alone would collapse distinct nodes and their edges.
pub(super) fn diff(graph: &PackageGraph) -> CliResult<String> {
    let path = path(graph);
    let before = match fs::read_to_string(&path) {
        Ok(text) => Some(Lockfile::decode(&text).map_err(CliError::project)?),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
        Err(error) => return Err(CliError::file(path.display(), error)),
    };
    let after = Lockfile::from_graph(graph).map_err(CliError::project)?;
    let status = match &before {
        None => "missing",
        Some(old) if *old == after => "unchanged",
        Some(_) => "changed",
    };
    let prior = before.as_ref();
    let root = prior.map(|lock| &lock.root);
    let mut noncanonical_order = Vec::new();
    let packages = changes(
        "packages",
        prior.map_or(&[][..], |lock| &lock.packages),
        &after.packages,
        |package| &package.identity,
        &mut noncanonical_order,
    )?;
    let dependencies = changes(
        "dependencies",
        prior.map_or(&[][..], |lock| &lock.dependencies),
        &after.dependencies,
        |edge| (&edge.parent, &edge.alias),
        &mut noncanonical_order,
    )?;
    let mut report = serde_json::json!({
        "format_version": after.format_version,
        "status": status,
        "root": (root != Some(&after.root)).then(|| serde_json::json!({"before":root,"after":after.root})),
        "packages": packages,
        "dependencies": dependencies,
        "noncanonical_order": noncanonical_order,
    }).to_string();
    report.push('\n');
    Ok(report)
}

/// Keep the full record on either side so a path, import, placement, memory
/// or binary digest change cannot disappear behind an unchanged target.
fn changes<'a, T: serde::Serialize + Eq, K: Ord>(
    section: &'static str,
    before: &'a [T],
    after: &'a [T],
    key: impl Fn(&'a T) -> K,
    noncanonical_order: &mut Vec<&'static str>,
) -> CliResult<Vec<serde_json::Value>> {
    // The existing lock check compares vectors, including their order.
    if !before.windows(2).all(|pair| key(&pair[0]) <= key(&pair[1])) {
        noncanonical_order.push(section);
    }
    let mut pairs = std::collections::BTreeMap::new();
    for (side, records) in [before, after].into_iter().enumerate() {
        for record in records {
            let pair = pairs.entry(key(record)).or_insert([None, None]);
            if pair[side].replace(record).is_some() {
                return Err(CliError::project(memobits_project::Error::Invalid(
                    format!("duplicate key in memobits.lock {section}"),
                )));
            }
        }
    }
    Ok(pairs
        .into_values()
        .filter(|[old, new]| old != new)
        .map(|[old, new]| serde_json::json!({"before":old, "after":new}))
        .collect())
}

/// Every edge in the declared graph is reachable from the root. Starting
/// with matching edges, walk backwards from their parents to keep every
/// incoming path without enumerating exponentially many paths in a diamond.
pub(super) fn why(lock: &Lockfile, query: &str) -> CliResult<String> {
    use std::collections::{BTreeMap, BTreeSet};
    let mut incoming = BTreeMap::new();
    let mut matches = BTreeSet::new();
    let mut pending = Vec::new();
    let mut keep = vec![false; lock.dependencies.len()];
    for (index, edge) in lock.dependencies.iter().enumerate() {
        incoming
            .entry(&edge.target)
            .or_insert_with(Vec::new)
            .push(index);
        if edge.target.name == query || edge.alias == query {
            matches.insert(&edge.target);
            keep[index] = true;
            pending.push(&edge.parent);
        }
    }
    if matches.is_empty() {
        return Err(CliError::project(memobits_project::Error::Invalid(
            format!("no dependency named or aliased '{query}'"),
        )));
    }
    while let Some(parent) = pending.pop() {
        if let Some(indices) = incoming.remove(parent) {
            for index in indices {
                keep[index] = true;
                pending.push(&lock.dependencies[index].parent);
            }
        }
    }
    let dependencies: Vec<_> = lock
        .dependencies
        .iter()
        .zip(keep)
        .filter_map(|(edge, include)| include.then_some(edge))
        .collect();
    let mut report = serde_json::json!({
        "format_version": lock.format_version,
        "root": lock.root,
        "query": query,
        "matches": matches,
        "dependencies": dependencies,
    })
    .to_string();
    report.push('\n');
    Ok(report)
}
