//! Deterministic lock data for a validated local package graph.

use crate::{Error, PackageDependency, PackageGraph, PackageNode, Project};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{collections::BTreeSet, fs, path::Path};

pub const LOCK_FORMAT_VERSION: u32 = 2;

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct Lockfile {
    pub format_version: u32,
    pub root: LockedIdentity,
    pub packages: Vec<LockedPackage>,
    pub dependencies: Vec<LockedDependency>,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
pub struct LockedIdentity {
    pub name: String,
    pub version: Option<String>,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct LockedPackage {
    pub identity: LockedIdentity,
    pub inputs_sha256: String,
}

#[derive(Clone, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub struct LockedDependency {
    pub parent: LockedIdentity,
    pub alias: String,
    pub kind: String,
    pub source: String,
    pub target: LockedIdentity,
    pub imports: Vec<String>,
    pub external: bool,
    pub memory: memobits_package_abi::artifact::Memory,
    /// Present for binary dependencies; hashes the exact Wasm file bytes.
    pub artifact_sha256: Option<String>,
}

impl Lockfile {
    /// Build a stable lock representation from a graph that already passed
    /// package identity, cycle, and interface validation.
    pub fn from_graph(graph: &PackageGraph) -> Result<Self, Error> {
        let root = identity(&graph.root.project);
        let mut packages = Vec::new();
        let mut dependencies = Vec::new();
        let mut visited = BTreeSet::new();
        collect_node(&graph.root, &mut visited, &mut packages, &mut dependencies)?;
        packages.sort_by(|left, right| left.identity.cmp(&right.identity));
        dependencies.sort_by(|left, right| {
            (&left.parent, &left.alias, &left.target).cmp(&(
                &right.parent,
                &right.alias,
                &right.target,
            ))
        });
        Ok(Self {
            format_version: LOCK_FORMAT_VERSION,
            root,
            packages,
            dependencies,
        })
    }

    pub fn encode(&self) -> Result<String, Error> {
        toml::to_string(self)
            .map_err(|error| Error::Invalid(format!("cannot encode lock file: {error}")))
    }

    pub fn decode(input: &str) -> Result<Self, Error> {
        let lock: Self = toml::from_str(input).map_err(Error::Toml)?;
        if lock.format_version != LOCK_FORMAT_VERSION {
            return Err(Error::Invalid(format!(
                "unsupported memobits.lock format version {}; expected {LOCK_FORMAT_VERSION}",
                lock.format_version
            )));
        }
        Ok(lock)
    }
}

fn identity(project: &Project) -> LockedIdentity {
    LockedIdentity {
        name: project.manifest.package.name.clone(),
        version: project.manifest.package.version.clone(),
    }
}

fn collect_node(
    node: &PackageNode,
    visited: &mut BTreeSet<std::path::PathBuf>,
    packages: &mut Vec<LockedPackage>,
    dependencies: &mut Vec<LockedDependency>,
) -> Result<(), Error> {
    let manifest_path = node.project.manifest_path.clone();
    if !visited.insert(manifest_path) {
        return Ok(());
    }
    packages.push(LockedPackage {
        identity: identity(&node.project),
        inputs_sha256: source_digest(&node.project)?,
    });
    let parent = identity(&node.project);
    for (alias, dependency) in &node.dependencies {
        match dependency {
            PackageDependency::Source {
                package,
                imports,
                external,
            } => {
                let source = node.project.manifest.dependencies[alias].src.clone();
                dependencies.push(LockedDependency {
                    parent: parent.clone(),
                    alias: alias.clone(),
                    kind: "source".into(),
                    source,
                    target: identity(&package.project),
                    imports: sorted(imports),
                    external: *external,
                    memory: node.project.manifest.dependencies[alias].resolved_memory(),
                    artifact_sha256: None,
                });
                collect_node(package, visited, packages, dependencies)?;
            }
            PackageDependency::Binary {
                bytes,
                imports,
                external,
                interface,
                ..
            } => {
                let source = node.project.manifest.dependencies[alias].src.clone();
                dependencies.push(LockedDependency {
                    parent: parent.clone(),
                    alias: alias.clone(),
                    kind: "binary".into(),
                    source,
                    target: LockedIdentity {
                        name: interface.package.name.clone(),
                        version: interface.package.version.clone(),
                    },
                    imports: sorted(imports),
                    external: *external,
                    memory: node.project.manifest.dependencies[alias].resolved_memory(),
                    artifact_sha256: Some(hex_digest(bytes)),
                });
            }
        }
    }
    Ok(())
}

fn sorted(values: &[String]) -> Vec<String> {
    let mut values = values.to_vec();
    values.sort();
    values
}

fn source_digest(project: &Project) -> Result<String, Error> {
    let mut hasher = Sha256::new();
    hash_file(&mut hasher, "project.toml", &project.manifest_path)?;
    let mut modules = project.modules.iter().collect::<Vec<_>>();
    modules.sort_by(|left, right| left.name.cmp(&right.name));
    for module in modules {
        let relative = module
            .path
            .strip_prefix(&project.source_root)
            .map_err(|_| {
                Error::Invalid(format!(
                    "source module '{}' is outside package source root",
                    module.name
                ))
            })?;
        let source = hash_file(
            &mut hasher,
            &format!("module:{}", module.name),
            &module.path,
        )?;
        hash_bytes(&mut hasher, relative.to_string_lossy().as_bytes());
        // Preserve existing digests for projects without resource calls.
        // Lock all source modules, including test-only and unreachable inputs.
        if let Ok(text) = std::str::from_utf8(&source) {
            if text.contains("embed_") {
                let mut parsed = memobits_syntax::parse(memobits_diagnostics::SourceId(0), text);
                let root = project
                    .manifest_path
                    .parent()
                    .ok_or_else(|| Error::Invalid("resource manifest has no directory".into()))?;
                let mut errors = Vec::new();
                crate::embed::visit(
                    &mut parsed.module,
                    root,
                    &project.manifest.prelude,
                    &mut errors,
                    Some(&mut hasher),
                );
                if let Some(error) = errors.first() {
                    return Err(Error::Invalid(format!(
                        "module '{}': {}",
                        module.name, error.message
                    )));
                }
            }
        }
    }
    Ok(hex(hasher.finalize().as_slice()))
}

fn hash_file(hasher: &mut Sha256, label: &str, path: &Path) -> Result<Vec<u8>, Error> {
    let bytes = fs::read(path).map_err(|source| Error::Io {
        path: path.to_path_buf(),
        source,
    })?;
    hash_bytes(hasher, label.as_bytes());
    hash_bytes(hasher, &bytes);
    Ok(bytes)
}

pub(crate) fn hash_bytes(hasher: &mut Sha256, bytes: &[u8]) {
    hasher.update((bytes.len() as u64).to_le_bytes());
    hasher.update(bytes);
}

fn hex_digest(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hex(hasher.finalize().as_slice())
}

fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut output = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        output.push(DIGITS[(byte >> 4) as usize] as char);
        output.push(DIGITS[(byte & 0x0f) as usize] as char);
    }
    output
}
