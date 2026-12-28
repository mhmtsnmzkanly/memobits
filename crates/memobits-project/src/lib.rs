//! Project manifests and deterministic source-module discovery.
//!
//! Discovery inventories paths only; it does not read or compile source files.

mod abi_bridge;
mod discover;
mod embed;
pub use embed::expand as expand_resources;
mod export_cache;
pub use export_cache::ExportCache;
mod graph;
mod hosts;
pub use hosts::Permissions;
mod lock;
mod manifest;

pub use discover::{discover_modules, load_source_project, Module, Project};
pub use graph::{
    BinaryPackageArtifact, BinaryPackageExport, BinaryPackageTypeExport, ExternalSourceArtifact,
    PackageCompilation, PackageDependency, PackageGraph, PackageIdentity, PackageNode,
    SourcePackageExport, SourcePackageModule,
};
pub use lock::{LockedDependency, LockedIdentity, LockedPackage, Lockfile, LOCK_FORMAT_VERSION};
pub use manifest::{
    Build, Dependency, DependencyKind, DependencyMemory, Error, Host, HostImport, HostValueType,
    Manifest, Package, DEFAULT_MANIFEST, DEFAULT_STACK_SIZE, MAX_STACK_SIZE, MIN_STACK_SIZE,
    STACK_SIZE_ALIGNMENT,
};

#[cfg(test)]
mod tests;
