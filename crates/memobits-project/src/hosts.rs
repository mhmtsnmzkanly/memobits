//! Parse the on-disk schema separately from the selected compiler view.
use crate::manifest::{invalid, Build, Dependency, Error, Host, HostImport, Manifest, Package};
use serde::Deserialize;
use std::{collections::BTreeMap, path::PathBuf};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct File {
    package: Metadata,
    #[serde(default)]
    exports: BTreeMap<String, String>,
    #[serde(default)]
    prelude: BTreeMap<String, String>,
    #[serde(default)]
    dependencies: BTreeMap<String, Dependency>,
    #[serde(default)]
    host: BTreeMap<String, Target>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Metadata {
    name: String,
    version: Option<String>,
    src: Option<PathBuf>,
    default_host: Option<String>,
}

#[derive(Clone, Copy, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Allocator {
    Fixed,
    Growable,
}

#[derive(Clone, Default, Deserialize)]
#[serde(default, deny_unknown_fields)]
struct Target {
    entry: Option<String>,
    allocator: Option<Allocator>,
    fixed_heap_pages: Option<u32>,
    stack_size: Option<i64>,
    strip: bool,
    permissions: Permissions,
    custom: BTreeMap<String, Custom>,
    exports: BTreeMap<String, String>,
    dependencies: BTreeMap<String, Dependency>,
}

#[derive(Hash, Debug, Clone, Default, PartialEq, Eq, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct Permissions {
    pub required: Vec<String>,
    pub optional: Vec<String>,
}

fn merge<T: Clone>(
    shared: &BTreeMap<String, T>,
    extra: BTreeMap<String, T>,
    table: &str,
) -> Result<BTreeMap<String, T>, Error> {
    let mut all = shared.clone();
    for (name, value) in extra {
        if all.insert(name.clone(), value).is_some() {
            return Err(invalid(format!(
                "host {table} duplicates shared name '{name}'"
            )));
        }
    }
    Ok(all)
}

// This is the admissible signature set. Only extern declarations in the
// selected application can produce imports in the resulting module.
fn console_signatures() -> Vec<HostImport> {
    use memobits_core::host::{CONSOLE, CONSOLE_MODULE};
    CONSOLE
        .iter()
        .map(|signature| HostImport {
            module: CONSOLE_MODULE.into(),
            name: signature.name.into(),
            params: signature.params.to_vec(),
            result: signature.result,
        })
        .collect()
}

#[derive(Clone, Deserialize)]
#[serde(deny_unknown_fields)]
struct Custom {
    params: Vec<memobits_core::host::HostValueType>,
    result: memobits_core::host::HostValueType,
}

impl Host {
    pub fn custom_api(
        &self,
        provider: &memobits_core::host::Provider,
    ) -> impl Iterator<
        Item = (
            &str,
            &[memobits_core::host::HostValueType],
            memobits_core::host::HostValueType,
        ),
    > {
        let enabled = provider.module == memobits_core::host::CUSTOM_MODULE;
        self.custom
            .values()
            .filter(move |_| enabled)
            .map(|op| (op.name.as_str(), op.params.as_slice(), op.result))
    }

    pub(crate) fn validate(&self) -> Result<(), Error> {
        let name = self
            .profile
            .as_deref()
            .ok_or_else(|| invalid("missing host name"))?;
        if !matches!(name, "cli" | "core") {
            return Err(invalid(format!("unsupported host '{name}'")));
        }
        use memobits_core::host::HostValueType::*;
        if self.requests("custom") == self.custom.is_empty() {
            return Err(invalid(
                "request custom and declare at least one function in [host.cli.custom] together",
            ));
        }
        let scalar = |ty| matches!(ty, I32 | I64 | F32 | F64);
        for (name, op) in &self.custom {
            if !crate::manifest::identifier(name)
                || name.len() > 128
                || matches!(
                    name.as_str(),
                    "granted" | "console_granted" | "Permission" | "_"
                )
                || op.params.len() > 16
                || !op.params.iter().copied().all(scalar)
                || !(scalar(op.result) || op.result == Unit)
            {
                return Err(invalid(format!("invalid custom function '{name}': expected up to 16 scalar parameters and a scalar or unit result")));
            }
        }
        let permissions = &self.permissions;
        let mut seen = std::collections::BTreeSet::new();
        for capability in permissions.required.iter().chain(&permissions.optional) {
            if name != "cli"
                || !memobits_core::host::PROVIDERS
                    .iter()
                    .any(|p| p.capability == capability)
            {
                return Err(invalid(format!(
                    "unsupported capability '{capability}' for host '{name}'"
                )));
            }
            if !seen.insert(capability) {
                return Err(invalid(format!("duplicate capability '{capability}'")));
            }
        }
        Ok(())
    }

    pub fn requests(&self, service: &str) -> bool {
        self.permissions
            .required
            .iter()
            .chain(&self.permissions.optional)
            .any(|s| s == service)
    }

    pub fn operation(&self, module: &str, name: &str) -> Option<HostImport> {
        use memobits_core::host::{provider, HostValueType, CONSOLE_MODULE};
        if let Some(p) = provider(module) {
            if !self.requests(p.capability) {
                return None;
            }
            if p.module == memobits_core::host::CUSTOM_MODULE && name != "granted" {
                return self.custom.get(name).cloned();
            }
            if p.module != CONSOLE_MODULE {
                let (name, params, result) = if name == "granted" {
                    ("granted", &[][..], HostValueType::U32)
                } else {
                    p.api(true).find(|(n, _, _)| *n == name)?
                };
                return Some(HostImport {
                    module: p.module.into(),
                    name: name.into(),
                    params: params.to_vec(),
                    result,
                });
            }
        }
        self.imports().iter().find(|i| i.name == name).cloned()
    }

    pub fn imports(&self) -> &[HostImport] {
        static CONSOLE: std::sync::LazyLock<Vec<HostImport>> =
            std::sync::LazyLock::new(console_signatures);
        if self
            .permissions
            .required
            .iter()
            .chain(&self.permissions.optional)
            .any(|c| c == "console")
        {
            &CONSOLE
        } else {
            &[]
        }
    }
}

impl File {
    fn select(&self, name: &str, mut target: Target) -> Result<Manifest, Error> {
        target.permissions.required.sort();
        target.permissions.optional.sort();
        let selected = Manifest {
            package: Package {
                name: self.package.name.clone(),
                version: self.package.version.clone(),
                entry: target.entry,
                src: self.package.src.clone().unwrap_or_else(|| "./src".into()),
            },
            build: Build {
                alloc: target.allocator.map(|a| matches!(a, Allocator::Growable)),
                fixed_heap_pages: target.fixed_heap_pages,
                stack_size: target.stack_size,
            },
            host: Some(Host {
                profile: Some(name.into()),
                permissions: target.permissions,
                strip: target.strip,
                custom: target
                    .custom
                    .into_iter()
                    .map(|(name, op)| {
                        (
                            name.clone(),
                            HostImport {
                                module: memobits_core::host::CUSTOM_MODULE.into(),
                                name,
                                params: op.params,
                                result: op.result,
                            },
                        )
                    })
                    .collect(),
            }),
            export: merge(&self.exports, target.exports, "exports")?,
            dependencies: merge(&self.dependencies, target.dependencies, "dependencies")?,
            prelude: self.prelude.clone(),
        };
        selected.validate()?;
        Ok(selected)
    }
}

impl Manifest {
    /// A source-only rename must preserve every target in the manifest.
    pub fn names_definition(text: &str, definition: &str) -> Result<bool, Error> {
        let file: File = toml::from_str(text).map_err(Error::Toml)?;
        Ok(file
            .exports
            .values()
            .chain(file.prelude.values())
            .any(|s| s == definition)
            || file.host.values().any(|target| {
                target.entry.as_deref() == Some(definition)
                    || target.exports.values().any(|s| s == definition)
            }))
    }

    pub fn entry_module(&self) -> Option<&str> {
        self.package
            .entry
            .as_deref()
            .map(|entry| entry.rsplit_once("::").map_or(entry, |(module, _)| module))
    }

    pub fn host_name(&self) -> Option<&str> {
        self.host.as_ref()?.profile.as_deref()
    }

    pub fn parse_host(text: &str, requested: Option<&str>) -> Result<Self, Error> {
        let file: File = toml::from_str(text).map_err(Error::Toml)?;
        let default = file.package.default_host.as_deref().unwrap_or("cli");
        let name = requested.unwrap_or(default);
        // A host-independent source library can be linked into either target.
        if file.host.is_empty() && file.package.default_host.is_none() {
            return file.select(name, Target::default());
        }
        if !file.host.contains_key(default) {
            return Err(invalid(format!("missing default host '{default}'")));
        }
        let mut selected = None;
        for (key, target) in &file.host {
            let manifest = file.select(key, target.clone())?;
            if key == name {
                selected = Some(manifest);
            }
        }
        selected.ok_or_else(|| invalid(format!("project does not define host '{name}'")))
    }
}
