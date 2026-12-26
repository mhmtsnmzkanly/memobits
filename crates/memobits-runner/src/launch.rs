//! Parse runner grants independently of the artifact's requests.
use crate::{LoadError, LoadResult};
use memobits_host::{files, inputs::Access, Host};
use std::{
    collections::BTreeSet,
    ffi::{OsStr, OsString},
    sync::Arc,
};

#[derive(Default)]
pub struct Launch {
    http: Option<memobits_host::http::Provider>,
    custom: memobits_host::custom::Registry,
    allow: Option<BTreeSet<String>>,
    names: BTreeSet<String>,
    cwd_name: Option<String>,
    arguments: Vec<OsString>,
    reads: files::Paths,
    writes: files::Paths,
    deletes: files::Paths,
    moves: files::Paths,
}

fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .enumerate()
            .all(|(i, c)| c == b'_' || c.is_ascii_alphabetic() || (i > 0 && c.is_ascii_digit()))
}

impl Launch {
    pub fn with_http(mut self, client: memobits_host::http::Provider) -> Self {
        self.http = Some(client);
        self
    }

    /// Move callbacks into this launch. No global registrations are retained.
    pub fn with_custom(mut self, registry: memobits_host::custom::Registry) -> Self {
        self.custom = registry;
        self
    }
    pub fn take(
        &mut self,
        arg: &OsStr,
        args: &mut impl Iterator<Item = OsString>,
    ) -> LoadResult<bool> {
        match arg.to_str() {
            Some("--") => self.arguments.extend(args),
            Some("--allow") => {
                if self.allow.is_some() {
                    return Err(LoadError::usage("--allow may only be specified once"));
                }
                let value = args
                    .next()
                    .and_then(|a| a.into_string().ok())
                    .ok_or_else(|| LoadError::usage("--allow requires a capability list or all"))?;
                let mut names = BTreeSet::new();
                for name in value.split(',') {
                    if !matches!(
                        name,
                        "console" | "args" | "wall" | "monotonic" | "random" | "all"
                    ) || !names.insert(name.to_owned())
                        || (name == "all" && value != "all")
                    {
                        return Err(LoadError::usage(format!(
                            "unsupported or duplicate capability in --allow '{value}'"
                        )));
                    }
                }
                self.allow = Some(names);
            }
            Some(flag @ ("--allow-read" | "--allow-write" | "--allow-delete" | "--allow-move")) => {
                let value = args
                    .next()
                    .and_then(|a| a.into_string().ok())
                    .ok_or_else(|| LoadError::usage(format!("{flag} requires NAME=PATH")))?;
                let (key, path) = value
                    .split_once('=')
                    .ok_or_else(|| LoadError::usage(format!("{flag} requires NAME=PATH")))?;
                let paths = if flag == "--allow-read" {
                    &mut self.reads
                } else if flag == "--allow-delete" {
                    &mut self.deletes
                } else if flag == "--allow-move" {
                    &mut self.moves
                } else {
                    &mut self.writes
                };
                if !files::valid_key(key)
                    || path.is_empty()
                    || paths.len() >= files::MAX_FILES
                    || paths.contains_key(key)
                {
                    return Err(LoadError::usage(format!(
                        "invalid, duplicate or excessive file grant for {flag}"
                    )));
                }
                paths.insert(key.to_owned(), path.into());
            }
            Some("--allow-cwd") => {
                let name = args
                    .next()
                    .and_then(|a| a.into_string().ok())
                    .ok_or_else(|| LoadError::usage("--allow-cwd requires a variable name"))?;
                if !valid_name(&name) || self.cwd_name.is_some() || self.names.contains(&name) {
                    return Err(LoadError::usage(
                        "--allow-cwd requires a distinct portable variable name and may be specified once",
                    ));
                }
                self.cwd_name = Some(name);
            }
            Some("--allow-env") => {
                let name = args
                    .next()
                    .and_then(|a| a.into_string().ok())
                    .ok_or_else(|| LoadError::usage("--allow-env requires a variable name"))?;
                if !valid_name(&name)
                    || self.cwd_name.as_ref() == Some(&name)
                    || !self.names.insert(name)
                {
                    return Err(LoadError::usage(
                        "--allow-env requires a distinct portable variable name",
                    ));
                }
            }
            _ => return Ok(false),
        }
        Ok(true)
    }

    pub fn resolve(&self, required: &[String], optional: &[String]) -> LoadResult<Host> {
        self.capture(required, optional, |name| std::env::var_os(name))
    }

    fn capture(
        &self,
        required: &[String],
        optional: &[String],
        mut read: impl FnMut(&str) -> Option<OsString>,
    ) -> LoadResult<Host> {
        let allowed = |name: &str| {
            self.allow
                .as_ref()
                .is_some_and(|a| a.contains("all") || a.contains(name))
        };
        let requested = |name: &str| required.iter().chain(optional).any(|n| n == name);
        for name in required {
            if name == "http" && self.http.is_none() {
                return Err(LoadError::usage(
                    "missing required capability 'http'; bind destinations in the embedding SDK",
                ));
            }
            if name == "custom" && self.custom.is_empty() {
                return Err(LoadError::usage(
                    "missing required capability 'custom'; register callbacks in the embedding SDK",
                ));
            }
            if name == "fs_read" && self.reads.is_empty() {
                return Err(LoadError::usage(
                    "missing required capability 'fs_read'; grant with --allow-read NAME=PATH",
                ));
            }
            if name == "fs_write" && self.writes.is_empty() && self.deletes.is_empty() {
                return Err(LoadError::usage(
                    "missing required capability 'fs_write'; grant with --allow-write NAME=PATH",
                ));
            }
            if name == "env" && self.names.is_empty() && self.cwd_name.is_none() {
                return Err(LoadError::usage(
                    "missing required capability 'env'; grant with --allow-env NAME or --allow-cwd NAME",
                ));
            }
            if matches!(name.as_str(), "args" | "wall" | "monotonic" | "random") && !allowed(name) {
                return Err(LoadError::usage(format!(
                    "missing required capability '{name}'; grant with --allow {name}"
                )));
            }
        }
        let other = |names: &[String]| {
            names
                .iter()
                .filter(|n| {
                    !matches!(
                        n.as_str(),
                        "http"
                            | "custom"
                            | "args"
                            | "env"
                            | "fs_read"
                            | "fs_write"
                            | "wall"
                            | "monotonic"
                            | "random"
                    )
                })
                .cloned()
                .collect::<Vec<_>>()
        };
        let grant = |name: &str| requested(name).then(|| allowed(name));
        let mut host = Host {
            samples: memobits_host::samples::Samples::native(
                grant("wall"),
                grant("monotonic"),
                grant("random"),
            ),
            capabilities: crate::resolve(&other(required), &other(optional), allowed("console"))?,
            ..Host::default()
        };
        if requested("http") {
            host.inputs.http = self.http.clone().map_or(Access::Denied, Access::Granted);
        }
        if requested("custom") {
            host.custom = if self.custom.is_empty() {
                Access::Denied
            } else {
                Access::Granted(self.custom.clone())
            };
        }
        if requested("args") {
            host.inputs.args = if allowed("args") {
                let args = self
                    .arguments
                    .iter()
                    .map(|s| {
                        s.to_str()
                            .map(Arc::from)
                            .ok_or_else(|| LoadError::usage("guest argument is not valid UTF-8"))
                    })
                    .collect::<LoadResult<Vec<_>>>()?;
                Access::Granted(args.into())
            } else {
                Access::Denied
            };
        }
        if requested("env") {
            host.inputs.env = if self.names.is_empty() && self.cwd_name.is_none() {
                Access::Denied
            } else {
                let mut values = std::collections::BTreeMap::new();
                for name in &self.names {
                    if let Some(value) = read(name) {
                        let value = value.into_string().map_err(|_| {
                            LoadError::usage(format!(
                                "environment value for '{name}' is not valid UTF-8"
                            ))
                        })?;
                        values.insert(name.clone(), Arc::from(value));
                    }
                }
                if let Some(name) = &self.cwd_name {
                    let path = std::env::current_dir()
                        .map_err(|_| LoadError::usage("cannot read working directory"))?;
                    let value = path
                        .to_str()
                        .ok_or_else(|| LoadError::usage("working directory is not valid UTF-8"))?;
                    if value.len() > 32768 {
                        return Err(LoadError::usage("working directory exceeds 32768 bytes"));
                    }
                    values.insert(name.clone(), Arc::from(value));
                }
                Access::Granted(Arc::new(values))
            };
        }
        if requested("fs_read") {
            host.inputs.reads = if self.reads.is_empty() {
                Access::Denied
            } else {
                Access::Granted(files::snapshot(&self.reads).map_err(LoadError::usage)?)
            };
        }
        if requested("fs_write") {
            host.inputs.writes = if self.writes.is_empty() && self.deletes.is_empty() {
                Access::Denied
            } else {
                Access::Granted(
                    files::Outputs::with_changes(&self.writes, &self.deletes, &self.moves)
                        .map_err(LoadError::usage)?,
                )
            };
        }
        Ok(host)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn launch(args: &[&str]) -> LoadResult<Launch> {
        let mut policy = Launch::default();
        let mut items = args.iter().map(OsString::from);
        while let Some(arg) = items.next() {
            assert!(policy.take(&arg, &mut items)?);
        }
        Ok(policy)
    }
    #[test]
    fn capture_only_requested_names_once() {
        let env = ["env".into()];
        assert!(launch(&["--allow", "all"])
            .unwrap()
            .resolve(&env, &[])
            .is_err());
        let p = launch(&["--allow-env", "MISSING", "--allow-env", "KEY"]).unwrap();
        p.capture(&[], &[], |_| panic!("unrequested read")).unwrap();
        let mut reads = Vec::new();
        let host = p
            .capture(&env, &[], |name| {
                reads.push(name.to_owned());
                (name == "KEY").then(|| OsString::from("é"))
            })
            .unwrap();
        for _ in 0..2 {
            assert_eq!(
                host.inputs.variable(b"KEY", 0, 3).unwrap().as_deref(),
                Some("é")
            );
            assert_eq!(host.inputs.variable(b"MISSING", 0, 7).unwrap(), None);
            assert_eq!(host.inputs.variable(b"OTHER", 0, 5).unwrap(), None);
        }
        assert_eq!(reads, ["KEY", "MISSING"]);
    }
    #[test]
    fn cwd_is_an_explicit_environment_alias() {
        for args in [
            &["--allow-cwd", "A", "--allow-env", "A"][..],
            &["--allow-env", "A", "--allow-cwd", "A"],
            &["--allow-cwd", "A", "--allow-cwd", "B"],
            &["--allow-cwd", "1BAD"],
            &["--allow-cwd"],
        ] {
            assert!(launch(args).is_err());
        }
        let policy = launch(&["--allow-cwd", "WORKDIR"]).unwrap();
        let unused = policy
            .capture(&[], &[], |_| panic!("unexpected env read"))
            .unwrap();
        assert_eq!(unused.inputs.env.decision(), None);
        let host = policy
            .capture(&["env".into()], &[], |_| panic!("unexpected env read"))
            .unwrap();
        let cwd = std::env::current_dir().unwrap();
        assert_eq!(
            host.inputs.variable(b"WORKDIR", 0, 7).unwrap().as_deref(),
            cwd.to_str()
        );
        assert_eq!(host.inputs.variable(b"OTHER", 0, 5).unwrap(), None);
    }
    #[test]
    fn flags_after_separator_are_data() {
        let p = launch(&["--allow", "console,args", "--", "", "--allow-env", "KEY"]).unwrap();
        let host = p.resolve(&["args".into()], &["env".into()]).unwrap();
        assert_eq!(host.inputs.count(), Ok(3));
        assert_eq!(host.inputs.argument(0).unwrap().as_deref(), Some(""));
        assert_eq!(host.inputs.env.decision(), Some(false));
        assert!(host.capabilities.is_empty());
        for args in [
            &["--allow", "args,args"][..],
            &["--allow", "all,args"],
            &["--allow-env", "A=B"],
            &["--allow-env", "A", "--allow-env", "A"],
        ] {
            assert!(launch(args).is_err());
        }
    }
}
