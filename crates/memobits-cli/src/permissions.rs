//! Resolve the intersection of runner grants and artifact requests once.
use super::args::{ensure_unique, take_value};
use super::errors::{CliError, CliResult};
use memobits_package_abi::artifact::Header;
use memobits_project::Project;
use memobits_runtime::HostCapability;
use std::ffi::{OsStr, OsString};

#[derive(Default)]
pub(super) struct Grants {
    console: Option<bool>,
}

impl Grants {
    pub(super) fn take(
        &mut self,
        arg: &OsStr,
        args: &mut impl Iterator<Item = OsString>,
    ) -> CliResult<bool> {
        if arg != "--allow" {
            return Ok(false);
        }
        ensure_unique(self.console.is_some(), "--allow")?;
        let value = take_value(args, "--allow requires a capability list or all")?;
        let value = value
            .to_str()
            .ok_or_else(|| CliError::usage("invalid capability name"))?;
        match value {
            "all" | "console" => self.console = Some(true),
            _ => {
                return Err(CliError::usage(format!(
                    "unsupported or duplicate capability in --allow '{value}'"
                )))
            }
        }
        Ok(true)
    }

    pub(super) fn resolve(
        &self,
        project: Option<&Project>,
        header: Option<&Header>,
    ) -> CliResult<Vec<HostCapability>> {
        let (required, optional) = if let Some(header) = header {
            (&header.required, &header.optional)
        } else if let Some(host) = project.and_then(|p| p.manifest.host.as_ref()) {
            (&host.permissions.required, &host.permissions.optional)
        } else {
            return Ok(vec![]);
        };
        let granted = self.console == Some(true);
        Ok(memobits_runner::resolve(required, optional, granted)?)
    }
}
