//! Resolve the intersection of runner grants and artifact requests once.

use super::errors::CliResult;
use memobits_package_abi::artifact::Header;
use memobits_project::Project;
use memobits_runtime::Host;
use std::ffi::{OsStr, OsString};

#[derive(Default)]
pub(super) struct Grants {
    launch: memobits_runner::Launch,
}

impl Grants {
    pub(super) fn take(
        &mut self,
        arg: &OsStr,
        args: &mut impl Iterator<Item = OsString>,
    ) -> CliResult<bool> {
        Ok(self.launch.take(arg, args)?)
    }

    pub(super) fn resolve(
        &self,
        project: Option<&Project>,
        header: Option<&Header>,
    ) -> CliResult<Host> {
        let (required, optional) = if let Some(header) = header {
            (&header.required, &header.optional)
        } else if let Some(host) = project.and_then(|p| p.manifest.host.as_ref()) {
            (&host.permissions.required, &host.permissions.optional)
        } else {
            return Ok(Host::default());
        };
        Ok(self.launch.resolve(required, optional)?)
    }
}
