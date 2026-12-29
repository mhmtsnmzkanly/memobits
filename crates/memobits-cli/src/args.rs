use super::errors::{CliError, CliResult};
use std::{
    ffi::{OsStr, OsString},
    path::PathBuf,
};

pub(super) fn is_help(arg: &OsStr) -> bool {
    arg == "--help" || arg == "-h"
}

pub(super) fn ensure_help_end(has_trailing_arguments: bool) -> CliResult<()> {
    if has_trailing_arguments {
        return Err(CliError::usage("unexpected arguments after --help"));
    }
    Ok(())
}

pub(super) fn ensure_unique(already_set: bool, flag: &str) -> CliResult<()> {
    if already_set {
        return Err(CliError::usage(format!(
            "{flag} may only be specified once"
        )));
    }
    Ok(())
}

pub(super) fn set_flag(flag: &mut bool, name: &str) -> CliResult<()> {
    ensure_unique(*flag, name)?;
    *flag = true;
    Ok(())
}

/// Read a nonempty, non-option value without converting its native encoding.
pub(super) fn take_value(
    args: &mut impl Iterator<Item = OsString>,
    missing_message: &str,
) -> CliResult<OsString> {
    args.next()
        .filter(|value| !value.is_empty() && !value.to_string_lossy().starts_with('-'))
        .ok_or_else(|| CliError::usage(missing_message))
}

pub(super) fn take_debug_file(
    debug: &mut Option<PathBuf>,
    args: &mut impl Iterator<Item = OsString>,
) -> CliResult<()> {
    ensure_unique(debug.is_some(), "--debug-file")?;
    *debug = Some(take_value(args, "--debug-file requires a path")?.into());
    Ok(())
}

/// Consume the value of an already recognized `--project` option.
pub(super) fn take_project(
    selected: &mut Option<PathBuf>,
    args: &mut impl Iterator<Item = OsString>,
) -> CliResult<()> {
    ensure_unique(selected.is_some(), "--project")?;
    let value = take_value(args, "--project requires a manifest path")?;
    *selected = Some(PathBuf::from(value));
    Ok(())
}

/// The `--fuel N` and `--no-fuel-limit` options shared by run and test.
#[derive(Default)]
pub(super) struct FuelArgs {
    limit: Option<u64>,
    unlimited: bool,
}

impl FuelArgs {
    /// Consumes `arg` (and its value, if any) when it is a fuel option.
    pub(super) fn take(
        &mut self,
        arg: &OsString,
        args: &mut impl Iterator<Item = OsString>,
    ) -> CliResult<bool> {
        match arg.to_str() {
            Some("--no-fuel-limit") => {
                set_flag(&mut self.unlimited, "--no-fuel-limit")?;
                Ok(true)
            }
            Some("--fuel") => {
                ensure_unique(self.limit.is_some(), "--fuel")?;
                let value = args
                    .next()
                    .ok_or_else(|| CliError::usage("--fuel requires a positive integer"))?;
                let text = value.to_string_lossy();
                let limit = text
                    .parse::<u64>()
                    .ok()
                    .filter(|limit| *limit > 0)
                    .ok_or_else(|| {
                        CliError::usage(format!(
                            "--fuel requires a positive integer, found '{text}'"
                        ))
                    })?;
                self.limit = Some(limit);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    pub(super) fn options(&self) -> CliResult<memobits_runtime::RunOptions> {
        if self.unlimited && self.limit.is_some() {
            return Err(CliError::usage(
                "--fuel and --no-fuel-limit cannot be used together",
            ));
        }
        Ok(memobits_runtime::RunOptions {
            fuel: if self.unlimited {
                None
            } else {
                Some(self.limit.unwrap_or(memobits_runtime::DEFAULT_FUEL))
            },
        })
    }
}

pub(super) fn take_host(
    host: &mut Option<String>,
    args: &mut impl Iterator<Item = OsString>,
) -> CliResult<()> {
    ensure_unique(host.is_some(), "--host")?;
    let name = take_value(args, "--host requires a target name")?;
    *host = Some(
        name.into_string()
            .map_err(|_| CliError::usage("invalid host name"))?,
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn help_aliases_and_trailing_arguments() {
        assert!(is_help(OsStr::new("--help")));
        assert!(is_help(OsStr::new("-h")));
        assert!(!is_help(OsStr::new("--HELP")));
        assert_eq!(ensure_help_end(false), Ok(()));
        assert_eq!(
            ensure_help_end(true),
            Err(CliError::usage("unexpected arguments after --help"))
        );
    }

    #[test]
    fn unique_flags_preserve_the_original_error() {
        for name in ["--lib", "--tests", "--core", "--no-fuel-limit"] {
            let mut flag = false;
            assert_eq!(set_flag(&mut flag, name), Ok(()));
            assert!(flag);
            assert_eq!(
                set_flag(&mut flag, name),
                Err(CliError::usage(format!(
                    "{name} may only be specified once"
                )))
            );
        }
    }

    #[test]
    fn option_values_preserve_command_specific_errors() {
        for message in [
            "--output requires a file path",
            "--entry requires an export name",
        ] {
            for value in [None, Some(""), Some("--help"), Some("-")] {
                let mut args = value.map(OsString::from).into_iter();
                assert_eq!(
                    take_value(&mut args, message),
                    Err(CliError::usage(message))
                );
            }
            let mut args = [OsString::from("value with spaces")].into_iter();
            assert_eq!(
                take_value(&mut args, message),
                Ok(OsString::from("value with spaces"))
            );
        }
    }

    #[test]
    fn project_requires_a_nonempty_nonflag_value() {
        for value in [None, Some(""), Some("--help"), Some("-")] {
            let mut selected = None;
            let mut args = value.map(OsString::from).into_iter();
            assert_eq!(
                take_project(&mut selected, &mut args),
                Err(CliError::usage("--project requires a manifest path"))
            );
            assert!(selected.is_none());
        }
    }

    #[test]
    fn project_duplicate_does_not_consume_the_next_argument() {
        let mut selected = Some(PathBuf::from("first.toml"));
        let mut args = [OsString::from("second.toml")].into_iter();
        assert_eq!(
            take_project(&mut selected, &mut args),
            Err(CliError::usage("--project may only be specified once"))
        );
        assert_eq!(selected, Some(PathBuf::from("first.toml")));
        assert_eq!(args.next(), Some(OsString::from("second.toml")));
    }

    #[test]
    fn project_preserves_the_native_path() {
        #[cfg(not(unix))]
        let path = OsString::from("project with spaces.toml");
        #[cfg(unix)]
        let path = {
            use std::os::unix::ffi::OsStringExt;
            OsString::from_vec(vec![b'p', 0xff, b'.', b't'])
        };
        let mut selected = None;
        let mut args = [path.clone()].into_iter();
        assert_eq!(take_project(&mut selected, &mut args), Ok(()));
        assert_eq!(selected, Some(PathBuf::from(path)));
        assert_eq!(args.next(), None);
    }

    #[test]
    fn fuel_defaults_and_unknown_arguments() {
        let mut fuel = FuelArgs::default();
        let mut args = [OsString::from("untouched")].into_iter();
        assert!(!fuel.take(&OsString::from("--project"), &mut args).unwrap());
        assert_eq!(args.next(), Some(OsString::from("untouched")));
        assert_eq!(
            fuel.options().unwrap().fuel,
            Some(memobits_runtime::DEFAULT_FUEL)
        );
    }

    #[test]
    fn fuel_rejects_missing_and_invalid_values() {
        for value in [None, Some(""), Some("0"), Some("-1"), Some("no")] {
            let mut fuel = FuelArgs::default();
            let mut args = value.map(OsString::from).into_iter();
            let message = match value {
                None => "--fuel requires a positive integer".to_owned(),
                Some(text) => format!("--fuel requires a positive integer, found '{text}'"),
            };
            assert_eq!(
                fuel.take(&OsString::from("--fuel"), &mut args),
                Err(CliError::usage(message))
            );
        }
    }

    #[test]
    fn fuel_rejects_duplicate_and_conflicting_options() {
        let mut fuel = FuelArgs::default();
        let mut args = [OsString::from("42")].into_iter();
        assert!(fuel.take(&OsString::from("--fuel"), &mut args).unwrap());
        assert_eq!(fuel.options().unwrap().fuel, Some(42));
        assert_eq!(
            fuel.take(&OsString::from("--fuel"), &mut args),
            Err(CliError::usage("--fuel may only be specified once"))
        );
        let unlimited = OsString::from("--no-fuel-limit");
        assert!(fuel.take(&unlimited, &mut args).unwrap());
        assert_eq!(
            fuel.take(&unlimited, &mut args),
            Err(CliError::usage(
                "--no-fuel-limit may only be specified once"
            ))
        );
        assert_eq!(
            fuel.options().err(),
            Some(CliError::usage(
                "--fuel and --no-fuel-limit cannot be used together"
            ))
        );
    }

    #[test]
    fn unlimited_fuel_removes_the_limit() {
        let mut fuel = FuelArgs::default();
        assert!(fuel
            .take(&OsString::from("--no-fuel-limit"), &mut std::iter::empty())
            .unwrap());
        assert_eq!(fuel.options().unwrap().fuel, None);
    }
}
