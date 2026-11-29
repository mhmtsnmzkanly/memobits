use super::diagnostics::diagnostic;
use std::{ffi::OsString, path::PathBuf};

/// Consume the value of an already recognized `--project` option.
pub(super) fn take_project(
    selected: &mut Option<PathBuf>,
    args: &mut impl Iterator<Item = OsString>,
) -> Result<(), String> {
    if selected.is_some() {
        return Err(diagnostic(4, "--project may only be specified once"));
    }
    let value = args
        .next()
        .filter(|value| !value.is_empty() && !value.to_string_lossy().starts_with('-'))
        .ok_or_else(|| diagnostic(4, "--project requires a manifest path"))?;
    *selected = Some(PathBuf::from(value));
    Ok(())
}

/// The `--fuel N` and `--no-fuel-limit` options shared by run, exec and test.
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
    ) -> Result<bool, String> {
        match arg.to_str() {
            Some("--no-fuel-limit") => {
                if self.unlimited {
                    return Err(diagnostic(4, "--no-fuel-limit may only be specified once"));
                }
                self.unlimited = true;
                Ok(true)
            }
            Some("--fuel") => {
                if self.limit.is_some() {
                    return Err(diagnostic(4, "--fuel may only be specified once"));
                }
                let value = args
                    .next()
                    .ok_or_else(|| diagnostic(4, "--fuel requires a positive integer"))?;
                let text = value.to_string_lossy();
                let limit = text
                    .parse::<u64>()
                    .ok()
                    .filter(|limit| *limit > 0)
                    .ok_or_else(|| {
                        diagnostic(
                            4,
                            format!("--fuel requires a positive integer, found '{text}'"),
                        )
                    })?;
                self.limit = Some(limit);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    pub(super) fn options(&self) -> Result<memobits_runtime::RunOptions, String> {
        if self.unlimited && self.limit.is_some() {
            return Err(diagnostic(
                4,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn project_requires_a_nonempty_nonflag_value() {
        for value in [None, Some(""), Some("--help"), Some("-")] {
            let mut selected = None;
            let mut args = value.map(OsString::from).into_iter();
            assert_eq!(
                take_project(&mut selected, &mut args),
                Err(diagnostic(4, "--project requires a manifest path"))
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
            Err(diagnostic(4, "--project may only be specified once"))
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
        assert!(!fuel
            .take(&OsString::from("--project"), &mut args)
            .unwrap());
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
                Err(diagnostic(4, message))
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
            Err(diagnostic(4, "--fuel may only be specified once"))
        );
        let unlimited = OsString::from("--no-fuel-limit");
        assert!(fuel.take(&unlimited, &mut args).unwrap());
        assert_eq!(
            fuel.take(&unlimited, &mut args),
            Err(diagnostic(4, "--no-fuel-limit may only be specified once"))
        );
        assert_eq!(
            fuel.options().err(),
            Some(diagnostic(
                4,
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
