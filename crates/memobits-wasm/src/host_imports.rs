//! Typed view of the host imports the backend adapts. Import names are
//! matched once here; emission and validation dispatch on [`ConsoleImport`].

use memobits_ir::Function;

pub(crate) use memobits_core::host::{ConsoleImport, CONSOLE_MODULE};
/// Prefix of the host modules that stand for binary package dependencies.
pub(crate) const PACKAGE_MODULE_PREFIX: &str = "memobits:package:";

/// The `(module, name)` of a host import function.
pub(crate) fn host_import(function: &Function) -> Option<(&str, &str)> {
    let module = function.path.module.as_slice();
    if module.len() == 2 && module[0] == memobits_ir::HOST_IMPORT_MODULE {
        Some((module[1].as_str(), function.path.name.as_str()))
    } else {
        None
    }
}

/// The console capability a host import function names, if any.
pub(crate) fn console_import(function: &Function) -> Option<ConsoleImport> {
    match host_import(function)? {
        (CONSOLE_MODULE, name) => ConsoleImport::from_name(name),
        _ => None,
    }
}

/// Whether a host import module names a binary package dependency.
pub(crate) fn is_package_module(module: &str) -> bool {
    module.starts_with(PACKAGE_MODULE_PREFIX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn console_names_map_to_typed_capabilities() {
        assert_eq!(
            ConsoleImport::from_name("write_i32"),
            Some(ConsoleImport::WriteI32)
        );
        assert_eq!(
            ConsoleImport::from_name("read_line"),
            Some(ConsoleImport::ReadLine)
        );
        assert!(ConsoleImport::from_name("read_into")
            .unwrap()
            .is_sized_read());
        assert!(ConsoleImport::from_name("read_line_into")
            .unwrap()
            .is_sized_read());
        assert!(!ConsoleImport::WriteStr.is_sized_read());
        assert_eq!(
            ConsoleImport::from_name("console_granted"),
            Some(ConsoleImport::Granted)
        );
        assert_eq!(ConsoleImport::from_name("read_line_len"), None);
        assert_eq!(ConsoleImport::from_name("read_line_copy"), None);
        assert!(is_package_module("memobits:package:codec"));
        assert!(!is_package_module(CONSOLE_MODULE));
    }
}
