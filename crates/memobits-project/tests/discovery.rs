use memobits_project::{discover_modules, Manifest, Project};
use std::{
    fs,
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
};
static NEXT: AtomicU64 = AtomicU64::new(0);
struct Fixture(std::path::PathBuf);
impl Fixture {
    fn new() -> Self {
        let root = std::env::temp_dir().join(format!(
            "memobits-project-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        Self(root)
    }
    fn write(&self, path: &str, text: &str) {
        let path = self.0.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
}
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn override_resolves_source_from_manifest_and_inventories_without_parsing() {
    let f = Fixture::new();
    f.write("nested/custom.toml", "[package]\nname='demo'\nsrc='../code'\n[host.cli]\nentry='main::run'\n[exports]\nPublic='nested::z::value'\n[prelude]\nValue='nested::z::value'\n");
    f.write(
        "code/nested/z.mb",
        "invalid syntax is intentionally not parsed",
    );
    f.write("code/main.mb", "");
    f.write("code/README.txt", "ignored");
    let p = Project::load(&f.0, Some(Path::new("nested/custom.toml"))).unwrap();
    assert_eq!(
        p.modules
            .iter()
            .map(|m| m.name.as_str())
            .collect::<Vec<_>>(),
        ["main", "nested::z"]
    );
    assert_eq!(p.source_root, fs::canonicalize(f.0.join("code")).unwrap());
    assert!(p.modules.iter().all(|m| m.path.is_absolute()));
    assert_eq!(p.manifest.export["Public"], "nested::z::value");
}
#[test]
fn default_manifest_and_source_root() {
    let f = Fixture::new();
    f.write(
        "project.toml",
        "[package]\nname='library'\n[exports]\nrun='lib::run'",
    );
    f.write("src/lib.mb", "");
    let p = Project::load(&f.0, None).unwrap();
    assert_eq!(p.modules[0].name, "lib");
}
#[test]
fn missing_root_and_invalid_module_paths_are_errors() {
    let f = Fixture::new();
    assert!(discover_modules(f.0.join("absent")).is_err());
    f.write("bad-name.mb", "");
    assert!(discover_modules(&f.0)
        .unwrap_err()
        .to_string()
        .contains("invalid module path"));
}

#[test]
fn host_permissions_control_the_available_console_signatures() {
    let base = "[package]\nname='hosted'\n[host.cli]\nentry='main::run'\n";
    let plain = Manifest::parse(base).unwrap();
    assert_eq!(plain.host_name(), Some("cli"));
    assert!(plain.host.unwrap().imports().is_empty());
    let enabled = Manifest::parse(&format!("{base}permissions.required=['console']")).unwrap();
    let host = enabled.host.unwrap();
    let names = host
        .imports()
        .iter()
        .map(|i| i.name.as_str())
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        [
            "write_i32",
            "read_scalar",
            "console_granted",
            "write_scalar",
            "write_str",
            "write_error",
            "write_byte",
            "write_bytes",
            "flush",
            "is_terminal",
            "read_line",
            "read_into",
            "read_line_into"
        ]
    );
    for invalid in [
        "permissions.required=['unknown']",
        "permissions.optional=['console','console']",
        "permissions.capability='console'",
        "[[host.cli.imports]]\nname='write_str'",
        "[host.browser]\nentry='main::web'",
    ] {
        assert!(
            Manifest::parse(&format!("{base}{invalid}")).is_err(),
            "{invalid}"
        );
    }
}

#[cfg(unix)]
#[test]
fn rejects_symlink_cycles() {
    let f = Fixture::new();
    std::os::unix::fs::symlink(&f.0, f.0.join("cycle")).unwrap();
    assert!(discover_modules(&f.0)
        .unwrap_err()
        .to_string()
        .contains("symlinks"));
}

#[test]
fn build_alloc_defaults_to_true_and_parses_both_values() {
    use memobits_project::Manifest;
    let base = "[package]\nname = 'a'\n[host.cli]\nentry = 'main::main'\n";
    assert!(Manifest::parse(base).unwrap().alloc());
    assert!(Manifest::parse(&format!("{base}allocator = 'growable'\n"))
        .unwrap()
        .alloc());
    let off = Manifest::parse(&format!("{base}allocator = 'fixed'\nstack_size = 8192\n")).unwrap();
    assert!(!off.alloc());
    assert_eq!(off.stack_size(), 8192);
    // Only known allocator names are accepted.
    assert!(Manifest::parse(&format!("{base}allocator = 'no'\n")).is_err());
    assert!(Manifest::parse(&format!("{base}allocator = 0\n")).is_err());
}
