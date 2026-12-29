use std::path::{Component, Path};

// Parse only Cargo's package-specific suffix. The build script's output
// may have been cleaned, so only the profile directory needs to exist.
fn profile_dir(out: &Path) -> Option<&Path> {
    const PACKAGE: &str = env!("CARGO_PKG_NAME");
    if !out.is_absolute()
        || out.components().any(|part| part == Component::ParentDir)
        || !out.ends_with("out")
    {
        return None;
    }
    let artifact = out.parent()?;
    let name = artifact.file_name()?.to_str()?;
    let parent = artifact.parent()?;
    let (build, fingerprint) =
        if let Some(hash) = name.strip_prefix(concat!(env!("CARGO_PKG_NAME"), "-")) {
            (parent, hash)
        } else if parent.ends_with(PACKAGE) {
            (parent.parent()?, name)
        } else {
            return None;
        };
    if !build.ends_with("build")
        || fingerprint.is_empty()
        || !fingerprint.bytes().all(|byte| byte.is_ascii_hexdigit())
    {
        return None;
    }
    let profile = build.parent()?;
    profile.file_name()?;
    Some(profile)
}

pub(super) fn is_build_bin(canonical_bin: &Path, out: &Path) -> bool {
    profile_dir(out)
        .and_then(|profile| profile.canonicalize().ok())
        .is_some_and(|dir| dir == canonical_bin)
}

#[cfg(test)]
mod tests {
    use super::*;

    const LAYOUTS: [&str; 2] = ["build/memobits-cli-a1/out", "build/memobits-cli/123ABC/out"];

    #[test]
    fn recognizes_both_layouts_without_build_intermediates() {
        let profile = Path::new(env!("CARGO_MANIFEST_DIR"))
            .canonicalize()
            .unwrap();
        for suffix in LAYOUTS {
            let out = profile.join(suffix);
            assert!(!out.exists());
            assert!(is_build_bin(&profile, &out));
            assert!(!is_build_bin(&profile.join("build"), &out));
            assert!(!is_build_bin(profile.parent().unwrap(), &out));
            assert!(!is_build_bin(&profile.with_file_name("sibling"), &out));
        }
    }

    #[test]
    fn custom_target_and_profile_can_contain_build_components() {
        let profile =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("build/custom-target/triple/build");
        for suffix in LAYOUTS {
            assert_eq!(profile_dir(&profile.join(suffix)), Some(profile.as_path()));
        }
    }

    #[test]
    fn rejects_unrecognized_output_paths() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR"));
        assert_eq!(
            profile_dir(Path::new("debug/build/memobits-cli-a1/out")),
            None
        );
        let volume = root.ancestors().last().unwrap();
        assert_eq!(profile_dir(&volume.join(LAYOUTS[0])), None);
        for suffix in [
            "target/../debug/build/memobits-cli-a1/out",
            "rebuild/memobits-cli-a1/out",
            "build/other-a1/out",
            "build/other/a1/out",
            "build/memobits-cli-/out",
            "build/memobits-cli/out",
            "build/memobits-cli-xyz/out",
            "build/memobits-cli/a1-b2/out",
            "build/memobits-cli/a1/extra/out",
            "build/extra/memobits-cli-a1/out",
            "build/memobits-cli-a1/other",
        ] {
            assert_eq!(profile_dir(&root.join(suffix)), None, "{suffix}");
        }
    }
}
