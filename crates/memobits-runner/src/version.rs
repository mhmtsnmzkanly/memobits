use std::ffi::OsString;

/// Report the caller's package version and this runner's compiled capabilities.
/// Neither rendering reads the current project or invokes an external program.
pub fn version_report(
    tool: &str,
    version: &str,
    mut args: impl Iterator<Item = OsString>,
) -> Result<String, String> {
    let json = match args.next() {
        None => false,
        Some(arg) if arg == "--json" && args.next().is_none() => true,
        _ => return Err(format!("expected {tool} --version [--json]")),
    };
    let (profile, engines): (_, &[&str]) = if cfg!(feature = "wasmtime") {
        ("default", &["wasmi", "wasmtime"])
    } else {
        ("light", &["wasmi"])
    };
    let target = env!("MEMOBITS_TARGET");
    let revision = option_env!("MEMOBITS_REVISION")
        .filter(|s| (7..=64).contains(&s.len()) && s.bytes().all(|b| b.is_ascii_hexdigit()));
    let artifact = memobits_package_abi::artifact::VERSION;
    let package = memobits_package_abi::FORMAT_VERSION;
    let provider = memobits_host::PROVIDER_VERSION;
    if json {
        return Ok(serde_json::json!({
            "tool": tool, "version": version, "revision": revision, "target": target,
            "profile": profile, "engines": engines,
            "formats": { "artifact": artifact, "package": package, "provider": provider }
        })
        .to_string());
    }
    Ok(format!(
        "{tool} {version} ({target}, {profile}, revision {})\nEngines: {}\nFormats: artifact {artifact}, package {package}, provider {provider}",
        revision.unwrap_or("unknown"),
        engines.join(", ")
    ))
}
