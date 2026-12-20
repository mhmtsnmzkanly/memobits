use memobits_package_abi::artifact::Kind;
use std::{env, path::PathBuf};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let path = PathBuf::from(env::args_os().nth(1).ok_or("expected a Wasm path")?);
    let (bytes, header) = memobits_runner::load(&path, false).map_err(|e| format!("{e:?}"))?;
    let header = header.ok_or("missing Memobits header")?;
    if !bytes.starts_with(b"\0asm\x01\0\0\0")
        || header.kind != Kind::Application
        || !header.dependencies.is_empty()
        || header.entry.as_deref() != Some("main::main")
    {
        return Err("expected a standalone core Wasm application with main::main".into());
    }
    println!(
        "{}",
        serde_json::json!({
            "sha256": memobits_runner::sha256_hex(&bytes),
            "required": header.required,
            "optional": header.optional
        })
    );
    Ok(())
}
