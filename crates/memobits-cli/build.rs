fn main() {
    cache_identity();
    // Windows MSVC executables default to a smaller native main-thread stack.
    // Recursive compiler passes in debug builds need more room (as on Linux).
    // This is only the mb executable's host stack reservation, not the
    // compiled Wasm program's stack size or runtime execution limits.
    let os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let target_env = std::env::var("CARGO_CFG_TARGET_ENV").unwrap_or_default();
    if os == "windows" && target_env == "msvc" {
        println!("cargo:rustc-link-arg-bin=mb=/STACK:8388608");
    }
}

// Namespace private body snapshots by code generator inputs. Compute this
// once at build time so small projects need not read the whole CLI binary.
fn cache_identity() {
    use sha2::{Digest, Sha256};
    use std::{env, fs, path::Path, process::Command};
    fn include(hash: &mut Sha256, bytes: &[u8]) {
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(bytes);
    }
    fn visit(hash: &mut Sha256, path: &Path) {
        if path.is_dir() {
            let mut entries = fs::read_dir(path)
                .unwrap()
                .map(|e| e.unwrap().path())
                .collect::<Vec<_>>();
            entries.sort();
            for entry in entries {
                visit(hash, &entry);
            }
        } else {
            include(hash, path.to_str().unwrap().as_bytes());
            include(hash, &fs::read(path).unwrap());
        }
    }
    let mut hash = Sha256::new();
    let rustc = Command::new(env::var_os("RUSTC").unwrap())
        .arg("-vV")
        .output()
        .unwrap();
    assert!(rustc.status.success());
    include(&mut hash, &rustc.stdout);
    for key in [
        "TARGET",
        "PROFILE",
        "CARGO_FEATURE_WASMTIME",
        "CARGO_FEATURE_EDITOR_TIMINGS",
        "CARGO_CFG_TARGET_FEATURE",
        "CARGO_ENCODED_RUSTFLAGS",
    ] {
        include(&mut hash, env::var(key).unwrap_or_default().as_bytes());
    }
    let mut inputs = vec![
        "../../Cargo.lock".to_owned(),
        "../../Cargo.toml".to_owned(),
        "build.rs".to_owned(),
    ];
    for name in [
        "analysis",
        "cli",
        "compiler",
        "host",
        "package-abi",
        "project",
        "resolve",
        "runner",
        "runtime",
        "syntax",
        "wasm",
        "ir",
        "core",
        "entry-abi",
        "diagnostics",
        "ownership",
    ] {
        inputs.push(format!("../memobits-{name}/src"));
        inputs.push(format!("../memobits-{name}/Cargo.toml"));
    }
    for input in inputs {
        println!("cargo:rerun-if-changed={input}");
        visit(&mut hash, Path::new(&input));
    }
    println!("cargo:rustc-env=MB_BACKEND_ID={:x}", hash.finalize());
}
