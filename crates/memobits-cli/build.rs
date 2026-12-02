fn main() {
    // Windows MSVC executables default to a smaller native main-thread stack.
    // Recursive compiler passes in debug builds need more room (as on Linux).
    // This is only the mb executable's host stack reservation, not the
    // compiled Wasm program's stack size or runtime execution limits.
    let os = std::env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    let target_env = std::env::var("CARGO_CFG_TARGET_ENV").unwrap_or_default();
    if os == "windows" && target_env == "msvc" {
        println!("cargo:rustc-link-arg-bin=mb=/STACK:8388608");
    }
    println!("cargo:rerun-if-changed=build.rs");
}
