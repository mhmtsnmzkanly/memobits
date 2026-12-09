# WP-01c — Reproducible Baseline Measurements

Date: 2026-12-09
Toolchain: `rustc 1.98.1 (48a229cea 2026-09-01)`, `cargo 1.98.1 (797e8a9bc 2026-08-05)`, Linux x86_64.

## 1. Reproducible Commands

```sh
# Guide tests + source/Wasmi/Wasmtime parity
cargo run -p memobits-cli -- test --project examples/guide/project.toml
cargo run -p memobits-cli -- run --project examples/guide/project.toml
artifact_dir=$(mktemp -d)
cargo run -p memobits-cli -- build --project examples/guide/project.toml --output "$artifact_dir/guide.wasm"
cargo run -p memobits-cli -- run "$artifact_dir/guide.wasm"
cargo run -p memobits-cli -- exec "$artifact_dir/guide.wasm"

# Documented examples + stdin sample sessions + formatting check
cargo test -p memobits-cli --test examples_documented

# Workspace lint & formatting
cargo clippy --workspace --all-targets
cargo fmt --check
```

## 2. Recorded Baseline Numbers

| Metric | Value | Source |
| --- | --- | --- |
| Workspace Rust source (`crates/*/src/**/*.rs`) | 130 files, 98,096 LOC | Live `cargo metadata` + `wc -l` |
| `examples/guide` test suite | 264 passed, 0 failed | `mb test --project examples/guide/project.toml` |
| `examples/guide` runtime parity | `Result: Ok(i32(42))` (source, Wasmi, Wasmtime) | `mb run` / `mb exec` |
| `examples/guide` standalone Wasm size | 3,694 bytes (1 export) | `mb build --project examples/guide/project.toml` |
| `examples_documented` target | 4/4 passed (including `sample_session_examples_match_documented_output` for `repl` & `minisql`) | `cargo test -p memobits-cli --test examples_documented` |
| `r1_replace_swap` target (FW-04b) | 7/7 passed | `cargo test -p memobits-cli --test r1_replace_swap` |
| `memobits-ownership` crate tests | 65/65 passed (2 unit + 63 integration) | `cargo test -p memobits-ownership` |
| `memobits-ir` crate tests | 65/65 passed (7 unit + 58 integration) | `cargo test -p memobits-ir` |
| `memobits-entry-abi` crate tests | 10/10 passed | `cargo test -p memobits-entry-abi` |
| `cargo clippy --workspace --all-targets` | 0 warnings | Live workspace run |
| `cargo fmt --check` | Clean (exit 0) | Live workspace run |

## 3. Unmeasured / Deferred Metrics

- Wall-clock compile-time microbenchmarks and release-binary guest throughput benchmarks are not separatelyharnessed yet; they remain gated behind `DG-2` before Phase 5 (`WP-05a`–`05e`).
