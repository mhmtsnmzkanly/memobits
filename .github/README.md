# GitHub Actions CI

`.github/workflows/ci.yml` validates the Cargo workspace and the `mb` CLI on
GitHub-hosted Linux x64, Windows x64, and macOS ARM64 runners. The OS and Rust
target pairs live in one matrix; add future platform targets there.

Each job checks formatting, workspace compilation, Clippy, and workspace tests.
It also builds and tests `memobits-cli` with its default `wasmtime` feature and
again with default features disabled, then runs the guide project through the
release CLI. Cargo cache entries are partitioned by Rust target and lockfile.

CI uses stable Rust because the workspace does not declare a minimum Rust
version or toolchain file. `actions/checkout` does not retain its token after
checkout, and the workflow has read-only repository content permission.
