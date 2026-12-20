# CLI host capability

This project requests console access in `[host.cli]` and imports
`use host::cli::io::write_i32;` in its entry module. The compiler checks
the signature before lowering. Compare the [optional grant](../optional-console/README.md)
when a missing console should allow execution to continue.

From the workspace root, run the source, build it, then run the artifact with
the same profile:

```sh
target/debug/mb run --project examples/topics/host-capability/project.toml --allow console
target/debug/mb build --core --project examples/topics/host-capability/project.toml --output target/host-capability.wasm
target/debug/mb run target/host-capability.wasm --allow console
target/debug/mb run --engine wasmtime target/host-capability.wasm --allow console
artifact_dir=$(mktemp -d)
target/debug/mb build --project examples/topics/host-capability/project.toml --output "$artifact_dir/host-component.wasm"
target/debug/mb run "$artifact_dir/host-component.wasm" --allow console
```

Each run calls `write_i32` and returns a bare `i32`. In a Component the
entry imports `write-i32(s32)` and `flush(u32)` from
`memobits:host/console@1.0.0`. Both share the startup grant.
Without `--allow console`, the missing required permission prevents startup.

## Tests

The test checks the startup grant and the entry point's return value.

```sh
cargo run -p memobits-cli -- test --project examples/topics/host-capability/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 1 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
Host i32: 42
Result: i32(7)
```
