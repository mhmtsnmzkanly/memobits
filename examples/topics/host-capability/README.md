# CLI host capability

This project requests console access in `[host.cli]` and declares
`extern fn write_i32(value: i32);` in its entry module. The compiler checks
the signature before lowering. Compare the [optional grant](../optional-console/README.md)
when a missing console should allow execution to continue.

From the workspace root, run the source, build it, then run the artifact with
the same profile:

```sh
target/debug/mb run --project examples/topics/host-capability/project.toml --allow console
target/debug/mb build --project examples/topics/host-capability/project.toml --output target/host-capability.wasm
target/debug/mb run target/host-capability.wasm --allow console
target/debug/mb exec target/host-capability.wasm --allow console
artifact_dir=$(mktemp -d)
target/debug/mb build --component --project examples/topics/host-capability/project.toml --output "$artifact_dir/host-component.wasm"
target/debug/mb exec "$artifact_dir/host-component.wasm" --allow console
```

Each invocation calls the typed host import, prints `Host i32: 42`, and reports
`Result: i32(7)`. This project is exempt from the `i32 ! Error` convention
used by the other examples: `main` returns a bare `i32` because the H1 host
capability acceptance evidence pins that exact `Result: i32(7)` output. The current source declaration supports this one owned `i32`
argument and unit result. The component imports the WIT interface `memobits:console/console`, whose
`write-i32` takes `s32` and returns no value. The CLI profile rejects undeclared,
unknown, or signature-mismatched imports before guest code starts. Both the source run and the artifact run (with `--allow console`) print the output below. Other hosts, reference
parameters, and source-level multi-module host declarations are not supported.

## Tests

This project has no `test fn` items: its only function is the host-import call, which needs the explicit console grant. `mb test` still compiles the project and reports zero tests.

```sh
cargo run -p memobits-cli -- test --project examples/topics/host-capability/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 0 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
Host i32: 42
Result: i32(7)
```
