# Scalar component

This example has a scalar application entry. Build a component and execute it
with Wasmtime from the repository root:

```sh
artifact_dir=$(mktemp -d)
target/debug/mb build --component --project examples/topics/component/project.toml --output "$artifact_dir/component.wasm"
target/debug/mb exec "$artifact_dir/component.wasm"
```

The same project explicitly exports a zero-argument scalar library function
and three parameterized library outcome functions. Build the library component
and select the normalized WIT export:

```sh
target/debug/mb build --lib --component --project examples/topics/component/project.toml --output "$artifact_dir/library.wasm"
target/debug/mb exec "$artifact_dir/library.wasm" --entry library-answer
```

The manifest also exports `library-optional`, `library-result` and
`library-optional-result`. They take an owned `i32` and return `i32?`,
`i32 ! Error` and `i32 ?! Error`, respectively. The example's source tests
check `Some`, `Err` and `Ok(None)`. Build the component with the same command
above; the CLI runner only calls zero-argument exports, so a Component host
must supply arguments to exercise these three functions. The zero-argument
`library-answer` run above remains executable with `mb exec`.

It also exports `library-prefix`, which takes `borrow string` and a byte
endpoint and returns `(borrow string)? from text`. Its WIT type is
`option<string>`: the core function validates UTF-8 boundaries and the
Component adapter copies a valid view into owned canonical result storage,
released with `post-return`. Source tests cover a valid prefix and an invalid
boundary; a Component API test repeats calls on one instance.

This component slice accepts zero-argument application entries and explicitly
exported library functions with up to 16 scalar parameters and scalar or Unit
results. Library functions additionally accept primitive option and outcome
results when they take owned scalar parameters: `T?`, `T ! Error` and
`T ?! Error`, where `T` is bool, char, integer or float and the outcome error
is exactly the root `Error`. The Component API boundary test calls an export
with exactly 16 scalar parameters; the 17-parameter negative test checks that
the build rejects the signature without replacing an existing artifact.
Additional CLI boundary tests cover normalized parameter collisions, the
reserved outcome `types` name, deterministic repeated builds, and rejecting a
component outcome marker that disagrees with the exported WIT result.
Application entries may return `T?` with bool, char, integer
or float `T`, producing `Some(value)` or `None`, and may return `T ! Error` or `T ?! Error`
(equivalent to `T? ! Error`) when `T` is bool, char, integer or float, and the error
is exactly the root `Error` type. The optional form supports `Ok(Some(value))`,
`Ok(None)` and `Err(error)`. In addition, the application entry shape exactly
`(i32?)?` is exposed as WIT `option<option<s32>>`, preserving `None`,
`Some(None)` and `Some(Some(42))` in source, core Wasm and Component execution.
Executable facts are in [`enums_outcomes.mb`](../../guide/src/enums_outcomes.mb),
and parity is checked by the CLI tests. Other nested option types, aggregate
option payloads, derived errors, Unit outcome payloads, and other aggregate
signatures remain gated. The CLI console capability
can also be imported through WIT; see [the host example](../host-capability/README.md). `mb run` and `mb test` continue to use core Wasm.
Recognized compiler-generated traps retain source diagnostics; unrecognized
component traps use the generic Wasmtime diagnostic.

## Tests

```sh
cargo run -p memobits-cli -- test --project examples/topics/component/project.toml
```

```text
test result: ok. 5 passed; 0 failed; 0 filtered out
```

## Expected output

Source, core Wasm and component execution print:

```text
Result: i32(42)
```
