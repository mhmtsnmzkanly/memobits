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

This example covers zero-argument application entries and explicitly exported
library functions with up to 16 flattened canonical parameters. Library
functions support scalar and Unit results, primitive options and outcomes
with owned scalar parameters, and selected borrowed String Option results.
Application options may nest through 32 levels. The example uses root `Error`;
the Component contract also documents supported derived errors, direct String,
List, record, enum and array shapes. The Component API boundary test calls an
export with exactly 16 flattened canonical parameters; the 17-parameter negative test checks
that the build rejects the signature without replacing an existing artifact.
Additional tests cover normalized name collisions, the reserved outcome
`types` name, deterministic repeated builds, and rejecting a component outcome
marker that disagrees with the exported WIT result.
The example's application entry returns `i32`; its library examples cover
primitive options, root-Error outcomes, and a borrowed String Option result.
The broader supported application and library forms are listed in the
[Component Model contract](../../../docs/language/component-model-contract.md).
`mb run` and `mb test` continue to use core Wasm.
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
