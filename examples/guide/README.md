# Runnable language guide

The guide walks through the executable language with small checked examples,
split into topic modules under [`src/`](src): `numbers`, `text`, `tuples`,
`aggregates`, `ownership`, `collections`, `core_collections`, [collection algorithms](src/collection_algorithms.mb), `enums_outcomes`, `generics`,
`functions`, [byte I/O](src/byte_io_examples.mb), [host services](src/host_services.mb) and `operators`. Each topic documents its feature in comments and
checks it with `test fn` items that use `assert`. [`src/main.mb`](src/main.mb) holds `main`, a
small program that combines a few guide features and returns `Ok(42)`. The
guide is the reference for current syntax, together with the accepted rules in
[language rules](../../docs/language/rules.md).

The [byte examples](src/byte_io_examples.mb) read [title.txt](assets/title.txt)
as both UTF-8 and raw bytes. Keep the assets directory alongside the manifest.
See the [portable host examples](../../docs/compiler/embedded-hosts.md) for
the same compiled artifact running in a browser and Worker.

The guide uses `try_push_str` in [text](src/text.mb). For source packages
outside this standalone project, see [Cargo index](../apps/cargo-index/README.md)
for binary data, Unicode and error chaining, [Stream report](../apps/stream-report/README.md)
for incremental JSON, UTC and statistics, and the [Core walkthrough](../../docs/development/core.md)
for setup, further operations and memory limits. [Navigation](../../benchmarks/development/numerics/navigation/src/main.mb)
uses eight [portable math functions](../../docs/development/numerics.md#elementary-functions)
with a single fixed heap page.

For timers, streamed CSV and HTTP plus storage on the same Core binary, see
[the native and browser event guide](../../crates/memobits-runner/platform/README.md).
Its separate integration tests require the platform SDK and loopback services.

For browser UI, storage, graphics and events, follow the [Web platform notebook](../../crates/memobits-runner/web/platform/README.md). For large transfers and graphics see the [stream guest](../../crates/memobits-runner/web/platform/stream-example/src/main.mb) and [GPU guest](../../crates/memobits-runner/web/platform/gpu-example/src/main.mb). The generated host supplies the browser callbacks that are unavailable to native guide tests.

See [ownership](src/ownership.mb) for a dispatch queue combining fixed indices,
Lists, Boxes and tuples, including named loans and early exits. The
[tuple examples](src/tuples.mb) read nested owned fields by ordinal.

Follow [aggregates](src/aggregates.mb) for constructors and record updates,
[enums and outcomes](src/enums_outcomes.mb) for conditional and repeated
bindings, fallback patterns and lazy `??=`, and [generics](src/generics.mb)
for qualified interface implementations. The [Masterclass](../../docs/agents/MEMOBITS_DEVELOPER_MASTERCLASS.md#choosing-an-extension)
explains when to use each receiver.

From the repository root, run the source and build the standalone artifact in
a temporary directory:

```sh
cargo run -p memobits-cli -- run --project examples/guide/project.toml
artifact_dir=$(mktemp -d)
cargo run -p memobits-cli -- build --core --project examples/guide/project.toml --output "$artifact_dir/guide.wasm"
cargo run -p memobits-cli -- run "$artifact_dir/guide.wasm"
cargo run -p memobits-cli -- run --engine wasmtime "$artifact_dir/guide.wasm"
cargo run -p memobits-cli -- build --project examples/guide/project.toml --output "$artifact_dir/guide-component.wasm"
cargo run -p memobits-cli -- run "$artifact_dir/guide-component.wasm"
```

## Handling collection allocation failures

The [collection examples](src/collections.mb) use List storage. Call
`try_reserve(n)` to request room for `n` more elements. If the request fails,
the collection keeps its contents. The examples use different return values
to distinguish a refused allocation from an ordinary operation.

| Method | Success | Allocation refused |
| --- | --- | --- |
| `Queue.try_enqueue(value)` | `None` | `Some(value)` |
| `IntSet.try_insert(key)` | `Some(true)` for a new key, `Some(false)` for a duplicate | `None` |
| `IntMap.try_put(key, value)` | `None` for insertion or replacement | `Some(value)` |

The set and map scan integer keys linearly. The map accepts owned values
such as strings. Only `IntMap<i32>` exposes the copying `get_or` helper. Replacing an existing map entry
needs no additional slot. The queue removes the first element and shifts
the remaining elements. Core implements [collections](../../crates/memobits-core/collections.md)
and [byte I/O](../../crates/memobits-core/byte-io.md) in Rust. The guide has no package
dependencies. The [packet key example](src/core_collections.mb) combines a
big-endian cursor and a custom key set. The `core_packet_keys_need_no_imports` test
checks that path.
For complete examples see [HTTP status counts](../apps/log-analyzer/src/main.mb),
[big-endian hashing](../cryptography/libraries/hashing/src/sha.mb) and the [FIFO path oracle](../apps/astar/src/grid.mb).
For a one-page pool, see the [fixed List project](../topics/fixed-list/README.md).

In [functions](src/functions.mb), `save_call_and_compound_target_before_request`
checks eager evaluation and stale replies. In [generics](src/generics.mb),
`callback_input_from_expected_result` infers an anonymous function input
from the expected type of the surrounding call.

## Source-level tests

A top-level `test fn name() { ... }` is a test: no parameters, no result, never
`pub`, and checked like an ordinary function in its module (so it can call that
module's private items). Tests are excluded from the application artifact.
`assert(condition)` takes a `bool` and traps with `assertion failed` and its
source location when the condition is false; it works in ordinary code too, and
a function, import or value named `assert` takes precedence. Each guide fact is
a separate `assert`, so a failure points at the specific line, for example
`test text::text_concat ... FAILED` with the failing `assert` highlighted.

## Running the guide's tests

```sh
cargo run -p memobits-cli -- test --project examples/guide/project.toml
```

The report lists every test as `test <module>::<name> ... ok` and ends with the
summary line below (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 441 passed; 0 failed; 0 filtered out
```

`mb test` runs each test in a fresh instance and exits 1 if any fails. Add a
substring filter to select tests by qualified name (`... test --project
examples/guide/project.toml text::`). `mb build --tests --project examples/guide/project.toml --output guide-tests.wasm` writes the test artifact and `mb test guide-tests.wasm` runs
it with the same report. `mb check` type-checks every module and every test;
`mb build` and `mb run` ignore tests.

## Expected output

Source, standalone core Wasm, and explicit Wasmtime runs print exactly the following on stdout, with empty stderr. `crates/memobits-cli/tests/examples_documented.rs` checks the source and standalone core Wasm runs (via Wasmi) together with the test summary above, while explicit Wasmtime parity is checked by `.github/scripts/cli-smoke.sh` and `.github/scripts/example-ci.py`. For reproducible multi-package dependency builds, use `mb lock` and `--locked` (see [binary-package](../apps/binary-package/README.md)).

```text
Result: Ok(i32(42))
```

For the currently supported component setup and its limits, see the
[component example](../topics/component/README.md). Application entries support
primitive `T?`, scalar options through thirty-two levels, and `T ! Error` /
`T ?! Error` with bool, char, integer or float success payloads, Unit success,
and supported root or derived errors. Library exports support scalar options
and outcomes with owned scalar parameters, plus the borrowed String result
shapes documented by the Component Model contract. Direct WIT strings, nested
lists through sixteen levels, supported records, enums, and fixed arrays use
canonical adapters with guest-owned copies and cleanup. Other aggregate shapes,
deeper nested lists, unsupported enum payloads, and unsupported derived-error
fields remain gated. The runners call zero-argument exports. `mb run`
also invokes supported Components.

## Editor support

Configure an LSP client to launch `mb lsp` over stdio and use the project
directory as its workspace root. The server supports diagnostics, navigation,
completion, formatting, references, rename and full semantic tokens.
For supported bindings and limits on workspace edits, see the
[LSP contract](../../docs/language/lsp.md).
