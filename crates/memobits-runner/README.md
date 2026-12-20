# Native embedding SDK

Use `memobits-runner` to run a Memobits artifact in a Rust application.
The [standalone runner](src/main.rs) uses the same `Launch::run` path.
The interpreter is always available. The default `wasmtime` feature adds
`Engine::Wasmtime`. Neither engine needs the compiler to load a program.

## Register a callback

The [batch report](../../examples/topics/optional-console/src/main.mb)
prefers a registered reporter and falls back to the console. Build the
module and run the [embedding application](examples/embed.rs) from the
repository root.

```sh
mb build --project examples/topics/optional-console/project.toml --output target/report.wasm
cargo run --locked -p memobits-runner --example embed -- target/report.wasm
```

The application prints `Recorded [42], returned Ok(i32(0))`.

1. Declare [custom operations](../../docs/language/builtins-and-stdlib.md#custom-host-functions)
   and request the service in the guest project.
2. Create a fresh `Registry`. Use `register` for each approved name, parameter
   list, optional result type and callback. A callback accepts `&[Value]`
   and returns `Result<Option<Value>, String>`. Use `Ok(None)` for unit.
   A duplicate name fails without replacing the first callback.
3. Pass the registry to `Launch::default().with_custom(registry)`. Call
   `run` with a path, export name, engine and `RunOptions`. This checks
   artifact metadata and dependency identities before linking.
4. Both engines check actual import signatures across the graph before
   running any Wasm start function. Once granted, every imported custom
   operation must be registered with its exact signature. A partial
   registry fails even for an optional request.

## Authority and lifetime

A registry grants its entries to the entire artifact graph. Each importing
library also needs its own header requesting `custom`. The root manifest's
function declarations describe source types, not a filter on library
imports. Pass only callbacks authorized for every participating module.
An absent root request grants nothing. With an empty registry a required
request prevents startup and optional calls return permission error 1.
Neither the CLI nor `--allow all` installs application callbacks.

The callback must own its captures and implement `Send + Sync + 'static`.
Only copied numeric values cross this boundary. The argument slice lasts
for one call. An error, wrong result type or unwinding panic traps the
guest. A panic-abort build cannot recover from a panic. Guest fuel does
not limit native callback work. Bound native work separately.

`Launch::run` consumes its launch and drops its callback references on all
return paths. An explicit registry clone retains the same callback state.
See [lifetime tests](../memobits-cli/tests/custom_host.rs) and
[dependency tests](tests/standalone.rs).
