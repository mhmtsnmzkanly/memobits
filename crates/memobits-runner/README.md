# Native embedding SDK

Run persistent event applications with the [native platform host](../../docs/agents/native-platform-host.md).

Use the [Web platform](web/platform/README.md) to build a browser application from Memobits sources and a declarative policy.

See the [embedded host contract](../../docs/compiler/embedded-hosts.md) for shared capability boundaries and browser verification.

Use `memobits-runner` to run a Memobits artifact in a Rust application.
The [standalone runner](src/main.rs) shares the startup path of `Launch::run`.
The interpreter is always available. The default `wasmtime` feature adds
`Engine::Wasmtime`. Neither engine needs the compiler to load a program.

Use `mb-runtime run FILE.wasm --display-unsigned` for known unsigned i32
or i64 carriers. The [CLI display rules](../memobits-cli/README.md#unsigned-artifact-display)
apply to both tools. Use the default display for signed results.

## Detached trap locations

Use `mb-runtime run FILE.wasm --debug-file PATH` to restore source locations
from a matching split build. Without that option the runner reads no debug
file. Rust callers can use `load_with_debug` or `Launch::run_with_debug`.
The runner checks the published artifact locator first, restores locations in
memory, then links external dependencies. It leaves the files on disk alone.

[`debug_file::split`](src/debug_file.rs) returns stripped Wasm and a versioned
binary file. Core builds detach only the root trap table. Bundled package
bytes are opaque and may still contain source text. Component builds detach
tables from embedded Core modules in parser order, up to 32 Component levels.
Each module gets a little-endian u32 byte length and a canonical
`memobits.traps` payload, with zero length for an absent table. The file
begins with `MBDEBUG`, version byte 1 and the stripped Wasm SHA-256 digest.
A final SHA-256 covers all preceding bytes, including empty records.
These checks detect mismatches and corruption. They do not authenticate the
publisher. Keep debug files private because they contain source lines.

The runner requires a regular debug file of at most 16 MiB, at most 262,144
locations per table and caret columns and widths up to 65,536 Unicode scalars.
It rejects control characters in decoded file names and line text.

## Register a callback

The [batch report](../../examples/topics/optional-console/src/main.mb)
prefers a registered reporter and falls back to the console. Build the
module and run the [embedding application](examples/embed.rs) from the
repository root.

```sh
mb build --core --project examples/topics/optional-console/project.toml --output target/report.wasm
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

## Event applications

For a persistent Core session use
`mb-runtime platform FILE.wasm --policy POLICY.json`. The
[SDK and application suite](platform/README.md) show how to share request
and completion logic with a browser. The runner owns the event queue,
directory grants, network endpoints, command allowlist and database.
The following HTTP adapters describe the separate `Launch` API.

## HTTP adapters

Use `http::Destinations::default()`, then call
`grant(7, "https://service.example/report")` and `bind(transport)`.
Install the resulting provider with `Launch::with_http`. Each execution
gets fresh handles and quotas. Modules in that execution share the
session when their headers request `http`. See the
[complete integration test](../memobits-cli/tests/http_host.rs).

A destination is an exact UTF-8 string up to 2048 bytes, with a lowercase
ASCII DNS name and a simple absolute path. Paths accept ASCII letters,
digits, slashes, dots, underscores, hyphens and tildes. Dot segments,
explicit ports, credentials, queries and fragments are rejected.
The guest cannot supply a URL, headers or a request body.

The SDK supplies the [state machine](../memobits-host/src/http.rs).
The embedder supplies the trusted connection adapter. Its `start` method
must return immediately and perform one anonymous GET. It must enforce
certificate, hostname and destination-address policy for each connection,
disable redirects, cookies, ambient credentials and retries, and enforce
the supplied absolute deadline even when the guest stops polling.
Enforce [byte limits](../../docs/language/builtins-and-stdlib.md#scoped-http)
while reading headers and decoding data, before allocating large buffers.

An `Exchange` returns `Pending`, one final `Headers` event, zero or more
`Data` chunks and `Complete`, or `Failed` on error. Polling must never
block. Dropping an exchange must cancel outstanding work and release
resources, including on a guest trap. The provider checks event order,
sizes, status, deadline and UTF-8 before exposing the body.

The test transport is in memory. It opens no sockets. A separate
[router fixture](../memobits-cli/tests/fixtures/http_router/src/router.mb)
exercises framing, authorization middleware and response codes without
granting server access.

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

## Browser experiment

The [frame probe](web/README.md) compares native and browser startup grants
for a bounded core Wasm guest. Run it separately from the native SDK tests.

## Host conformance

Run the provider and engine tests together from the repository root.

```sh
cargo test --locked -p memobits-cli -p memobits-runtime -p memobits-host -p memobits-runner --lib --test standalone --test custom_host --test file_grants --test host_capability_cli --test host_selection --test host_text_io_cli --test http_host --test process_inputs --test sample_grants --test wit_hosts --no-fail-fast
```

The [raw import matrix](tests/standalone.rs) distinguishes absent services
from optional denials for all ten native services. Each denied query must
stay false across calls. Direct calls must trap before accessing memory or
performing I/O. The [component matrix](../memobits-runtime/src/component_hosts.rs)
checks every member in the WIT registry. Registered numeric callbacks use the same signature checks on both formats.

| Provider | Additional checks |
| --- | --- |
| Console | [EOF, invalid and truncated UTF-8, repeated and bounded reads](../memobits-cli/tests/host_text_io_cli.rs) |
| Arguments and environment | [Empty values, missing keys, independent grants and encoding failures](../memobits-cli/tests/process_inputs.rs) |
| Named input and output files | [Quotas, malformed text and repeated creation](../memobits-cli/tests/file_grants.rs) |
| Wall, monotonic and random | [Independent startup decisions](../memobits-cli/tests/sample_grants.rs) and scripted exhaustion in the raw matrix |
| Custom functions | [Signature checks, optional denial and callback lifetime](../memobits-cli/tests/custom_host.rs) |
| HTTP | [Malformed replies, deadlines, quotas, repeated body reads and cancellation](../memobits-host/src/http/tests.rs) with a scripted transport |

The [browser suite](web/README.md) covers a smaller set of imports.
Run it separately with installed browsers. It includes the instrument,
a missing required grant, unavailable optional callbacks and repeated steps.

## Working directory input

`--allow-cwd WORKDIR` snapshots the runner's current directory under
the guest environment key `WORKDIR` when the program requests `env`.
The alias must be a portable variable name and cannot duplicate an
`--allow-env` name. A launch accepts one directory alias. The path must
be UTF-8 and at most 32768 bytes. This grant does not change the process
directory or authorize filesystem operations. `--allow all` does not
grant directory access.
