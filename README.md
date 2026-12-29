# Memobits

Memobits is an experimental statically typed language with ownership-based
memory safety, compiled to portable WebAssembly. The compiler is a Rust
workspace under `crates/`. The [compatibility contract](docs/compatibility.md)
describes supported source, CLI and artifact boundaries before 1.0.

## Try the installed tools

Extract a [complete tool bundle](.github/CI.md#release-bundles) into a new
directory and add that directory to PATH. Leave the SDK beside the tools.
From a fresh working directory, use the [Web starter](crates/memobits-runner/web/platform/build.md)
with Python 3.8 or later.

```sh
mb --version
mb doctor
mb init --web notebook
cd notebook
mb check
mb test
mb build --web --output ../site
mb serve ../site
```

Open the printed loopback URL, save a note, then reload it. Stop the preview
with Ctrl+C. The guest runs in a Worker. The packaged host supplies the
browser bridge. For a terminal app or a library use
[`mb init` or `mb init --lib`](crates/memobits-cli/README.md#starter-projects).
These tools remain pre-1.0. See the [Beta readiness review](docs/development/beta.md).

## Usage

See [supported platforms and installation](docs/compatibility.md#supported-targets-and-installation)
for optimized builds, the standalone runner and interpreter-only installs.

From a checkout with Rust and Cargo installed, build the CLI and run a
small program. The program adds two integers and prints `Result: Ok(i32(42))`.

```sh
cargo build --locked -p memobits-cli
target/debug/mb run --project examples/topics/numeric/project.toml
```

The default build produces a Component with sibling WIT and JSON files.
The runner selects Wasmtime for Components and Wasmi for source, tests
and Core. A light build with `--no-default-features` omits Wasmtime.

```sh
target/debug/mb build --project examples/topics/numeric/project.toml --output target/numeric.component.wasm
target/debug/mb run target/numeric.component.wasm
```

Use `--core` to run the same program on either engine.

```sh
target/debug/mb build --core --project examples/topics/numeric/project.toml --output target/numeric.wasm
target/debug/mb run target/numeric.wasm
target/debug/mb run --engine wasmtime target/numeric.wasm
```

For library exports, inspect the numeric project's `[exports]` table with
`target/debug/mb resolve --project examples/topics/numeric/project.toml --lib`.
See the [CLI reference](crates/memobits-cli/README.md) for inspection,
analysis, formatting and execution commands.

## Examples

| Goal | Where to start |
| --- | --- |
| Learn syntax and ownership | [Runnable guide](examples/guide/README.md) and [quick reference](docs/language/quick-reference.md) |
| Build and verify a CLI application | [Developer Masterclass](docs/agents/MEMOBITS_DEVELOPER_MASTERCLASS.md#3-build-the-task-list) |
| Choose a constructor, receiver or interface | [Size](examples/topics/structs/src/main.mb), [Cache](examples/apps/cache-sim/src/cache.mb) and [qualified methods](examples/guide/src/generics.mb) |
| Build an offline Web application | [Stock by aisle](docs/development/application.md) and [host capabilities](docs/development/hosts.md) |
| Build a local HTTP service or browser game | [Source libraries](examples/libraries/README.md) and [application examples](examples/README.md#host-examples) |
| Build with fixed memory | [Guarded List growth](examples/topics/fixed-list/README.md) |
| Use terminal input and output | [Text I/O](examples/apps/text-io/README.md) and [mini-games](examples/apps/mini-games/README.md) |

Run the guide's assertions with `target/debug/mb test --project examples/guide/project.toml`.
The [examples catalog](examples/README.md) lists projects, expected results
and the tests that check their output.

## Language notes

- Built-in `drop` consumes a whole named `string`, `List<T>` or `Box<T>`
  owner after its loans end. See the [ownership examples](examples/guide/src/ownership.mb).
- [Embed text and binary assets](docs/language/static-resources.md) at build time.
  The [browser and Worker host](crates/memobits-runner/web/README.md) accepts
  the same standalone Core module as the native runner for supported imports.
- Core collections include `Queue`, `IntSet`, `IntMap` and the supported
  `Map` and `Set` specializations. [Core collections](crates/memobits-core/collections.md) also
  provide `KeyIdentity`, `KeySet` and `KeyMap` for records with stable
  `u32` IDs. Use `KeyMap.read` to inspect a value during a callback and
  `KeyMap.take` to remove and return the entry. For pairwise comparison,
  implement `KeyEquality` and use `EqSet` or `EqMap`.
- [ByteView and ByteCursor](crates/memobits-core/byte-io.md) operate on fixed
  byte arrays without imports or host permissions.
- `mb run` can also run supported WebAssembly Components. For result
  shapes, including nested scalar options and supported derived errors,
  see the [Component contract](docs/language/component-model-contract.md)
  and [runnable example](examples/topics/component/README.md).

## Documentation

- [Developer Masterclass](docs/agents/MEMOBITS_DEVELOPER_MASTERCLASS.md)
- [Documentation index](docs/README.md) and [language rules](docs/language/rules.md)
- [Compiler architecture](docs/compiler/architecture.md) and [Core](docs/compiler/core.md)
- [Compiler research](docs/compiler/research.md) and [verification](docs/compiler/verification.md)
- [Portable source algorithms, JSON and outcomes](crates/memobits-core/portable/README.md)
- [Core application guide](docs/development/core.md) for streaming JSON, binary records, hash policies, Unicode, statistics and UTC
- [Build native and browser event applications](crates/memobits-runner/platform/README.md) with portable CSV and inventory logic, a SQLite backend and a WebSocket client
- [Build Web applications in Memobits](crates/memobits-runner/web/platform/README.md) with the offline notebook, [streaming and GPU examples](crates/memobits-runner/web/platform/README.md#choose-an-api) and [hardware checks](crates/memobits-runner/web/platform/hardware/README.md)
- [Interactive browser application](docs/compiler/browser-applications.md) with typed UI, graphics, network and storage operations
- [Embedded hosts](docs/compiler/embedded-hosts.md) and [Core capability review](docs/language/core-capability-review.md)
- [Roadmap and priorities](docs/roadmap.md#work-list)
- [Compiler and host performance results](docs/compiler/refactor/README.md)

## Workspace

| Crate | Role |
| --- | --- |
| [`memobits-compiler`](crates/memobits-compiler/README.md) | Shared compilation API for the CLI and language server |
| `memobits-project` | `project.toml` loading and module discovery |
| `memobits-diagnostics` | Source locations, diagnostic codes, rendering |
| `memobits-syntax` | Lexer, parser, syntax tree |
| `memobits-resolve` | Modules, imports, names, visibility |
| `memobits-analysis` | Type and control-flow analysis, lowering to IR |
| `memobits-ir` | Typed control-flow IR and validation |
| `memobits-ownership` | Move, borrow, and share checking |
| `memobits-core` | Built-in contracts, constant evaluation, numeric and text methods, collections and byte I/O |
| `memobits-wasm` | Wasm emission |
| `memobits-entry-abi` | Private metadata format for Wasm outcome entries |
| `memobits-package-abi` | Private package interface metadata for Wasm dependencies |
| `memobits-host` | Native providers, startup grants and versioned WIT host mappings |
| `memobits-runtime` | Wasmi and Wasmtime execution, import validation and engine bindings |
| `memobits-runner` | Shared artifact loader and standalone `mb-runtime run` |
| `memobits-cli` | The `mb` command |

## Development

```sh
cargo test --workspace
cargo clippy --workspace --all-targets
```

Code, diagnostics, and documentation are written in English.
See [CI configuration and validation](.github/CI.md) for the GitHub Actions policy.
