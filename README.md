# Memobits

Memobits is an experimental statically typed language with ownership-based
memory safety, compiled to portable WebAssembly. The compiler is a Rust
workspace under `crates/`. It is developed incrementally: the executable
subset is small and the output ABI is not stable.

## Workspace

| Crate | Role |
| --- | --- |
| `memobits-project` | `project.toml` loading and module discovery |
| `memobits-diagnostics` | Source locations, diagnostic codes, rendering |
| `memobits-syntax` | Lexer, parser, syntax tree |
| `memobits-resolve` | Modules, imports, names, visibility |
| `memobits-analysis` | Type and control-flow analysis, lowering to IR |
| `memobits-ir` | Typed control-flow IR and validation |
| `memobits-ownership` | Move, borrow, and share checking |
| `memobits-core` | Integer and String methods, built-in contracts, constant evaluation and Wasm helpers for numbers, strings and lists |
| `memobits-wasm` | Wasm emission |
| `memobits-entry-abi` | Private metadata format for Wasm outcome entries |
| `memobits-runtime` | Wasm execution host |
| `memobits-cli` | The `mb` command |

## Usage

```sh
cargo run -p memobits-cli -- run --project examples/topics/numeric/project.toml
cargo run -p memobits-cli -- build --project examples/topics/numeric/project.toml
cargo run -p memobits-cli -- run examples/topics/numeric/target/memobits/app.wasm
```

Source and artifact execution use the same Wasm runtime. Standalone scalar
artifacts display raw Wasm numeric types. Application entries support primitive
options nested through 32 levels and `T ! E` / `T ?! E` results with primitive
success payloads, Unit success, and supported root or derived errors. The
private entry adapter preserves these result variants. Function-local
`(borrow T)?` supports explicit construction, local moves and consuming
matches. See the [outcome implementation notes](docs/compiler/features/outcome-implementation.md)
and [Component Model contract](docs/language/component-model-contract.md) for
the broader experimental boundary.

Inspection commands:

```sh
cargo run -p memobits-cli -- project --project examples/topics/numeric/project.toml
cargo run -p memobits-cli -- syntax examples/topics/numeric/src/main.mb
cargo run -p memobits-cli -- analyze examples/analysis/numeric.mb
cargo run -p memobits-cli -- resolve --project examples/topics/numeric/project.toml [--lib]
```

See `crates/memobits-cli/README.md` for all commands.

## Development

```sh
cargo test --workspace
cargo clippy --workspace --all-targets
```

Code, diagnostics, and documentation are written in English.
See [CI configuration and validation](.github/CI.md) for the GitHub Actions policy.

## Documentation

Start at the [documentation index](docs/README.md); it groups the documents by
audience.

- **Using the language:** [language rules](docs/language/rules.md),
  [feature inventory](docs/language/feature-inventory.md), the runnable
  [guide](examples/guide/README.md) and the [CLI reference](crates/memobits-cli/README.md).
- **Working on the compiler (`crates/`):** [architecture and developer guide](docs/compiler/architecture.md),
  [modernization plan](docs/compiler/architecture-modernization/README.md) and the
  per-feature implementation notes in `docs/compiler/features/`.
- **Status and next steps:** [roadmap](docs/roadmap.md), including remaining work and priorities.
- **Planned work and ideas under research:** [roadmap work list](docs/roadmap.md#work-list).

## Examples

Examples live under `examples/`: the runnable [guide](examples/guide/README.md),
small [topics](examples/topics), larger [apps](examples/apps) and single-file
[analysis](examples/analysis) inputs. Each project README has an "Expected
output" section; `crates/memobits-cli/tests/examples_documented.rs` runs every
project from source and as standalone Wasm and compares the output to it. See
[examples/README.md](examples/README.md) for the layout and verification.

| Example | Topic | Command | Expected output |
|---|---|---|---|
| [guide](examples/guide/README.md) | Whole language, one module per topic | `cargo run -p memobits-cli -- run --project examples/guide/project.toml` | `Result: Ok(i32(42))` |
| [basics](examples/topics/basics/README.md) | Arithmetic, loops and `string` basics as modules of one project | `cargo run -p memobits-cli -- run --project examples/topics/basics/project.toml` | `Result: Ok(i32(462))` |
| [arrays](examples/topics/arrays/README.md) | Fixed arrays: locals, calls, results, nested arrays | `cargo run -p memobits-cli -- run --project examples/topics/arrays/project.toml` | `Result: Ok(i32(493))` |
| [fixed-list](examples/topics/fixed-list/README.md) | 100 guarded pushes in fixed memory | `cargo run -p memobits-cli -- run --project examples/topics/fixed-list/project.toml` | `Result: i32(100)` |
| [core-only](examples/topics/core-only/README.md) | `[build] alloc = false`, literals, arrays, `match`, and core string operations | `cargo run -p memobits-cli -- run --project examples/topics/core-only/project.toml` | `Result: Ok(i32(57911))` |
| [component](examples/topics/component/README.md) | Import-free scalar WebAssembly Component | `cargo run -p memobits-cli -- run --project examples/topics/component/project.toml` | `Result: i32(42)` |
| [enums](examples/topics/enums/README.md) | Variants, `match`, exhaustiveness, aliases, state machine | `cargo run -p memobits-cli -- run --project examples/topics/enums/project.toml` | `Result: Ok(i32(1094300))` |
| [generics-operators](examples/topics/generics-operators/README.md) | `core::ops` Add/Sub/PartialEq on a `Vec2`, multi-bound and higher-order generic functions | `cargo run -p memobits-cli -- run --project examples/topics/generics-operators/project.toml` | `Result: Ok(i32(41))` |
| [host-capability](examples/topics/host-capability/README.md) | CLI host import declared in the manifest, bound with `extern fn` | `cargo run -p memobits-cli -- run --project examples/topics/host-capability/project.toml` | `Host i32: 42` and `Result: i32(7)` |
| [module-imports](examples/topics/module-imports/README.md) | Direct module imports and extension activation | `cargo run -p memobits-cli -- run --project examples/topics/module-imports/project.toml` | `Result: Ok(i32(42))` |
| [numeric](examples/topics/numeric/README.md) | Minimal project with a library `[export]` | `cargo run -p memobits-cli -- run --project examples/topics/numeric/project.toml` | `Result: Ok(i32(42))` |
| [structs](examples/topics/structs/README.md) | Constructors, `share`/`borrow` parameters, nesting, disjoint loans | `cargo run -p memobits-cli -- run --project examples/topics/structs/project.toml` | `Result: Ok(i32(63))` |
| [astar](examples/apps/astar/README.md) | Fixed-grid A* search with an unreachable-goal case | `cargo run -p memobits-cli -- run --project examples/apps/astar/project.toml` | `Result: Ok(i32(12))` |
| [csv](examples/apps/csv/README.md) | CSV field scanning with UTF-8 byte spans | `cargo run -p memobits-cli -- run --project examples/apps/csv/project.toml` | `Result: Ok(i32(4))` |
| [enf-lexer](examples/apps/enf-lexer/README.md) | Bounded ENF byte lexer fixture | `cargo run -p memobits-cli -- run --project examples/apps/enf-lexer/project.toml` | `Result: Ok(i32(0))` |
| [hashing](examples/apps/hashing/README.md) | FNV-1a, DJB2 and Adler-32 over `array<u8, N>` | `cargo run -p memobits-cli -- run --project examples/apps/hashing/project.toml` | `Result: Ok(u32(1774777415))` |
| [regex](examples/apps/regex/README.md) | Bounded ASCII regex compiler with whole-input matching and substring search | `cargo run -p memobits-cli -- run --project examples/apps/regex/project.toml` | `Result: Ok(i32(0))` |
| [tree](examples/apps/tree/README.md) | Binary search tree through `Box<T>` | `cargo run -p memobits-cli -- run --project examples/apps/tree/project.toml` | `Result: i32(3235)` |
| [utf8-validator](examples/apps/utf8-validator/README.md) | Unicode scalar validation with byte offsets | `cargo run -p memobits-cli -- run --project examples/apps/utf8-validator/project.toml` | `Result: Ok(i32(0))` |

Build and run a standalone artifact, for example the guide:

```sh
cargo run -p memobits-cli -- build --project examples/guide/project.toml
cargo run -p memobits-cli -- run examples/guide/target/memobits/app.wasm
```

The default CLI also runs a built core Wasm artifact with Wasmtime:

```sh
cargo run -p memobits-cli -- exec examples/guide/target/memobits/app.wasm
```

`mb run` and `mb test` use Wasmi. `mb exec` accepts core Wasm artifacts,
scalar/Unit components and application components returning primitive `T?`,
exactly `(i32?)?`, `T ! Error` or `T ?! Error` (equivalently, `T? ! Error`) for bool, char,
integer or float `T`; result forms require the exact root `Error` type. It accepts
`--entry`, `--project`, and the same fuel options as artifact `run`. Build the
CLI with `--no-default-features` to omit Wasmtime and `mb exec`. Component
building and its current limits are demonstrated by the [component example](examples/topics/component/README.md).

## Language notes

- Double-quoted `string` literals support escapes. Backtick literals preserve
  multiline text, and `next_scalar` and `slice` use UTF-8 byte offsets.
  See the [text guide](examples/guide/src/text.mb) and the
  [UTF-8 text reference](docs/compiler/features/utf8-text-slice.md).
- The guide's [collections module](examples/guide/src/collections.mb) demonstrates `contains(value) -> bool` and
  `index_of(value) -> u32?` on fixed arrays of numbers or `bool`
  (including `array<u8, N>`) and on `List<u8>` and `List<u32>`.
  It also demonstrates `loop value in items` over those fixed arrays and Lists.
  [Fixed array iteration](docs/compiler/features/fixed-array-implementation.md#fixed-array-iteration)
  · [List iteration](docs/compiler/features/list-slice.md#list-iteration)
  · [Runnable language guide](examples/guide/src/collections.mb)
- List-backed `Queue`, `IntSet`, `IntMap`, and the concrete integer/text
  `Map` and `Set` variants are available from embedded Core source. Custom
  struct keys use the explicit collections package's `KeyIdentity` projection
  with `KeySet` or `KeyMap`; identity is
  the stable `u32` returned by `key_id`, not general equality or hashing.
  `KeyMap.take` removes an entry while returning it; a non-removing value read
  is still under design. See the [collections package](libraries/collections/README.md)
  and [current handoff](docs/compiler/architecture-modernization/core-and-collections.md#next-steps).
- `drop(value)` consumes a whole named owned `string`, `List<u8>`, or
  `List<u32>` local or parameter and releases any heap storage it owns.
  Any live borrow or share prevents the drop. The binding is unavailable on
  every path that drops it until it is assigned again, if mutable.
  An in-scope function, import, or value named `drop` takes precedence over the
  built-in. [Runnable example](examples/guide/src/ownership.mb)
