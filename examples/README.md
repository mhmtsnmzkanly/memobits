# Examples

Most examples have a `project.toml` and a README with the exact expected
stdout. The `analysis/` inputs are single files. The binary-package example
combines a library and an application.

## Layout

```text
examples/
  guide/      the runnable language guide, one project split into topic modules
  topics/     small projects that each teach one area
  apps/       larger programs built from several features
  libraries/  shared HTTP, game and image source packages
  services/   local HTTP and SQLite services
  games/      browser games and replay fixtures
  data/       streaming import and image conversion
  cryptography/  algorithm libraries, CLI consumers and measurement drivers
  analysis/   single-file inputs for the analyze and ownership commands
```

## Run a first example

From the repository root, use a default CLI build. The [numeric project](topics/numeric/README.md)
needs no host permissions. Both runs print `Result: Ok(i32(42))` and the test command reports
two passing tests.

```sh
cargo build --locked -p memobits-cli --bin mb
project=examples/topics/numeric/project.toml
target/debug/mb test --project "$project"
target/debug/mb run --project "$project"
target/debug/mb build --core --project "$project"
target/debug/mb run examples/topics/numeric/target/cli/numeric-demo.wasm
```

For console programs, use the permissions and input in the project's README.
The [binary package](apps/binary-package/README.md) needs a library build and lock
before the application can run.

## Run the same Core bytes across hosts

The [host verification guide](../docs/compiler/embedded-hosts.md) runs the
[packet](apps/batch-summary/README.md), [JSON](apps/embedded-config/README.md)
and [image](apps/embedded-image/README.md) projects on native engines,
Chromium and a Worker. It also checks denial for a native-only capability.
Keep each assets directory beside its project manifest.

## Host examples

The services and games use the [shared source libraries](libraries/README.md).
Run commands from the repository root with a matching `mb`, `mb-runtime` and
Web SDK. Use fresh output paths and a private scratch directory for policies
and databases. The examples are local demonstrations and have no production
deployment configuration.

### HTTP consumers

| Application | Start here |
| --- | --- |
| [Depot](services/offline-stock/README.md) | Offline reservations, replay, conflict review and SQLite migration with rollback |
| [Stock service](services/stock-service/README.md) | REST inventory, validation, SQL transactions and binary export |
| [Relay board](services/board/README.md) | HTML/CSS task board, bounded server-sent events and reconnect |
| [Fieldnotes event catalog](services/catalog/README.md) | Server-rendered calendar with filtering, editing and protected forms |

These examples require SQLite and a trusted native policy granting loopback
network access, storage and timers. Their examples create a private policy
and database. Authentication and TLS are outside these demonstrations.

### Data and images

The [PNG converter](data/png-tool/README.md) and its dedicated Worker use
the same [Memobits source library](libraries/png/README.md). They accept
bounded non-interlaced RGBA8 images with IHDR, IDAT and IEND only.
The encoder writes stored blocks. The decoder also accepts fixed and
dynamic Huffman blocks.

[Streaming import](data/import-stream/README.md) reads bounded CSV, JSON or binary
input and checks a portable parser across native and browser hosts. Its optional
transport submits only an aggregate to an explicitly selected loopback service.

### Web game consumers

| Application | Start here |
| --- | --- |
| [Marigold Market](games/mini-market/README.md) | Isometric delivery game |
| [Sunpear Orchard](games/garden/README.md) | Perspective scene with jumping |
| [Colony](games/colony/README.md) | Advanced game and victory replay |
| [Playhouse Test Range](games/game-lab/README.md) | Small technical fixture |

Build a fresh site with the matching SDK using the game builder. Serve the
generated directory on loopback and use the application README for controls
and browser tests. Browser storage is scoped to the origin and may be cleared
by the browser. WebGL availability depends on the browser and graphics setup.

## Start here

A suggested reading path, from the language itself to larger programs:

1. [guide](guide/README.md): language features organized by topic,
   checked by `test fn`.
2. [structs](topics/structs/README.md): owners, `borrow` and `share`
   parameters, disjoint loans.
3. [args](apps/args/README.md): parsing with `List<string>`, payload-free
   enums and a derived `Error` that carries its token.
4. [log-analyzer](apps/log-analyzer/README.md): a `grep / sort / uniq -c`
   pipeline over owned strings.
5. [btree-tx](apps/btree-tx/README.md): a B+Tree owner with methods and an
   undo-log transaction manager.
6. [heat-wave](apps/heat-wave/README.md): numeric solvers, closures and a
   `Box<T>?` history chain.
7. [mini-games](apps/mini-games/README.md): unified CLI application hosting
   all 13 interactive console games behind a central menu.

## Read the language features in context

| Question | Example |
| --- | --- |
| Which fields move into a record? | [Job scheduling](apps/generic-scheduler/src/main.mb) moves a job into a finish event. Shorthand fields use the local of the same name. |
| When does scanning stop? | [Status extraction](apps/log-analyzer/src/log.mb) repeats while a byte exists. [Filtering](apps/log-analyzer/src/pipeline.mb) exits early when either delimiter is missing. |
| How do I check a board edge? | [Connect Four](apps/mini-games/src/games/connect4/board.mb) uses half-open ranges for rows and columns. |
| Where do angle constants come from? | [Robot math](apps/pid-robot/src/math.mb) wraps radians with `f64::PI` and `f64::TAU`. |
| When is an index safe to use after a search? | The [Masterclass task list](../docs/agents/MEMOBITS_DEVELOPER_MASTERCLASS.md#why-return-an-index) separates the read from the write. |

## Catalog

Run a topic or application from the repository root by passing its manifest.
For example, to run the command-line argument parser, use

```sh
cargo run -p memobits-cli -- run --project examples/apps/args/project.toml --allow console
```

The [guide](guide/README.md) uses `examples/guide/project.toml`. The
[binary-package example](apps/binary-package/README.md) needs its codec
built before you run the app.

Interactive examples read standard input. The results below use empty input
(`< /dev/null`). See each README for sample input or a session.

### Language topics

| Example | What it shows | Result line |
|---|---|---|
| [guide](guide/README.md) | Whole language, one module per topic | `Result: Ok(i32(42))` |
| [basics](topics/basics/README.md) | Arithmetic, reverse traversal, named thresholds and strings | `Result: Ok(i32(462))` |
| [arrays](topics/arrays/README.md) | Fixed arrays, nested rows and calibration with a closure | `Result: Ok(i32(493))` |
| [fixed-list](topics/fixed-list/README.md) | Guarded pushes and IntSet deduplication in a fixed pool | `Result: i32(100)` |
| [core-only](topics/core-only/README.md) | `[host.cli] allocator = "fixed"`: a program with no allocator or heap (arrays, literals, `match`) | `Result: Ok(i32(57911))` |
| [component](topics/component/README.md) | Import-free scalar WebAssembly Component | `Result: i32(42)` |
| [enums](topics/enums/README.md) | Variants, `match` and round-robin job scheduling with Queue | `Result: Ok(i32(1094300))` |
| [generics-operators](topics/generics-operators/README.md) | `core::ops` Add/Sub/PartialEq on a `Vec2`, multi-bound and higher-order generic functions | `Result: Ok(i32(41))` |
| [optional-console](topics/optional-console/README.md) | Report a count through an embedded callback or the console | `Result: Ok(i32(1))` without a grant, `Result: Ok(i32(0))` with `--allow console` |
| [host-capability](topics/host-capability/README.md) | Required console permission and a direct function import | `Host i32: 42` and `Result: i32(7)` |
| [module-imports](topics/module-imports/README.md) | Direct module imports and extension activation | `Result: Ok(i32(42))` |
| [numeric](topics/numeric/README.md) | Minimal project with a library `[exports]` | `Result: Ok(i32(42))` |
| [structs](topics/structs/README.md) | Size methods, disjoint loans and owned panel updates | `Result: Ok(i32(63))` |
| [binary-package](apps/binary-package/README.md) | Binary Wasm library dependency (`codec` + `app`) with cross-memory string and record transfer | `Result: i32(42)` |

### Text, parsing and formats

| Example | What it shows | Result line |
|---|---|---|
| [args](apps/args/README.md) | Getopt-style command-line parser: short clusters, long options, error enum | `Result: Ok(i32(0))` |
| [csv](apps/csv/README.md) | CSV field scanning with UTF-8 byte spans | `Result: Ok(i32(4))` |
| [diff](apps/diff/README.md) | Line diff with Myers and LCS algorithms and unified hunks | `Result: Ok(i32(0))` |
| [collection-report](apps/collection-report/README.md) | Filter and stably sort owned sensor readings using a bundled source dependency | Three readings in temperature order |
| [embedded-config](apps/embedded-config/README.md) | Compile-time UTF-8 JSON fixture and decimal scanning | `Result: i32(42)` |
| [enf-lexer](apps/enf-lexer/README.md) | Bounded ENF byte lexer fixture | `Result: Ok(i32(0))` |
| [http11-parser](apps/http11-parser/README.md) | Zero-copy HTTP/1.1 request-head parser under `[host.cli] allocator = "fixed"` with the CLI host (interactive) | `Result: i32(0)` |
| [ini-config](apps/ini-config/README.md) | INI configuration reader, layered resolver, editor, and schema validator (error tour) | `Result: Ok(i32(0))` |
| [log-analyzer](apps/log-analyzer/README.md) | Structured log parser and UNIX-style `grep / sort / uniq -c` pipeline over `List<string>` | `Result: Ok(i32(0))` |
| [mini-vm](apps/mini-vm/README.md) | Integer language, functions, aggregate arena, REPL and standalone Wasm compiler | `Result: Ok(i32(0))` |
| [markdown](apps/markdown/README.md) | Markdown to HTML converter with block and inline ASTs, HTML escaping, AST transforms, and strict error reporting | `Result: Ok(i32(0))` |
| [regex-dfa](apps/regex-dfa/README.md) | Interactive minimized DFA and bounded ASCII NFA with leftmost-longest search | `Result: i32(0)` |
| [reading-parser](apps/reading-parser/README.md) | Bounded UTF-8 sensor batch parser with checked decimal arithmetic | `Result: i32(42)` |
| [stream-report](apps/stream-report/README.md) | Incremental JSON, UTC intervals and an exact rounded mean | `Result: i32(42)` |
| [semver-resolver](apps/semver-resolver/README.md) | SemVer parser, constraint matcher and dependency resolver | `Result: Ok(i32(0))` |
| [text-io](apps/text-io/README.md) | UTF-8 echo using the scalar console API (interactive) | `Result: i32(0)` |
| [utf8-validator](apps/utf8-validator/README.md) | Unicode scalar validation with byte offsets | `Result: Ok(i32(0))` |

### Data structures and storage

| Example | What it shows | Result line |
|---|---|---|
| [btree-tx](apps/btree-tx/README.md) | B+Tree index in one flat `u64` arena with an undo log: `BEGIN`, `INSERT`, `SELECT`, `ROLLBACK`, `COMMIT` (interactive) | `Result: i32(0)` |
| [batch-summary](apps/batch-summary/README.md) | Sensor packet processing using checked byte slices | `Result: i32(42)` |
| [cargo-index](apps/cargo-index/README.md) | Binary stock records, Unicode key folding, a hash table and typed error locations | `Result: i32(42)` |
| [event-replay](apps/event-replay/README.md) | Deterministic account event replay | `Result: i32(42)` |
| [fs-tree](apps/fs-tree/README.md) | In-memory POSIX-style directory tree with `du` (disk usage) and `find` (glob, type, size, depth, and boolean predicate queries) | `Result: Ok(i32(0))` |
| [generic-scheduler](apps/generic-scheduler/README.md) | Discrete-event build scheduler over a generic `Heap<T> where T: Ranked`, `Ring<T, const N>`, and `fold` / `map` / `sort_by_rank` | `Result: Ok(i32(0))` |
| [ledger](apps/ledger/README.md) | Double-entry ledger over integer cents with `T ?! E` errors | `Result: Ok(i32(0))` |
| [lru-cache](apps/lru-cache/README.md) | Generic O(1) LRU cache and separate-chaining hash map using arena-indexed `List` storage | `Result: Ok(i32(0))` |
| [minisql](apps/minisql/README.md) | In-memory table REPL with `INSERT` and filtered `SELECT` (interactive) | `Result: i32(0)` |
| [order-book](apps/order-book/README.md) | Price-time priority limit order book and matching engine using sorted `List<Order>` sides with `List::insert` / `List::remove` | `Result: Ok(i32(0))` |
| [repl](apps/repl/README.md) | Mini LISP REPL over a recursive `Box<Expr>` tree (interactive) | `Result: i32(0)` |
| [tree](apps/tree/README.md) | Binary search tree with `Box<T>`, lower bounds and duplicate-aware range queries | `Result: i32(3235)` |
| [stock-ledger](apps/stock-ledger/README.md) | Bounded stock transfers and shipping | `Result: i32(42)` |

### Encoding, hashing and numbers

The [cryptography examples](cryptography/README.md) pair reusable
libraries with CLI consumers. The collection also covers HMAC, HKDF,
PBKDF2, authenticated encryption and public signature verification.

| Example | What it shows | Result line |
|---|---|---|
| [bigint](apps/bigint/README.md) | Arbitrary-precision integer calculator: factorial and fast-doubling Fibonacci | `Result: Ok(i32(0))` |
| [checksum](cryptography/apps/checksum/README.md) | CRC, Adler, FNV, DJB2, Murmur3 and xxHash | `Result: Ok(i32(0))` |
| [encode](cryptography/apps/encode/README.md) | Hex, Base32, Base58, Base64 and Base64url | `Result: Ok(i32(2))` |
| [cron](apps/cron/README.md) | Zero-allocation five-field cron expression parser and next-run calculator | `Result: Ok(i32(42))` |
| [hash](cryptography/apps/hash/README.md) | Digest algorithms including SHA-256 | `Result: Ok(i32(2))` |
| [embedded-image](apps/embedded-image/README.md) | Compile-time PNG bytes and a byte checksum | `Result: i32(4282)` |
| [matrix-lu](apps/matrix-lu/README.md) | LU decomposition with pivoting: determinant, solve and inverse | `Result: Ok(i32(0))` |
| [random](cryptography/apps/random/README.md) | xorshift32, SplitMix64 and PCG32 checked against reference outputs | `Result: Ok(i32(42))` |
| [rle-delta](apps/rle-delta/README.md) | Time-series encoder: delta, run-length and varint | `Result: Ok(i32(0))` |

### Simulation and models

| Example | What it shows | Result line |
|---|---|---|
| [boids](apps/boids/README.md) | Integer boids flocking over a `List<Boid>` with wrap-around bounds (interactive) | `Result: i32(0)` |
| [cache-sim](apps/cache-sim/README.md) | Public Cache extension and LRU workload comparisons | `Result: Ok(i32(0))` |
| [heat-wave](apps/heat-wave/README.md) | 1D and 2D finite-difference heat and wave solvers | `Result: Ok(i32(0))` |
| [life](apps/life/README.md) | Life, HighLife and forest fire with a shared closure-based renderer | `Result: Ok(i32(0))` |
| [monte-carlo](apps/monte-carlo/README.md) | Monte Carlo estimation of pi plus histogram and running-statistics helpers | `Result: Ok(i32(0))` |
| [nagel-schreckenberg](apps/nagel-schreckenberg/README.md) | Nagel-Schreckenberg highway traffic cellular automaton on a 30-cell ring | `Result: Ok(i32(0))` |
| [disk-sweep](apps/disk-sweep/README.md) | Continuous disk collision with a rationalized quadratic root | `Result: Ok(i32(400))` |
| [xpbd-rope](apps/xpbd-rope/README.md) | A pinned chain with compliant distance constraints and timestep controls | `Result: Ok(i32(4985))` |
| [dop853](apps/dop853/README.md) | Adaptive Kepler orbits with energy and angular momentum checks | `Result: Ok(i32(1600000))` |
| [nbody](apps/nbody/README.md) | Fixed-point (Q43.20) 3D N-body gravity simulation | `Result: Ok(i32(0))` |
| [pid-robot](apps/pid-robot/README.md) | PID line-follower with a noisy 5-channel sensor array | `Result: Ok(i32(0))` |
| [predator-prey](apps/predator-prey/README.md) | Toroidal predator-prey ecosystem simulation | `Result: Ok(i32(0))` |
| [sir-epidemic](apps/sir-epidemic/README.md) | SIR and SEIR epidemic simulation with an RK4 integrator | `Result: Ok(i32(0))` |
| [traffic-junction](apps/traffic-junction/README.md) | Signalized 4-way junction: actuated versus fixed-time control | `Result: Ok(i32(0))` |

### Search, learning and rendering

| Example | What it shows | Result line |
|---|---|---|
| [cpu-raster](apps/cpu-raster/README.md) | Depth-tested triangles, PNG export and textured OBJ rendering with an orbit camera | `Result: i32(42)` |
| [ascii-flow](apps/ascii-flow/README.md) | Mermaid-like flowchart lines rendered as ASCII boxes; `T ! E` with an `Error`-derived struct (interactive) | `Result: i32(0)` |
| [astar](apps/astar/README.md) | Fixed-grid A* checked against a Core Queue breadth-first search | `Result: Ok(i32(12))` |
| [genetic-vm](apps/genetic-vm/README.md) | Genetic string evolver with a fixed-seed xorshift32, crossover and elitism (interactive) | `Result: i32(0)` |
| [neuro-arena](apps/neuro-arena/README.md) | Neuro-evolution arena: a tiny `f64` MLP per agent, xorshift32 mutation (interactive) | `Result: i32(0)` |
| [rl-tool-agent](apps/rl-tool-agent/README.md) | Tabular Q-learning agent in a key-door-bridge grid world (interactive) | `Result: i32(0)` |
| [xor-mlp](apps/xor-mlp/README.md) | `2 -> 3 -> 1` MLP trained on XOR with `core::ops` vector arithmetic | `Result: Ok(i32(4))` |

### Games

All 13 interactive console games (Battleship, Blackjack, Connect-4, 2048,
Hangman, Mastermind, Minesweeper, Roguelike, Snake, Sokoban, Sudoku, Tetris,
and Wordle) are consolidated into a single runnable CLI application:

| Application | What it shows | Result line |
|---|---|---|
| [mini-games](apps/mini-games/README.md) | Unified 13-game console suite with central menu, shared utilities, and per-game modules (interactive) | `Result: i32(0)` |

Programs that use console imports need the CLI host profile, including
output-only examples such as [args](apps/args/README.md). Grant the requested permission at startup.
A standalone artifact carries its own host requirements.

```sh
cargo run -p memobits-cli -- build --core --project examples/apps/args/project.toml
cargo run -p memobits-cli -- run examples/apps/args/target/cli/args.wasm --allow console
```

The former SHA-256, forest-fire and bounded regex projects now live in
[hash](cryptography/apps/hash/README.md), [life](apps/life/README.md) and
[regex-dfa](apps/regex-dfa/README.md) respectively. Run the regex tests
to exercise both engines. The [log analyzer](apps/log-analyzer/src/main.mb)
builds an ordered response histogram with Core IntMap.

For examples of current collection and error handling idioms, see the
[generic heap](apps/generic-scheduler/src/heap.mb) for indexed `swap`,
[gene sequences](apps/genetic-vm/src/evolver.mb) for list spread and
comprehensions, [argument parsing](apps/args/src/text.mb) for `?` on
checked arithmetic, and [cron fields](apps/cron/src/parse.mb) for stepped
ranges and error propagation.

## How examples are verified

[The CLI integration suite](../crates/memobits-cli/tests/examples_documented.rs)
checks the guide and each direct project under `topics/`, `apps/` and
`cryptography/apps/`. Each of these projects must have at least one
`test fn`. Its README supplies two
expectations in fenced `text` blocks.

- Under `## Expected output`, give the complete stdout for both the source
  and standalone Wasm runs. Both runs must also have empty stderr.
- Under `## Tests` (or `## Running the guide's tests` for the guide), give
  the exact final `mb test` summary.

The suite also compares each library under `cryptography/libraries/` with
the test summary in its README. Libraries need no standalone output block.
Run these checks from the repository root with
`cargo test --locked -p memobits-cli --test examples_documented`.

A separate test builds the [binary package](apps/binary-package/README.md)
in a clean directory, locks the dependency and runs the bundle after
removing the library. The [analysis inputs](analysis/README.md) have their
own single-file commands. The [example CI runner](../.github/scripts/example-ci.py)
checks formatting, analysis and ownership on those inputs. For selected
standalone projects it checks the documented test summary and compares
stdout from source, Wasmi and Wasmtime against the same expected output.

When a supported language feature changes, update the guide in the same change
(see [AGENTS.md](../AGENTS.md)).
