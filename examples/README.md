# Examples

Every example is a Memobits project with its own `project.toml` and a README
whose `## Expected output` section documents the exact stdout.

## Layout

```text
examples/
  guide/      the runnable language guide, one project split into topic modules
  topics/     small projects that each teach one area
  apps/       larger programs built from several features
  games/      interactive console games for the CLI host profile
  analysis/   single-file inputs for the analyze and ownership commands
```

## Catalog

| Example | Topic | Command | Expected output |
|---|---|---|---|
| [guide](guide/README.md) | Whole language, one module per topic | `cargo run -p memobits-cli -- run --project examples/guide/project.toml` | `Result: Ok(i32(42))` |
| [basics](topics/basics/README.md) | Arithmetic, loops and `string` basics as modules of one project | `cargo run -p memobits-cli -- run --project examples/topics/basics/project.toml` | `Result: Ok(i32(462))` |
| [arrays](topics/arrays/README.md) | Fixed arrays: locals, calls, results, nested arrays | `cargo run -p memobits-cli -- run --project examples/topics/arrays/project.toml` | `Result: Ok(i32(493))` |
| [core-only](topics/core-only/README.md) | `[build] alloc = false`: a program with no allocator or heap (arrays, literals, `match`) | `cargo run -p memobits-cli -- run --project examples/topics/core-only/project.toml` | `Result: Ok(i32(57911))` |
| [component](topics/component/README.md) | Import-free scalar WebAssembly Component | `cargo run -p memobits-cli -- run --project examples/topics/component/project.toml` | `Result: i32(42)` |
| [enums](topics/enums/README.md) | Variants, `match`, exhaustiveness, aliases, state machine | `cargo run -p memobits-cli -- run --project examples/topics/enums/project.toml` | `Result: Ok(i32(1094300))` |
| [generics-operators](topics/generics-operators/README.md) | `core::ops` Add/Sub/PartialEq on a `Vec2`, multi-bound and higher-order generic functions | `cargo run -p memobits-cli -- run --project examples/topics/generics-operators/project.toml` | `Result: Ok(i32(41))` |
| [host-capability](topics/host-capability/README.md) | CLI host import declared in the manifest, bound with `extern fn` | `cargo run -p memobits-cli -- run --project examples/topics/host-capability/project.toml` | `Host i32: 42` and `Result: i32(7)` |
| [module-imports](topics/module-imports/README.md) | Direct module imports and extension activation | `cargo run -p memobits-cli -- run --project examples/topics/module-imports/project.toml` | `Result: Ok(i32(42))` |
| [numeric](topics/numeric/README.md) | Minimal project with a library `[export]` | `cargo run -p memobits-cli -- run --project examples/topics/numeric/project.toml` | `Result: Ok(i32(42))` |
| [structs](topics/structs/README.md) | Constructors, `share`/`borrow` parameters, nesting, disjoint loans | `cargo run -p memobits-cli -- run --project examples/topics/structs/project.toml` | `Result: Ok(i32(63))` |
| [args](apps/args/README.md) | Getopt-style command-line parser: short clusters, long options, error enum | `cargo run -p memobits-cli -- run --project examples/apps/args/project.toml` | `Result: Ok(i32(0))` |
| [ascii-flow](apps/ascii-flow/README.md) | Mermaid-like flowchart lines rendered as ASCII boxes; `T ! E` with an `Error`-derived struct | `cargo run -p memobits-cli -- run --project examples/apps/ascii-flow/project.toml < /dev/null` | `Result: i32(0)` |
| [astar](apps/astar/README.md) | Fixed-grid A* search with an unreachable-goal case | `cargo run -p memobits-cli -- run --project examples/apps/astar/project.toml` | `Result: Ok(i32(12))` |
| [bigint](apps/bigint/README.md) | Arbitrary-precision integer calculator: factorial and fast-doubling Fibonacci | `cargo run -p memobits-cli -- run --project examples/apps/bigint/project.toml` | `Result: Ok(i32(0))` |
| [boids](apps/boids/README.md) | Integer boids flocking over a `List<Boid>` with wrap-around bounds | `cargo run -p memobits-cli -- run --project examples/apps/boids/project.toml < /dev/null` | `Result: i32(0)` |
| [btree-tx](apps/btree-tx/README.md) | B+Tree index in one flat `u64` arena with an undo log: `BEGIN`, `INSERT`, `SELECT`, `ROLLBACK`, `COMMIT` | `cargo run -p memobits-cli -- run --project examples/apps/btree-tx/project.toml < /dev/null` | `Result: i32(0)` |
| [cache-sim](apps/cache-sim/README.md) | Direct-mapped / set-associative LRU cache hit-rate simulator | `cargo run -p memobits-cli -- run --project examples/apps/cache-sim/project.toml` | `Result: Ok(i32(0))` |
| [crc-base64](apps/crc-base64/README.md) | Zero-allocation CRC-32 + Base64 + hex helpers | `cargo run -p memobits-cli -- run --project examples/apps/crc-base64/project.toml` | `Result: Ok(i32(0))` |
| [cron](apps/cron/README.md) | Zero-allocation five-field cron expression parser and next-run calculator | `cargo run -p memobits-cli -- run --project examples/apps/cron/project.toml` | `Result: Ok(i32(42))` |
| [csv](apps/csv/README.md) | CSV field scanning with UTF-8 byte spans | `cargo run -p memobits-cli -- run --project examples/apps/csv/project.toml` | `Result: Ok(i32(4))` |
| [diff](apps/diff/README.md) | Line diff with Myers and LCS algorithms and unified hunks | `cargo run -p memobits-cli -- run --project examples/apps/diff/project.toml` | `Result: Ok(i32(0))` |
| [enf-lexer](apps/enf-lexer/README.md) | Bounded ENF byte lexer fixture | `cargo run -p memobits-cli -- run --project examples/apps/enf-lexer/project.toml` | `Result: Ok(i32(0))` |
| [forest-fire](apps/forest-fire/README.md) | Forest fire spread model on an 8x8 grid with an LCG | `cargo run -p memobits-cli -- run --project examples/apps/forest-fire/project.toml` | `Result: Ok(i32(0))` |
| [fs-tree](apps/fs-tree/README.md) | In-memory POSIX-style directory tree with `du` (disk usage) and `find` (glob, type, size, depth, and boolean predicate queries) | `cargo run -p memobits-cli -- run --project examples/apps/fs-tree/project.toml` | `Result: Ok(i32(0))` |
| [genetic-vm](apps/genetic-vm/README.md) | Genetic string evolver with a fixed-seed xorshift32, crossover and elitism | `cargo run -p memobits-cli -- run --project examples/apps/genetic-vm/project.toml < /dev/null` | `Result: i32(0)` |
| [hashing](apps/hashing/README.md) | FNV-1a, DJB2 and Adler-32 over `array<u8, N>` | `cargo run -p memobits-cli -- run --project examples/apps/hashing/project.toml` | `Result: Ok(u32(1774777415))` |
| [heat-wave](apps/heat-wave/README.md) | 1D and 2D finite-difference heat and wave solvers | `cargo run -p memobits-cli -- run --project examples/apps/heat-wave/project.toml` | `Result: Ok(i32(0))` |
| [http11-parser](apps/http11-parser/README.md) | Zero-copy HTTP/1.1 request-head parser under `[build] alloc = false` with the CLI host | `cargo run -p memobits-cli -- run --project examples/apps/http11-parser/project.toml < /dev/null` | `Result: i32(0)` |
| [ini-config](apps/ini-config/README.md) | INI configuration reader, layered resolver, editor, and schema validator (error tour) | `cargo run -p memobits-cli -- run --project examples/apps/ini-config/project.toml` | `Result: Ok(i32(0))` |
| [ledger](apps/ledger/README.md) | Double-entry ledger over integer cents with `T ?! E` errors | `cargo run -p memobits-cli -- run --project examples/apps/ledger/project.toml` | `Result: Ok(i32(0))` |
| [life](apps/life/README.md) | Game of Life (B3/S23) and HighLife (B36/S23) on an 8x8 torus, `[build] alloc = false` | `cargo run -p memobits-cli -- run --project examples/apps/life/project.toml` | `Result: Ok(i32(0))` |
| [log-analyzer](apps/log-analyzer/README.md) | Structured log parser and UNIX-style `grep / sort / uniq -c` pipeline over `List<string>` | `cargo run -p memobits-cli -- run --project examples/apps/log-analyzer/project.toml` | `Result: Ok(i32(0))` |
| [lru-cache](apps/lru-cache/README.md) | Generic O(1) LRU cache and separate-chaining hash map using arena-indexed `List` storage | `cargo run -p memobits-cli -- run --project examples/apps/lru-cache/project.toml` | `Result: Ok(i32(0))` |
| [markdown](apps/markdown/README.md) | Markdown to HTML converter with block and inline ASTs, HTML escaping, AST transforms, and strict error reporting | `cargo run -p memobits-cli -- run --project examples/apps/markdown/project.toml` | `Result: Ok(i32(0))` |
| [matrix-lu](apps/matrix-lu/README.md) | LU decomposition with pivoting: determinant, solve and inverse | `cargo run -p memobits-cli -- run --project examples/apps/matrix-lu/project.toml` | `Result: Ok(i32(0))` |
| [minisql](apps/minisql/README.md) | In-memory table REPL with `INSERT` and filtered `SELECT` | `cargo run -p memobits-cli -- run --project examples/apps/minisql/project.toml < /dev/null` | `Result: i32(0)` |
| [monte-carlo](apps/monte-carlo/README.md) | Monte Carlo estimation of pi plus histogram and running-statistics helpers | `cargo run -p memobits-cli -- run --project examples/apps/monte-carlo/project.toml` | `Result: Ok(i32(0))` |
| [nagel-schreckenberg](apps/nagel-schreckenberg/README.md) | Nagel-Schreckenberg highway traffic cellular automaton on a 30-cell ring | `cargo run -p memobits-cli -- run --project examples/apps/nagel-schreckenberg/project.toml` | `Result: Ok(i32(0))` |
| [nbody](apps/nbody/README.md) | Fixed-point (Q43.20) 3D N-body gravity simulation | `cargo run -p memobits-cli -- run --project examples/apps/nbody/project.toml` | `Result: Ok(i32(0))` |
| [neuro-arena](apps/neuro-arena/README.md) | Neuro-evolution arena: a tiny `f64` MLP per agent, xorshift32 mutation | `cargo run -p memobits-cli -- run --project examples/apps/neuro-arena/project.toml < /dev/null` | `Result: i32(0)` |
| [order-book](apps/order-book/README.md) | Price-time priority limit order book and matching engine using sorted `List<Order>` sides with `List::insert` / `List::remove` | `cargo run -p memobits-cli -- run --project examples/apps/order-book/project.toml` | `Result: Ok(i32(0))` |
| [pid-robot](apps/pid-robot/README.md) | PID line-follower with a noisy 5-channel sensor array | `cargo run -p memobits-cli -- run --project examples/apps/pid-robot/project.toml` | `Result: Ok(i32(0))` |
| [predator-prey](apps/predator-prey/README.md) | Toroidal predator-prey ecosystem simulation | `cargo run -p memobits-cli -- run --project examples/apps/predator-prey/project.toml` | `Result: Ok(i32(0))` |
| [prng-harness](apps/prng-harness/README.md) | xorshift32, SplitMix64 and PCG32 checked against reference outputs | `cargo run -p memobits-cli -- run --project examples/apps/prng-harness/project.toml` | `Result: Ok(i32(42))` |
| [regex](apps/regex/README.md) | Bounded ASCII regex compiler with whole-input matching and substring search | `cargo run -p memobits-cli -- run --project examples/apps/regex/project.toml` | `Result: Ok(i32(0))` |
| [regex-dfa](apps/regex-dfa/README.md) | Regex to Thompson NFA, subset-construction DFA and Hopcroft minimization over flat arenas | `cargo run -p memobits-cli -- run --project examples/apps/regex-dfa/project.toml < /dev/null` | `Result: i32(0)` |
| [repl](apps/repl/README.md) | Mini LISP REPL over a recursive `Box<Expr>` tree | `cargo run -p memobits-cli -- run --project examples/apps/repl/project.toml < /dev/null` | `Result: i32(0)` |
| [rl-tool-agent](apps/rl-tool-agent/README.md) | Tabular Q-learning agent in a key-door-bridge grid world | `cargo run -p memobits-cli -- run --project examples/apps/rl-tool-agent/project.toml < /dev/null` | `Result: i32(0)` |
| [rle-delta](apps/rle-delta/README.md) | Time-series encoder: delta, run-length and varint | `cargo run -p memobits-cli -- run --project examples/apps/rle-delta/project.toml` | `Result: Ok(i32(0))` |
| [semver-resolver](apps/semver-resolver/README.md) | SemVer parser, constraint matcher and dependency resolver | `cargo run -p memobits-cli -- run --project examples/apps/semver-resolver/project.toml` | `Result: Ok(i32(0))` |
| [sha256](apps/sha256/README.md) | Heap-free SHA-256 with NIST vectors (`alloc = false`) | `cargo run -p memobits-cli -- run --project examples/apps/sha256/project.toml` | `Result: Ok(i32(0))` |
| [sir-epidemic](apps/sir-epidemic/README.md) | SIR and SEIR epidemic simulation with an RK4 integrator | `cargo run -p memobits-cli -- run --project examples/apps/sir-epidemic/project.toml` | `Result: Ok(i32(0))` |
| [traffic-junction](apps/traffic-junction/README.md) | Signalized 4-way junction: actuated versus fixed-time control | `cargo run -p memobits-cli -- run --project examples/apps/traffic-junction/project.toml` | `Result: Ok(i32(0))` |
| [tree](apps/tree/README.md) | Binary search tree through `Box<T>`: `Box(..)`, `unbox`, `borrow` walks, patterns through boxes | `cargo run -p memobits-cli -- run --project examples/apps/tree/project.toml` | `Result: i32(3235)` |
| [utf8-validator](apps/utf8-validator/README.md) | Unicode scalar validation with byte offsets | `cargo run -p memobits-cli -- run --project examples/apps/utf8-validator/project.toml` | `Result: Ok(i32(0))` |
| [xor-mlp](apps/xor-mlp/README.md) | `2 -> 3 -> 1` MLP trained on XOR with `core::ops` vector arithmetic | `cargo run -p memobits-cli -- run --project examples/apps/xor-mlp/project.toml` | `Result: Ok(i32(4))` |
| [battleship](games/battleship/README.md) | Battleship against a hunting AI, with coordinate parsing | `cargo run -p memobits-cli -- run --project examples/games/battleship/project.toml < /dev/null` | `Result: i32(0)` |
| [blackjack](games/blackjack/README.md) | Blackjack against the dealer, soft aces and a seeded shuffle | `cargo run -p memobits-cli -- run --project examples/games/blackjack/project.toml < /dev/null` | `Result: i32(0)` |
| [connect4](games/connect4/README.md) | Connect-4 against a depth-4 minimax computer | `cargo run -p memobits-cli -- run --project examples/games/connect4/project.toml < /dev/null` | `Result: i32(0)` |
| [game2048](games/game2048/README.md) | 2048 where every direction reuses one `slide_left` through rotation | `cargo run -p memobits-cli -- run --project examples/games/game2048/project.toml < /dev/null` | `Result: Ok(i32(0))` |
| [hangman](games/hangman/README.md) | ASCII hangman with a fixed word and EOF handling | `cargo run -p memobits-cli -- run --project examples/games/hangman/project.toml < /dev/null` | `Result: i32(0)` |
| [mastermind](games/mastermind/README.md) | Mastermind with bulls-and-cows scoring over `array<u8, 4>` | `cargo run -p memobits-cli -- run --project examples/games/mastermind/project.toml < /dev/null` | `Result: i32(0)` |
| [minesweeper](games/minesweeper/README.md) | 8x8 minesweeper with reveal, flag and flood fill | `cargo run -p memobits-cli -- run --project examples/games/minesweeper/project.toml < /dev/null` | `Result: i32(0)` |
| [roguelike](games/roguelike/README.md) | Console dungeon crawl on a fixed 10x10 map | `cargo run -p memobits-cli -- run --project examples/games/roguelike/project.toml < /dev/null` | `Result: i32(0)` |
| [snake](games/snake/README.md) | Turn-based Snake on a `List<Point>` body | `cargo run -p memobits-cli -- run --project examples/games/snake/project.toml < /dev/null` | `Result: i32(0)` |
| [sokoban](games/sokoban/README.md) | Sokoban box pushing on an 8x8 grid | `cargo run -p memobits-cli -- run --project examples/games/sokoban/project.toml < /dev/null` | `Result: i32(0)` |
| [sudoku](games/sudoku/README.md) | 9x9 Sudoku with row, column and box validation and a hint command | `cargo run -p memobits-cli -- run --project examples/games/sudoku/project.toml < /dev/null` | `Result: i32(0)` |
| [tetris](games/tetris/README.md) | Step-based Tetris with bit-mask pieces and line clearing | `cargo run -p memobits-cli -- run --project examples/games/tetris/project.toml < /dev/null` | `Result: i32(0)` |
| [wordle](games/wordle/README.md) | Wordle with two-pass duplicate-aware scoring | `cargo run -p memobits-cli -- run --project examples/games/wordle/project.toml < /dev/null` | `Result: i32(0)` |

`host-capability` and every interactive example in `apps/` and `games/` need the
CLI host profile declared in their manifests; the others run with the default
profile. Interactive examples read standard input, so the catalog commands feed
them `< /dev/null`; their READMEs show piped sessions and note that running a
built `.wasm` also needs `--project`.

## How examples are verified

`crates/memobits-cli/tests/examples_documented.rs` discovers every
`project.toml` under `guide/`, `topics/*/`, `apps/*/` and `games/*/`. For each project it
runs `mb check`, `mb build`, a source `mb run` and a standalone Wasm `mb run`,
requires empty stderr, and compares both stdout streams to the first ```` ```text ````
block after `## Expected output` in the project README. A project whose README
lacks that block fails the test. The CLI integration tests additionally run the
guide, `astar`, `enf-lexer` and `utf8-validator` in both modes.

When a supported language feature changes, update the guide in the same change
(see `AGENTS.md`).
