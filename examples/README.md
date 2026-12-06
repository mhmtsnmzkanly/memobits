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
| [ascii-flow](apps/ascii-flow/README.md) | Mermaid-like flowchart lines rendered as ASCII boxes; `T ! E` with an `Error`-derived struct | `cargo run -p memobits-cli -- run --project examples/apps/ascii-flow/project.toml < /dev/null` | `Result: i32(0)` |
| [astar](apps/astar/README.md) | Fixed-grid A* search with an unreachable-goal case | `cargo run -p memobits-cli -- run --project examples/apps/astar/project.toml` | `Result: Ok(i32(12))` |
| [boids](apps/boids/README.md) | Integer boids flocking over a `List<Boid>` with wrap-around bounds | `cargo run -p memobits-cli -- run --project examples/apps/boids/project.toml < /dev/null` | `Result: i32(0)` |
| [btree-tx](apps/btree-tx/README.md) | B+Tree index in one flat `u64` arena with an undo log: `BEGIN`, `INSERT`, `SELECT`, `ROLLBACK`, `COMMIT` | `cargo run -p memobits-cli -- run --project examples/apps/btree-tx/project.toml < /dev/null` | `Result: i32(0)` |
| [csv](apps/csv/README.md) | CSV field scanning with UTF-8 byte spans | `cargo run -p memobits-cli -- run --project examples/apps/csv/project.toml` | `Result: Ok(i32(4))` |
| [enf-lexer](apps/enf-lexer/README.md) | Bounded ENF byte lexer fixture | `cargo run -p memobits-cli -- run --project examples/apps/enf-lexer/project.toml` | `Result: Ok(i32(0))` |
| [genetic-vm](apps/genetic-vm/README.md) | Genetic string evolver with a fixed-seed xorshift32, crossover and elitism | `cargo run -p memobits-cli -- run --project examples/apps/genetic-vm/project.toml < /dev/null` | `Result: i32(0)` |
| [hashing](apps/hashing/README.md) | FNV-1a, DJB2 and Adler-32 over `array<u8, N>` | `cargo run -p memobits-cli -- run --project examples/apps/hashing/project.toml` | `Result: Ok(u32(1774777415))` |
| [http11-parser](apps/http11-parser/README.md) | Zero-copy HTTP/1.1 request-head parser under `[build] alloc = false` with the CLI host | `cargo run -p memobits-cli -- run --project examples/apps/http11-parser/project.toml < /dev/null` | `Result: i32(0)` |
| [minisql](apps/minisql/README.md) | In-memory table REPL with `INSERT` and filtered `SELECT` | `cargo run -p memobits-cli -- run --project examples/apps/minisql/project.toml < /dev/null` | `Result: i32(0)` |
| [neuro-arena](apps/neuro-arena/README.md) | Neuro-evolution arena: a tiny `f64` MLP per agent, xorshift32 mutation | `cargo run -p memobits-cli -- run --project examples/apps/neuro-arena/project.toml < /dev/null` | `Result: i32(0)` |
| [regex](apps/regex/README.md) | Bounded ASCII regex compiler with whole-input matching and substring search | `cargo run -p memobits-cli -- run --project examples/apps/regex/project.toml` | `Result: Ok(i32(0))` |
| [regex-dfa](apps/regex-dfa/README.md) | Regex to Thompson NFA, subset-construction DFA and Hopcroft minimization over flat arenas | `cargo run -p memobits-cli -- run --project examples/apps/regex-dfa/project.toml < /dev/null` | `Result: i32(0)` |
| [repl](apps/repl/README.md) | Mini LISP REPL over a recursive `Box<Expr>` tree | `cargo run -p memobits-cli -- run --project examples/apps/repl/project.toml < /dev/null` | `Result: i32(0)` |
| [rl-tool-agent](apps/rl-tool-agent/README.md) | Tabular Q-learning agent in a key-door-bridge grid world | `cargo run -p memobits-cli -- run --project examples/apps/rl-tool-agent/project.toml < /dev/null` | `Result: i32(0)` |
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
