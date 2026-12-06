# Battleship against an AI

An interactive Battleship game for the `[host] profile = "cli"` host. You fire
at a 10 x 10 enemy board by typing a cell such as `A5` (columns `A` to `J`,
rows `1` to `10`). Every shot of yours is answered by one shot from a hunting
AI. Both boards are redrawn after each turn: `X` is a hit, `o` a miss, `S` a
ship cell on your own board, and `.` water. You win by hitting all 14 enemy
ship cells, and the AI wins when all 14 of your cells are hit. End of input
ends the session cleanly.

- [src/ai.mb](src/ai.mb): the `TargetState` enum, the `Grid`, `Shots`, and
  `FleetBoard` types, the fixed fleets, `take_shot`, and the hunting AI
  `ai_next_shot`. After a hit the AI shoots an unshot orthogonal neighbour (up,
  down, left, right); otherwise it scans row-major. Its `test fn` checks cover
  hunt mode and shot bookkeeping.
- [src/main.mb](src/main.mb): the terminal loop built on `read_scalar` and
  `write_scalar`. It parses coordinates with `parse_coordinate`, reads lines
  without a fixed buffer size, draws the boards, and returns `1` when you win
  or `0` when the AI wins or input ends.

Simplifications: the fleets are fixed layouts of horizontal ships, with no
placement phase. `TargetState::Sunk` is declared but not produced yet, and
ships are counted by cell rather than tracked by ship. Coordinates accept only
single-letter columns and rows written as one or two digits.

Run from the repository root. Input is read from standard input, so pipe or
redirect a file of cells, one per line:

```sh
printf 'A5\nB5\nJ10\n' | cargo run -p memobits-cli -- run --project examples/games/battleship/project.toml
cargo run -p memobits-cli -- build --project examples/games/battleship/project.toml
cargo run -p memobits-cli -- run examples/games/battleship/target/memobits/app.wasm --project examples/games/battleship/project.toml < shots.txt
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `hangman` does).

## Tests

`test fn` items in `src/ai.mb` cover the AI hunt mode and shot bookkeeping, and
`test fn` items in `src/main.mb` cover coordinate parsing and rejection of
off-board input.

```sh
cargo run -p memobits-cli -- test --project examples/games/battleship/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the game draws both boards, prompts
once, and stops cleanly:

```text
Battleship vs AI. Sink all 14 enemy ship cells to win.
Enemy waters
   A B C D E F G H I J
 1 . . . . . . . . . . 
 2 . . . . . . . . . . 
 3 . . . . . . . . . . 
 4 . . . . . . . . . . 
 5 . . . . . . . . . . 
 6 . . . . . . . . . . 
 7 . . . . . . . . . . 
 8 . . . . . . . . . . 
 9 . . . . . . . . . . 
10 . . . . . . . . . . 
Your fleet
   A B C D E F G H I J
 1 S S S S S . . . . . 
 2 . . . . . . . . . . 
 3 . . . S S S S . . . 
 4 . . . . . . . . . . 
 5 . . . . . . . . . . 
 6 S S S . . . . . . . 
 7 . . . . . . . . . . 
 8 . . . . . . . S S . 
 9 . . . . . . . . . . 
10 . . . . . . . . . . 
Fire coordinate (e.g. A5): 
Input ended before the battle finished.
Result: i32(0)
```
