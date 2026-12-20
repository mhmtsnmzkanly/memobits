# Memobits Mini Games

A unified CLI console application hosting all 13 interactive Memobits mini games behind a central selection menu, shared console/input/PRNG utilities, and one `project.toml` manifest.

Compare [Connect Four](src/games/connect4/board.mb) and
[Sudoku](src/games/sudoku/board.mb). The first uses half-open ranges
for zero-based board positions. The second accepts both endpoints
of the inclusive ASCII range for digits 1 through 9.

## Running the application

From the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/apps/mini-games/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/mini-games/project.toml
cargo run -p memobits-cli -- run examples/apps/mini-games/target/cli/mini-games.wasm --allow console
```

Or using a prebuilt `target/debug/mb` binary:

```sh
target/debug/mb run --project examples/apps/mini-games/project.toml --allow console
```

## Selecting games and returning to the menu

At the central menu:

- Enter `1` through `13` to launch a game.
- Enter `h` or `?` to view help and return-to-menu controls.
- Enter `a` to enable **ANSI color mode** (in-place differential rendering).
- Enter `p` to enable **Plain text mode** (default; no ANSI escape sequences).
- Enter `q` or `0` (or close stdin / EOF) to exit the application.

### ANSI and plain output modes

The Memobits CLI host profile (`memobits:console`) provides `read_scalar` and `write_scalar` without `isatty` or environment-variable APIs, so automatic terminal detection is not available. To keep redirected output and non-interactive sessions ANSI-free from the very first byte, the application starts in **Plain text mode** (`Ui::plain()`), emitting zero ANSI escape sequences. In an interactive ANSI terminal, enter `a` at the central menu to switch to `Ui::ansi()`, which enables SGR colors (`ESC[0;...m`) and in-place cursor positioning (`ESC[row;colH`, `ESC[2J`, `ESC[0J`). Enter `p` at any time from the menu to return to Plain text mode.

During any game:

- **Hangman**: enter `0` to return to the menu (because `q` is a valid letter guess).
- **All other games**: enter `q` to return to the menu.
- Completing a game (win, loss, or draw) automatically returns you to the menu.
- Every launch creates fresh local state; consecutive sessions do not share or leak state.

## Available games and controls

| # | Game | Description | Controls |
|---|---|---|---|
| 1 | Battleship | 10x10 fleet vs hunting AI | Coordinate `A1`–`J10`, `q` = menu |
| 2 | Blackjack | 21 vs dealer, seeded Fisher-Yates deck | `h` = hit, `s` = stand, `q` = menu |
| 3 | Connect-4 | 6x7 board vs depth-4 minimax AI | Column `0`–`6`, `q` = menu |
| 4 | 2048 | 4x4 sliding tile puzzle | `w`/`a`/`s`/`d` = slide, `q` = menu |
| 5 | Hangman | Word guessing (`memobits`) | Letter `a`–`z`, `0` = menu |
| 6 | Mastermind | 4-color bulls-and-cows code breaker | 4 digits `1`–`6`, `q` = menu |
| 7 | Minesweeper | 8x8 minefield with flood fill | `r x y` = reveal, `f x y` = flag, `q` = menu |
| 8 | Roguelike | 10x10 dungeon crawl | `w`/`a`/`s`/`d` = move, `q` = menu |
| 9 | Snake | 8x6 arena with growing body | `w`/`a`/`s`/`d` = steer, `q` = menu |
| 10 | Sokoban | 8x8 box-pushing puzzle | `w`/`a`/`s`/`d` = move/push, `q` = menu |
| 11 | Sudoku | 9x9 puzzle with hint solver | `row col val` (`0` clears), `h` = hint, `q` = menu |
| 12 | Tetris | 10x16 falling block puzzle | `a`/`d` = move, `r` = rotate, `s` = drop, `q` = menu |
| 13 | Wordle | 5-letter word puzzle (`CRANE`) | 5-letter word, `q` = menu |

## Module organization

```text
examples/apps/mini-games/
├── project.toml
├── README.md
└── src/
    ├── main.mb                  # Root host externs (`read_scalar`, `write_scalar`) and entry point
    ├── menu.mb                  # Central menu, help screen, input dispatch, session loop
    ├── shared/
    │   ├── console.mb           # Console text/number output and ASCII helpers
    │   ├── input.mb             # Line/command readers and integer/quit parsers
    │   ├── rng.mb               # `SessionOutcome` enum and `xorshift32_next` PRNG
    │   └── ui.mb                # `Ui`, `Color`, `Cell`, ANSI/plain mode, frame-buffer diffing
    └── games/
        ├── battleship/          # `ai.mb` + `game.mb`
        ├── blackjack/           # `deck.mb` + `rules.mb` + `game.mb`
        ├── connect4/            # `board.mb` + `minimax.mb` + `game.mb`
        ├── game2048/            # `logic.mb` + `game.mb`
        ├── hangman/             # `rules.mb` + `game.mb`
        ├── mastermind/          # `rules.mb` + `game.mb`
        ├── minesweeper/         # `board.mb` + `game.mb`
        ├── roguelike/           # `dungeon.mb` + `game.mb`
        ├── snake/               # `rules.mb` + `game.mb`
        ├── sokoban/             # `rules.mb` + `game.mb`
        ├── sudoku/              # `board.mb` + `game.mb`
        ├── tetris/              # `rules.mb` + `game.mb`
        └── wordle/              # `rules.mb` + `game.mb`
```

## Shared UI architecture

All 13 games and the central menu share a single `Ui` instance defined in `src/shared/ui.mb`:

- **Frame buffers:** `init_grid(width, height, origin_row, origin_col)` allocates `front` and `back` `List<Cell>` grids (zero or overflowing dimensions safely fall back to `0x0`).
- **Differential rendering:** Games clear `back` with `clear_back()`, draw cells/text/boxes into `back`, and call `present()` (which delegates to the pure `render_frame(out)` serializer). On the first frame, the entire grid is drawn; on subsequent frames in ANSI mode, only cells whose character, foreground color, background color, or bold flag changed are rewritten in place, skipping redundant cursor moves for adjacent cells and resetting attributes (`0;`) on every style change.
- **Prompts and status:** After presenting the grid, `present()` parks the cursor below the grid and clears to end-of-screen (`ESC[0J`) so status messages and input prompts never overwrite the board.

## Adding a new game

1. Create a module directory under `src/games/<name>/` with pure logic and a `game.mb` exposing `pub fn run(ui: share Ui) -> SessionOutcome` (using `shared::ui`, `shared::console`, `shared::input`, and `shared::rng::SessionOutcome`).
2. Add a variant to `GameId` in `src/menu.mb`, wire it into `game_from_number`, `render_menu`, and `launch_game`.
3. Add `test fn` unit tests for the new game's rules and update `test_menu_parses_all_games_help_and_exit` in `src/menu.mb`.
4. Run `mb fmt --project examples/apps/mini-games/project.toml`, `mb check --project examples/apps/mini-games/project.toml`, and `mb test --allow console --project examples/apps/mini-games/project.toml`.

## Tests

Run all unit tests (game rules, AI, menu parsing, and shared utilities):

```sh
cargo run -p memobits-cli -- test --project examples/apps/mini-games/project.toml --allow console
```

```text
test result: ok. 58 passed; 0 failed; 0 filtered out
```

## Expected output

With empty stdin (`< /dev/null`), the application renders the Plain-mode central menu (zero ESC characters), reads EOF, and exits cleanly:

```text
=== MEMOBITS MINI GAMES ===
13 classic console games in one terminal suite

 1. Battleship   (10x10 fleet vs hunting AI)
 2. Blackjack    (21 vs dealer, seeded deck)
 3. Connect-4    (vs depth-4 minimax AI)
 4. 2048         (4x4 sliding tile puzzle)
 5. Hangman      (word guessing)
 6. Mastermind   (4-color code breaking)
 7. Minesweeper  (8x8 minefield)
 8. Roguelike    (10x10 dungeon crawl)
 9. Snake        (8x6 arena)
10. Sokoban      (8x8 box-pushing puzzle)
11. Sudoku       (9x9 number puzzle)
12. Tetris       (falling block puzzle)
13. Wordle       (5-letter word puzzle)

 h. Help / Controls
 a. Enable ANSI color mode
 p. Enable Plain text mode (active)
 q. Exit
Select a game (1-13, h = help, a = ANSI, p = Plain, q = exit): 
Goodbye!
Result: i32(0)
```

## Sample session

Invalid input (`99`), help (`h` + Enter), solving Mastermind (`6` -> `2416`), returning to the menu, and exiting (`q`) in default Plain mode:

```stdin
99
h

6
2416
q
```

```text
=== MEMOBITS MINI GAMES ===
13 classic console games in one terminal suite

 1. Battleship   (10x10 fleet vs hunting AI)
 2. Blackjack    (21 vs dealer, seeded deck)
 3. Connect-4    (vs depth-4 minimax AI)
 4. 2048         (4x4 sliding tile puzzle)
 5. Hangman      (word guessing)
 6. Mastermind   (4-color code breaking)
 7. Minesweeper  (8x8 minefield)
 8. Roguelike    (10x10 dungeon crawl)
 9. Snake        (8x6 arena)
10. Sokoban      (8x8 box-pushing puzzle)
11. Sudoku       (9x9 number puzzle)
12. Tetris       (falling block puzzle)
13. Wordle       (5-letter word puzzle)

 h. Help / Controls
 a. Enable ANSI color mode
 p. Enable Plain text mode (active)
 q. Exit
Select a game (1-13, h = help, a = ANSI, p = Plain, q = exit): === MEMOBITS MINI GAMES ===
13 classic console games in one terminal suite

 1. Battleship   (10x10 fleet vs hunting AI)
 2. Blackjack    (21 vs dealer, seeded deck)
 3. Connect-4    (vs depth-4 minimax AI)
 4. 2048         (4x4 sliding tile puzzle)
 5. Hangman      (word guessing)
 6. Mastermind   (4-color code breaking)
 7. Minesweeper  (8x8 minefield)
 8. Roguelike    (10x10 dungeon crawl)
 9. Snake        (8x6 arena)
10. Sokoban      (8x8 box-pushing puzzle)
11. Sudoku       (9x9 number puzzle)
12. Tetris       (falling block puzzle)
13. Wordle       (5-letter word puzzle)

 h. Help / Controls
 a. Enable ANSI color mode
 p. Enable Plain text mode (active)
 q. Exit
Invalid selection. Enter 1-13, h for help, a for ANSI, p for Plain, or q to exit.
Select a game (1-13, h = help, a = ANSI, p = Plain, q = exit): --- Mini Games Help ---
Controls and return-to-menu guide

Enter 1-13 to launch a game, h for help, a for ANSI color, p for Plain text, or q / 0 to exit.
Return to this menu at any time during a game:
  * Hangman: enter 0
  * All other games: enter q
Each game starts with a fresh board/state on every launch.
Press Enter to return to menu...=== MEMOBITS MINI GAMES ===
13 classic console games in one terminal suite

 1. Battleship   (10x10 fleet vs hunting AI)
 2. Blackjack    (21 vs dealer, seeded deck)
 3. Connect-4    (vs depth-4 minimax AI)
 4. 2048         (4x4 sliding tile puzzle)
 5. Hangman      (word guessing)
 6. Mastermind   (4-color code breaking)
 7. Minesweeper  (8x8 minefield)
 8. Roguelike    (10x10 dungeon crawl)
 9. Snake        (8x6 arena)
10. Sokoban      (8x8 box-pushing puzzle)
11. Sudoku       (9x9 number puzzle)
12. Tetris       (falling block puzzle)
13. Wordle       (5-letter word puzzle)

 h. Help / Controls
 a. Enable ANSI color mode
 p. Enable Plain text mode (active)
 q. Exit
Select a game (1-13, h = help, a = ANSI, p = Plain, q = exit): === MASTERMIND ===
Guess 4 colors (1-6) in 10 tries  |  q = menu
+--------------------------------+
| 1 . . . . .                    |
| 2 . . . . .                    |
| 3 . . . . .                    |
| 4 . . . . .                    |
| 5 . . . . .                    |
| 6 . . . . .                    |
| 7 . . . . .                    |
| 8 . . . . .                    |
| 9 . . . . .                    |
| 10. . . . .                    |
+--------------------------------+
Enter 4 colors (1-6, or q = menu): +--------------------------------+
| 1 . 2 4 1 6   B:4  C:0         |
| 2 . . . . .                    |
| 3 . . . . .                    |
| 4 . . . . .                    |
| 5 . . . . .                    |
| 6 . . . . .                    |
| 7 . . . . .                    |
| 8 . . . . .                    |
| 9 . . . . .                    |
| 10. . . . .                    |
+--------------------------------+
Solved!
=== MEMOBITS MINI GAMES ===
13 classic console games in one terminal suite

 1. Battleship   (10x10 fleet vs hunting AI)
 2. Blackjack    (21 vs dealer, seeded deck)
 3. Connect-4    (vs depth-4 minimax AI)
 4. 2048         (4x4 sliding tile puzzle)
 5. Hangman      (word guessing)
 6. Mastermind   (4-color code breaking)
 7. Minesweeper  (8x8 minefield)
 8. Roguelike    (10x10 dungeon crawl)
 9. Snake        (8x6 arena)
10. Sokoban      (8x8 box-pushing puzzle)
11. Sudoku       (9x9 number puzzle)
12. Tetris       (falling block puzzle)
13. Wordle       (5-letter word puzzle)

 h. Help / Controls
 a. Enable ANSI color mode
 p. Enable Plain text mode (active)
 q. Exit
Select a game (1-13, h = help, a = ANSI, p = Plain, q = exit): Goodbye!
Result: i32(0)
```
