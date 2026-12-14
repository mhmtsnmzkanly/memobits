# Memobits Mini Games

A unified CLI console application hosting all 13 interactive Memobits mini games behind a central selection menu, shared console/input/PRNG utilities, and one `project.toml` manifest.

## Running the application

From the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/apps/mini-games/project.toml
cargo run -p memobits-cli -- build --project examples/apps/mini-games/project.toml
cargo run -p memobits-cli -- run examples/apps/mini-games/target/memobits/app.wasm --project examples/apps/mini-games/project.toml
```

Or using a prebuilt `target/debug/mb` binary:

```sh
target/debug/mb run --project examples/apps/mini-games/project.toml
```

## Selecting games and returning to the menu

At the central menu:

- Enter `1` through `13` to launch a game.
- Enter `h` or `?` to view help and return-to-menu controls.
- Enter `p` to toggle between **ANSI color mode** (default) and **Plain text mode**.
- Enter `q` or `0` (or close stdin / EOF) to exit the application.

### ANSI and plain output modes

The Memobits CLI host profile (`memobits:console`) provides `read_scalar` and `write_scalar` without `isatty` or environment-variable APIs, so automatic terminal detection is not available. By default, `Ui::ansi()` emits ANSI SGR color/bold sequences (`ESC[0;...m`) and cursor positioning (`ESC[row;colH`, `ESC[2J`, `ESC[0J`) for modern interactive terminals. When redirecting output or using a non-ANSI terminal, enter `p` at the central menu to switch to `Ui::plain()` mode, which disables all ANSI escape sequences and prints plain text frames sequentially.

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
4. Run `mb fmt --project examples/apps/mini-games/project.toml`, `mb check --project examples/apps/mini-games/project.toml`, and `mb test --project examples/apps/mini-games/project.toml`.

## Tests

Run all unit tests (game rules, AI, menu parsing, and shared utilities):

```sh
cargo run -p memobits-cli -- test --project examples/apps/mini-games/project.toml
```

```text
test result: ok. 58 passed; 0 failed; 0 filtered out
```

## Expected output

With empty stdin (`< /dev/null`), the application clears the screen, renders the colored central menu, reads EOF, and exits cleanly:

```text
[2J[H[0;1;96m=== MEMOBITS MINI GAMES ===[0m
[0;90m13 classic console games in one terminal suite[0m

[0;1;96m 1.[0m [0;1;97mBattleship   [0m[0;90m(10x10 fleet vs hunting AI)[0m
[0;1;96m 2.[0m [0;1;97mBlackjack    [0m[0;90m(21 vs dealer, seeded deck)[0m
[0;1;96m 3.[0m [0;1;97mConnect-4    [0m[0;90m(vs depth-4 minimax AI)[0m
[0;1;96m 4.[0m [0;1;97m2048         [0m[0;90m(4x4 sliding tile puzzle)[0m
[0;1;96m 5.[0m [0;1;97mHangman      [0m[0;90m(word guessing)[0m
[0;1;96m 6.[0m [0;1;97mMastermind   [0m[0;90m(4-color code breaking)[0m
[0;1;96m 7.[0m [0;1;97mMinesweeper  [0m[0;90m(8x8 minefield)[0m
[0;1;96m 8.[0m [0;1;97mRoguelike    [0m[0;90m(10x10 dungeon crawl)[0m
[0;1;96m 9.[0m [0;1;97mSnake        [0m[0;90m(8x6 arena)[0m
[0;1;96m10.[0m [0;1;97mSokoban      [0m[0;90m(8x8 box-pushing puzzle)[0m
[0;1;96m11.[0m [0;1;97mSudoku       [0m[0;90m(9x9 number puzzle)[0m
[0;1;96m12.[0m [0;1;97mTetris       [0m[0;90m(falling block puzzle)[0m
[0;1;96m13.[0m [0;1;97mWordle       [0m[0;90m(5-letter word puzzle)[0m

[0;1;93m h.[0m Help / Controls
[0;1;95m p.[0m Plain text mode (currently ANSI color)
[0;1;91m q.[0m Exit
[0;1;97mSelect a game (1-13, h = help, p = mode, q = exit): [0m
[0;36mGoodbye![0m
Result: i32(0)
```

## Sample session

Invalid input (`99`), help (`h` + Enter), solving Mastermind (`6` -> `2416`), returning to the menu, and exiting (`q`):

```stdin
99
h

6
2416
q
```

```text
[2J[H[0;1;96m=== MEMOBITS MINI GAMES ===[0m
[0;90m13 classic console games in one terminal suite[0m

[0;1;96m 1.[0m [0;1;97mBattleship   [0m[0;90m(10x10 fleet vs hunting AI)[0m
[0;1;96m 2.[0m [0;1;97mBlackjack    [0m[0;90m(21 vs dealer, seeded deck)[0m
[0;1;96m 3.[0m [0;1;97mConnect-4    [0m[0;90m(vs depth-4 minimax AI)[0m
[0;1;96m 4.[0m [0;1;97m2048         [0m[0;90m(4x4 sliding tile puzzle)[0m
[0;1;96m 5.[0m [0;1;97mHangman      [0m[0;90m(word guessing)[0m
[0;1;96m 6.[0m [0;1;97mMastermind   [0m[0;90m(4-color code breaking)[0m
[0;1;96m 7.[0m [0;1;97mMinesweeper  [0m[0;90m(8x8 minefield)[0m
[0;1;96m 8.[0m [0;1;97mRoguelike    [0m[0;90m(10x10 dungeon crawl)[0m
[0;1;96m 9.[0m [0;1;97mSnake        [0m[0;90m(8x6 arena)[0m
[0;1;96m10.[0m [0;1;97mSokoban      [0m[0;90m(8x8 box-pushing puzzle)[0m
[0;1;96m11.[0m [0;1;97mSudoku       [0m[0;90m(9x9 number puzzle)[0m
[0;1;96m12.[0m [0;1;97mTetris       [0m[0;90m(falling block puzzle)[0m
[0;1;96m13.[0m [0;1;97mWordle       [0m[0;90m(5-letter word puzzle)[0m

[0;1;93m h.[0m Help / Controls
[0;1;95m p.[0m Plain text mode (currently ANSI color)
[0;1;91m q.[0m Exit
[0;1;97mSelect a game (1-13, h = help, p = mode, q = exit): [0m[2J[H[0;1;96m=== MEMOBITS MINI GAMES ===[0m
[0;90m13 classic console games in one terminal suite[0m

[0;1;96m 1.[0m [0;1;97mBattleship   [0m[0;90m(10x10 fleet vs hunting AI)[0m
[0;1;96m 2.[0m [0;1;97mBlackjack    [0m[0;90m(21 vs dealer, seeded deck)[0m
[0;1;96m 3.[0m [0;1;97mConnect-4    [0m[0;90m(vs depth-4 minimax AI)[0m
[0;1;96m 4.[0m [0;1;97m2048         [0m[0;90m(4x4 sliding tile puzzle)[0m
[0;1;96m 5.[0m [0;1;97mHangman      [0m[0;90m(word guessing)[0m
[0;1;96m 6.[0m [0;1;97mMastermind   [0m[0;90m(4-color code breaking)[0m
[0;1;96m 7.[0m [0;1;97mMinesweeper  [0m[0;90m(8x8 minefield)[0m
[0;1;96m 8.[0m [0;1;97mRoguelike    [0m[0;90m(10x10 dungeon crawl)[0m
[0;1;96m 9.[0m [0;1;97mSnake        [0m[0;90m(8x6 arena)[0m
[0;1;96m10.[0m [0;1;97mSokoban      [0m[0;90m(8x8 box-pushing puzzle)[0m
[0;1;96m11.[0m [0;1;97mSudoku       [0m[0;90m(9x9 number puzzle)[0m
[0;1;96m12.[0m [0;1;97mTetris       [0m[0;90m(falling block puzzle)[0m
[0;1;96m13.[0m [0;1;97mWordle       [0m[0;90m(5-letter word puzzle)[0m

[0;1;93m h.[0m Help / Controls
[0;1;95m p.[0m Plain text mode (currently ANSI color)
[0;1;91m q.[0m Exit
[0;1;91mInvalid selection. Enter 1-13, h for help, p for mode, or q to exit.[0m
[0;1;97mSelect a game (1-13, h = help, p = mode, q = exit): [0m[2J[H[0;1;96m--- Mini Games Help ---[0m
[0;90mControls and return-to-menu guide[0m

[0;36mEnter 1-13 to launch a game, h for help, p for ANSI/Plain mode, or q / 0 to exit.[0m
Return to this menu at any time during a game:
[0;1;93m  * Hangman: [0menter 0
[0;1;96m  * All other games: [0menter q
[0;90mEach game starts with a fresh board/state on every launch.[0m
[0;1;97mPress Enter to return to menu...[0m[2J[H[0;1;96m=== MEMOBITS MINI GAMES ===[0m
[0;90m13 classic console games in one terminal suite[0m

[0;1;96m 1.[0m [0;1;97mBattleship   [0m[0;90m(10x10 fleet vs hunting AI)[0m
[0;1;96m 2.[0m [0;1;97mBlackjack    [0m[0;90m(21 vs dealer, seeded deck)[0m
[0;1;96m 3.[0m [0;1;97mConnect-4    [0m[0;90m(vs depth-4 minimax AI)[0m
[0;1;96m 4.[0m [0;1;97m2048         [0m[0;90m(4x4 sliding tile puzzle)[0m
[0;1;96m 5.[0m [0;1;97mHangman      [0m[0;90m(word guessing)[0m
[0;1;96m 6.[0m [0;1;97mMastermind   [0m[0;90m(4-color code breaking)[0m
[0;1;96m 7.[0m [0;1;97mMinesweeper  [0m[0;90m(8x8 minefield)[0m
[0;1;96m 8.[0m [0;1;97mRoguelike    [0m[0;90m(10x10 dungeon crawl)[0m
[0;1;96m 9.[0m [0;1;97mSnake        [0m[0;90m(8x6 arena)[0m
[0;1;96m10.[0m [0;1;97mSokoban      [0m[0;90m(8x8 box-pushing puzzle)[0m
[0;1;96m11.[0m [0;1;97mSudoku       [0m[0;90m(9x9 number puzzle)[0m
[0;1;96m12.[0m [0;1;97mTetris       [0m[0;90m(falling block puzzle)[0m
[0;1;96m13.[0m [0;1;97mWordle       [0m[0;90m(5-letter word puzzle)[0m

[0;1;93m h.[0m Help / Controls
[0;1;95m p.[0m Plain text mode (currently ANSI color)
[0;1;91m q.[0m Exit
[0;1;97mSelect a game (1-13, h = help, p = mode, q = exit): [0m[2J[H[0;1;96m=== MASTERMIND ===[0m
[0;90mGuess 4 colors (1-6) in 10 tries  |  q = menu[0m
[4;1H[0;34m+--------------------------------+[5;1H|[0;39m [0;90m1[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[6;1H|[0;39m [0;90m2[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[7;1H|[0;39m [0;90m3[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[8;1H|[0;39m [0;90m4[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[9;1H|[0;39m [0;90m5[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[10;1H|[0;39m [0;90m6[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[11;1H|[0;39m [0;90m7[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[12;1H|[0;39m [0;90m8[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[13;1H|[0;39m [0;90m9[0;39m [0;90m.[0;39m [0;90m. . . .[0;39m                    [0;34m|[14;1H|[0;39m [0;90m10.[0;39m [0;90m. . . .[0;39m                    [0;34m|[15;1H+--------------------------------+[0m[17;1H[0J[0;1;97mEnter 4 colors (1-6, or q = menu): [0m[5;7H[0;1;92m2[0;39m [0;1;94m4[0;39m [0;1;91m1[0;39m [0;1;96m6[5;17H[0;1;92mB:4[5;22H[0;1;93mC:0[0m[17;1H[0J[0;1;92mSolved![0m
[2J[H[0;1;96m=== MEMOBITS MINI GAMES ===[0m
[0;90m13 classic console games in one terminal suite[0m

[0;1;96m 1.[0m [0;1;97mBattleship   [0m[0;90m(10x10 fleet vs hunting AI)[0m
[0;1;96m 2.[0m [0;1;97mBlackjack    [0m[0;90m(21 vs dealer, seeded deck)[0m
[0;1;96m 3.[0m [0;1;97mConnect-4    [0m[0;90m(vs depth-4 minimax AI)[0m
[0;1;96m 4.[0m [0;1;97m2048         [0m[0;90m(4x4 sliding tile puzzle)[0m
[0;1;96m 5.[0m [0;1;97mHangman      [0m[0;90m(word guessing)[0m
[0;1;96m 6.[0m [0;1;97mMastermind   [0m[0;90m(4-color code breaking)[0m
[0;1;96m 7.[0m [0;1;97mMinesweeper  [0m[0;90m(8x8 minefield)[0m
[0;1;96m 8.[0m [0;1;97mRoguelike    [0m[0;90m(10x10 dungeon crawl)[0m
[0;1;96m 9.[0m [0;1;97mSnake        [0m[0;90m(8x6 arena)[0m
[0;1;96m10.[0m [0;1;97mSokoban      [0m[0;90m(8x8 box-pushing puzzle)[0m
[0;1;96m11.[0m [0;1;97mSudoku       [0m[0;90m(9x9 number puzzle)[0m
[0;1;96m12.[0m [0;1;97mTetris       [0m[0;90m(falling block puzzle)[0m
[0;1;96m13.[0m [0;1;97mWordle       [0m[0;90m(5-letter word puzzle)[0m

[0;1;93m h.[0m Help / Controls
[0;1;95m p.[0m Plain text mode (currently ANSI color)
[0;1;91m q.[0m Exit
[0;1;97mSelect a game (1-13, h = help, p = mode, q = exit): [0m[0;36mGoodbye![0m
Result: i32(0)
```
