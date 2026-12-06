# Interactive hangman

An interactive ASCII hangman game for the `[host] profile = "cli"` host. The
secret word is the fixed word `memobits`, so the game is deterministic. The
player has six mistakes. Each line of input is read, its first non-blank
character is taken as the guess, and everything else on the line is ignored.

- [src/hangman.mb](src/hangman.mb): the `HangmanGame` state (`List<u32>` secret
  scalars, `List<bool>` reveal mask, `List<u32>` tried letters, mistake
  counters) with pure rules: `new_game`, `has_tried`, `guess_letter`,
  `is_game_won`, `is_game_lost`, and the `test fn` checks.
- [src/main.mb](src/main.mb): the terminal loop. It reads scalars with
  `read_scalar`, writes them with `write_scalar`, draws the gallows, and
  returns `1` when the word is won or `0` when the game is lost or input ends.

Behavior notes:

- Uppercase ASCII letters are folded to lowercase. Other characters are
  rejected without a penalty.
- Repeating a letter that was already tried is reported without a penalty.
- End of input (EOF) ends the game cleanly with `Result: i32(0)`.

Run from the repository root. Input is read from standard input, so pipe or
redirect a file of guesses, one per line:

```sh
printf 'm\nz\nt\n' | cargo run -p memobits-cli -- run --project examples/games/hangman/project.toml
cargo run -p memobits-cli -- build --project examples/games/hangman/project.toml
cargo run -p memobits-cli -- run examples/games/hangman/target/memobits/app.wasm --project examples/games/hangman/project.toml < guesses.txt
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `text-io` does).

## Tests

`test fn` items in `src/hangman.mb` cover a correct guess revealing every
matching position, a miss costing one mistake, the win state after all eight
letters are revealed, and the loss state after six misses.

```sh
cargo run -p memobits-cli -- test --project examples/games/hangman/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the game draws the initial board, prompts
once, and stops cleanly:

```text
  +---+
  |   |
      |
      |
      |
=========
_ _ _ _ _ _ _ _ 
Guess a letter: 
Input ended before the game finished.
Result: i32(0)
```
