# Interactive Mastermind

This example plays Mastermind over standard input and standard output. The
secret code is fixed at `2 4 1 6`, so runs are deterministic. A guess is four
color digits from `1` to `6`; any other input character is skipped, so
`2,4 1 6` and `2416` are read the same way. The game ends when the code is
solved, after 10 tries, or when input ends.

- [src/game.mb](src/game.mb): `ColorCode = array<u8, 4>`, the `Feedback`
  record, `score_guess` (bulls first, then cows with each position used at most
  once), and the `test fn` checks.
- [src/main.mb](src/main.mb): the stdin/stdout loop built on the `memobits:console`
  host imports `read_scalar` and `write_scalar`, with `[host] profile = "cli"`
  in [project.toml](project.toml). `main() -> i32` returns the number of tries
  used.

Scoring: a bull is a position where the guess and the secret hold the same
color. A cow is a guess color that matches a secret color at another position,
and each secret position can be matched only once.

Run from the repository root with input redirected from a file or pipe:

```sh
printf '2416\n' | cargo run -p memobits-cli -- run --project examples/games/mastermind/project.toml
cargo run -p memobits-cli -- build --project examples/games/mastermind/project.toml
cargo run -p memobits-cli -- run examples/games/mastermind/target/memobits/app.wasm --project examples/games/mastermind/project.toml
```

Without stdin input (for example `< /dev/null`) the game sees end of input at
once and exits cleanly.

## Tests

`test fn` items check the bulls and cows scoring for a mixed guess, an exact
win, repeated colors that are matched only once, and digit parsing.

```sh
cargo run -p memobits-cli -- test --project examples/games/mastermind/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

The documented run has no stdin input, so the game immediately sees end of
input. Source, standalone Wasm, and Wasmtime `exec` runs print exactly the
following on stdout, with empty stderr:

```text
Mastermind: guess the 4 colors (1-6). You have 10 tries.
Enter 4 colors (1-6): 
Input ended.
Result: i32(0)
```
