# Interactive Wordle

This experimental example plays Wordle on standard input and output. The target
word is fixed to `CRANE` so the game is deterministic. Each line typed is one
guess: exactly five ASCII letters (case-insensitive). Feedback follows the
standard two-pass rule, so repeated letters are not overcounted.

- [src/wordle.mb](src/wordle.mb): `GuessResult` enum, `evaluate_guess` (two-pass
  scoring over `array<u32, 5>`), `all_exact`, `to_upper`, and `parse_guess`
  returning `array<u32, 5>?`.
- [src/main.mb](src/main.mb): the interactive loop using `read_scalar` and
  `write_scalar` from `memobits:console`, a line reader that handles CR/LF and
  EOF, and a `write_text` helper for prompts.

Feedback letters: `G` exact position, `Y` letter present elsewhere, `-` letter
absent. The game ends after a win (returns the attempt count), after six wrong
guesses (returns `-1`), or at end of input (returns `0`).

Run from the repository root, feeding guesses on stdin:

```sh
printf 'trace\ncrane\n' | cargo run -p memobits-cli -- run --project examples/games/wordle/project.toml
cargo run -p memobits-cli -- build --project examples/games/wordle/project.toml
printf 'trace\ncrane\n' | cargo run -p memobits-cli -- run examples/games/wordle/target/memobits/app.wasm --project examples/games/wordle/project.toml
```

The `--project` flag is required for the Wasm run because the program imports
`memobits:console` host functions declared in `project.toml`
(`[host] profile = "cli"`). Without a manifest, the artifact is rejected with
`unsupported WebAssembly import`. This is the same setup as
[examples/apps/text-io](../../apps/text-io/README.md).

Current limits: guesses are ASCII only, the target is fixed, and there is no
dictionary check or colored output. Input longer than 16 scalars is counted but
rejected as an invalid guess.

## Tests

`test fn` items cover exact matches, mixed Present/Absent feedback, duplicate
letters, and guess parsing.

```sh
cargo run -p memobits-cli -- test --project examples/games/wordle/project.toml
```

The report ends with:

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

The documented run has no stdin input, so the program sees end of input at the
first prompt, prints the stop message, and returns `0`. Source and standalone
Wasm runs print exactly the following on stdout, with empty stderr:

```text
Enter 5-letter guess: EOF: game stopped.
Result: i32(0)
```
