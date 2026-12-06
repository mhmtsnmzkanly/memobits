# Interactive Blackjack

An interactive game of Blackjack (21) against the dealer for the
`[host] profile = "cli"` host. The deck has 52 ranks (four of each rank 1 to 13,
with ace = 1) and no suits, since suits do not change the score. It is shuffled
with Fisher-Yates driven by a xorshift32 generator and a fixed seed, so every run
deals the same cards.

- [src/deck.mb](src/deck.mb): `new_shuffled_deck` builds and shuffles the deck
  into a `List<u8>`, and `count_rank` counts cards of one rank. Its `test fn`
  checks cover the deck size and the number of aces.
- [src/blackjack.mb](src/blackjack.mb): the rules. `hand_value` scores a hand
  with aces counted as 1 or 11, `is_bust` detects totals above 21, and `settle`
  decides the round. Its `test fn` checks cover soft and hard aces, face cards,
  bust detection, and the outcomes.
- [src/main.mb](src/main.mb): the terminal loop. It deals two cards each, shows
  the dealer's first card hidden, reads `h` (hit) or `s` (stand) from standard
  input, and then plays the dealer, who draws to 17 or more. It prints both hands
  and the result.

Behavior notes:

- Input is read one line at a time. The first non-blank character is the action,
  uppercase `H` and `S` are accepted, and anything else is rejected without a
  penalty.
- There is no betting, no natural-blackjack payout, and no second round. The
  program plays one round and returns `2` for a player win, `1` for a push, and
  `0` for a dealer win or when input ends early.
- The dealer stands on every total of 17 or more, including soft 17.
- If the deck ever runs out, a missing card is skipped. With 52 cards and a
  fixed seed this cannot happen in a single round.

Run from the repository root. Input is read from standard input, so pipe or
redirect a file of actions, one per line:

```sh
printf 's\n' | cargo run -p memobits-cli -- run --project examples/games/blackjack/project.toml
cargo run -p memobits-cli -- build --project examples/games/blackjack/project.toml
cargo run -p memobits-cli -- run examples/games/blackjack/target/memobits/app.wasm --project examples/games/blackjack/project.toml < actions.txt
```

Because the program is interactive, the standalone Wasm artifact also needs the
project manifest for its CLI host imports (as `hangman` does).

## Tests

`test fn` items in `src/deck.mb` and `src/blackjack.mb` cover the deck size and
ace count, ace scoring, face cards, bust detection, and round outcomes.

```sh
cargo run -p memobits-cli -- test --project examples/games/blackjack/project.toml
```

The report ends with:

```text
test result: ok. 6 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the game deals the opening hands, prompts
once, and stops cleanly:

```text
Player: 2 8 (total 10)
Dealer: ?? K
Action (h = hit, s = stand): 
Input ended before the round finished.
Result: i32(0)
```
