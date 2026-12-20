# Neuro-evolution arena

This example runs an interactive arena over standard input and standard output.
Six agents each carry a tiny `2 -> 2 -> 2` multilayer perceptron with 12 `f64`
weights. Each tick, an agent reads the normalized offset to the food, runs the
network, and steps one cell on the 8x8 grid. Agents earn proximity points while
they are near the food and a bonus when they reach it. At the end of each
30-tick generation, the best agent keeps its weights and the others copy and
mutate them with a fixed-seed xorshift32 PRNG.

- [src/arena.mb](src/arena.mb): `Agent` and `Arena` records, the `mlp_forward`
  pass, `mutate_agent` (xorshift32 mutation), `tick_arena`, `evolve_arena`
  (elitist selection), and the `test fn` checks.
- [src/main.mb](src/main.mb): the stdin/stdout command loop built on the
  `memobits:console` host imports `read_scalar`, `write_scalar` and `write_str`, with
  `[host.cli]` in [project.toml](project.toml). `main() -> i32`
  returns the generation count.

Commands (recognized by their first letter, the argument follows the word):

- `step N`: advance N ticks (default 1, capped at 1000) and print the status.
- `watch`: print the grid. `F` is food, digits are agent indices, `.` is empty.
- `inspect ID`: print one agent's position, fitness, and weights times 100.
- `reset`: start over from the fixed seed.
- `quit`: exit. End of input also exits cleanly.

Limits: the arena has no crossover, the population size and grid size are fixed
by literal array types, and command words are not validated beyond their first
letter.

Run from the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/apps/neuro-arena/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/neuro-arena/project.toml
cargo run -p memobits-cli -- run examples/apps/neuro-arena/target/cli/neuro-arena.wasm --allow console
```

Feed a scripted session through a pipe to drive the arena:

```sh
printf 'step 300\ninspect 1\nquit\n' | cargo run -p memobits-cli -- run --project examples/apps/neuro-arena/project.toml --allow console
```

Without stdin input (for example `< /dev/null`) the arena sees end of input at
once and exits cleanly.

## Tests

`test fn` items check the MLP forward pass (identity weights map the offset
through clamped hidden units to the expected outputs and directions) and the
xorshift32 mutation (deterministic, changes some weights, and keeps every change
within `MUT_SCALE`).

```sh
cargo run -p memobits-cli -- test --project examples/apps/neuro-arena/project.toml --allow console
```

The report ends with:

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

The documented run has no stdin input, so the arena immediately sees end of
input. Source, standalone Wasm, and explicit Wasmtime runs print exactly the
following on stdout, with empty stderr:

```text
Neuro-evolution arena: 6 agents forage on an 8x8 grid.
Commands: step N, watch, inspect ID, reset, quit
arena> 
EOF
Result: i32(0)
```
