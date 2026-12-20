# Genetic string evolver

An interactive genetic algorithm for the `[host.cli]` host. The
player types a target string, and a population of random printable ASCII
strings (bytes 32 through 126) evolves toward it. Each progress line shows the
best individual of the generation and its fitness, the number of positions that
match the target. `count_matches` uses `loop i, expected in target` to compare each byte at its original index.

- [src/evolver.mb](src/evolver.mb): the `Individual` and `Population` types, a
  fixed-seed `Xorshift32` generator, `evaluate_fitness`, `mutate_genes`,
  single-point `crossover`, tournament selection, and `crossover_and_mutate`
  (one generation with elitism). It also holds the `test fn` checks.
- [src/main.mb](src/main.mb): the terminal loop. It reads the target line,
  evolves the population, prints each improvement, and returns `0` when the
  target is reached, or `1` when the 500-generation limit is hit.

Behavior notes:

- The PRNG seed is fixed, so the same target always produces the same
  generations. Only the target text changes the output.
- Prompts use `write_str`. Target input keeps printable ASCII scalars and drops everything else,
  including the carriage return of CRLF line endings. Targets are capped at 24
  characters.
- An empty line, or end of input before any target, uses the default target
  `memobits`.
- The population has 64 individuals and each gene mutates with a 3% chance per
  generation.

Run from the repository root:

```sh
printf 'Hello\n' | cargo run -p memobits-cli -- run --project examples/apps/genetic-vm/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/genetic-vm/project.toml
cargo run -p memobits-cli -- run examples/apps/genetic-vm/target/cli/genetic-vm.wasm --allow console < /dev/null
```

Run the standalone Wasm artifact with `--allow console` to grant console access.

## Tests

`test fn` items in `src/evolver.mb` cover fitness scoring on an exact match, a
single mismatch, and a full mismatch, and mutation at rate `0` (no change) and
rate `1000` (every gene changes).

```sh
cargo run -p memobits-cli -- test --project examples/apps/genetic-vm/project.toml --allow console
```

The report ends with:

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the program falls back to the default
target and reaches it at generation 89:

```text
Target string: 
Using default target 'memobits'.
Generation 0: best 'R_>6ei$.' fitness 1/8
Generation 8: best 'w:>6bicL' fitness 2/8
Generation 13: best 'y>@_bitL' fitness 3/8
Generation 18: best ';:@_bits' fitness 4/8
Generation 34: best 'z:cobits' fitness 5/8
Generation 44: best 'z:mobits' fitness 6/8
Generation 77: best 'Femobits' fitness 7/8
Generation 89: best 'memobits' fitness 8/8
Target reached at generation 89.
Result: i32(0)
```
