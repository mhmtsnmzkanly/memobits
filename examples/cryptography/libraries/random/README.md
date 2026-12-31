# Reproducible generators

These [generators](src/rng.mb) are deterministic. Never use them for secrets.
The [random CLI](../../apps/random/README.md) imports this source package with
internal memory and requests host randomness separately.

- `Xorshift32::new(seed)` rejects the all-zero state. The shifts are 13, 17 and 5.
- `SplitMix64 { state: seed }` increments before mixing and returns a 64-bit word.
- `Pcg32::new(seed, seq)` uses reference XSH-RR seeding with the odd increment
  `(seq << 1) | 1`. The sequence selector uses its low 63 bits. `bounded(n)`
  requires a positive bound. `try_bounded(0)` returns `None` without advancing.

Call `next()` on a mutable generator. The [property harness](src/props.mb)
offers `check`, `first_failure`, Fisher-Yates `shuffle` and insertion `sort`.

## Tests

From the repository root, run reference sequences, invalid inputs, repeatability,
bounded draws and property checks.

```sh
mb test --project examples/cryptography/libraries/random/project.toml
```

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```
