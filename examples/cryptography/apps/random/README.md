# Seeded generators and host randomness

The [generator library](../../libraries/random/README.md) supplies repeatable
test data. The CLI prints the first seeded values and checks a property that
deliberately fails for multiples of four. Never use those streams for secrets.

Run from the repository root. Granting `random` adds one independently
obtained host sample before the deterministic lines. The app returns 1 if
that granted request fails. It never substitutes a seeded value for a host sample.

```sh
p=examples/cryptography/apps/random/project.toml
mb run --project "$p" --allow console
mb run --project "$p" --allow console,random
```

## Tests

Check both denial and grant of optional random access.

```sh
mb test --project examples/cryptography/apps/random/project.toml --allow console
mb test --project examples/cryptography/apps/random/project.toml --allow console,random
```

```text
test result: ok. 2 passed; 0 failed; 0 filtered out
```

## Expected output

With console alone the demo prints

```text
xorshift32: 270369
pcg32: 2707161783
failures: 15
sorted first: 1
sorted last: 9
Result: Ok(i32(42))
```
