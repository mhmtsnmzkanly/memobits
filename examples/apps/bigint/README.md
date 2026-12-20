# bigint

Arbitrary-precision signed integer calculator (`BigInt` in base `1_000_000_000`
limbs, fast-doubling `fib(n)`, `factorial(n)`, `pow`, `gcd`, and a
recursive-descent expression evaluator).

Features exercised: `List<u32>` with `List::insert` / `pop`, enums (`Sign`,
`Ord`, `TokKind`), derived error `CalcError: Error`, `T ?! E` (`eval_line`),
`is_ok` / `is_err` / `is_some` / `is_none`, `replace`, `const` array
(`SMALL_FACT`), `char as u32` lexer, numeric suffixes, `{limb:09}` string
interpolation, and `write_str`.

## Modules

- `src/bigint.mb`: `BigInt` representation, comparison, `+`, `-`, `*`,
  long-division `div_rem`, decimal `parse`, and `to_string`.
- `src/math.mb`: `pow`, `factorial` (with `SMALL_FACT` const cache),
  fast-doubling `fib`, and Euclidean `gcd`.
- `src/calc.mb`: tokenizer (`char as u32`) and recursive-descent calculator
  (`+`, `-`, `*`, `/`, `%`, `^`, postfix `!`, parentheses, `fact`/`fib`/`gcd`/`pow`/`abs`,
  and `#` comments via `BigInt ?! CalcError`).
- `src/main.mb`: evaluates `50!`, `100!`, `fib(1000)`, `2^256 - 1`, `gcd`,
  compound expressions, division-by-zero handling, and comment lines.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/bigint/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/bigint/project.toml
cargo run -p memobits-cli -- run examples/apps/bigint/target/cli/bigint.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/bigint/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
50! = 30414093201713378043612608166064768844377641568960512000000000000
100! = 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000
fib(1000) = 43466557686937456435688527675040625802564660517371780402481729089536555417949051890403879840079255169295922593080322634775209689623239873322471161642996440906533187938298969649928516003704476137795166849228875
2^256 - 1 = 115792089237316195423570985008687907853269984665640564039457584007913129639935
gcd(fact(12), fib(24)) = 2016
(12345678901234567890 * 98765432109876543210) + 5! = 1219326311370217952237463801111263527020
100 / (5 - 5) = error(code=10, pos=0)
# comment only = (empty)
Result: Ok(i32(0))
```
