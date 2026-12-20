# matrix-lu

Partial-pivoting Doolittle LU decomposition (`PA = LU`), determinant, linear system solver (`Ax = b`), and matrix inversion over dense row-major `f64` matrices.

Features exercised: `List<f64>` / `List<u32>`, payload-free enum `LuStatus`, derived error `MatrixError: Error`, `T ?! E` (`decompose`, `solve`, `invert`), `is_some`/`is_none`/`is_ok`/`is_err`, `Box<LuFactor>`, closures (`map_elements`), `const` arrays, numeric suffixes, and `write_str` with float interpolation. Verified against known exact rational inverses (including the 4x4 Hilbert matrix).

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/matrix-lu/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/matrix-lu/project.toml
cargo run -p memobits-cli -- run examples/apps/matrix-lu/target/cli/matrix-lu.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/matrix-lu/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 13 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
A (3x3):
  [  0.0000   2.0000   1.0000]
  [  1.0000  -2.0000  -3.0000]
  [ -1.0000   1.0000   2.0000]
L (3x3):
  [  1.0000   0.0000   0.0000]
  [  0.0000   1.0000   0.0000]
  [ -1.0000  -0.5000   1.0000]
U (3x3):
  [  1.0000  -2.0000  -3.0000]
  [  0.0000   2.0000   1.0000]
  [  0.0000   0.0000  -0.5000]
det(A) = 1.0000, swaps = 1, ||PA - LU||_max = 0.00
A^-1 (3x3):
  [ -1.0000  -3.0000  -4.0000]
  [  1.0000   1.0000   1.0000]
  [ -1.0000  -2.0000  -2.0000]
||A * A^-1 - I||_max = 0.00
x (Ax=b): [-14.0000, 5.0000, -6.0000]
||Ax - b||_max = 0.00
Hilbert(4): det = 0.0000001653, ||H * H^-1 - I||_max = 0.00
Singular 3x3: status = singular, det = 0.0000
Result: Ok(i32(0))
```
