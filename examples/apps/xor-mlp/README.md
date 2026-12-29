# XOR multilayer perceptron

This example trains a `2 -> 3 -> 1` multilayer perceptron with sigmoid activations on the 2-input XOR truth table using pure Memobits floating-point arithmetic, deterministic PRNG weight initialization, and `core::ops` vector arithmetic.

- [src/prng.mb](src/prng.mb): `Xorshift32` PRNG using `^`, `<<`, `>>`, and `as f64` normalization.
- [src/vec.mb](src/vec.mb): `Vec2` and `Vec3` with `core::ops::{Add, Sub, Mul}`, `sum`, `dup`, `vec2_splat`, and `vec3_splat`.
- [src/mlp.mb](src/mlp.mb): `2 -> 3 -> 1` `Mlp` with `sigmoid`, `dsigmoid`, higher-order `borrow fn(f64) -> f64` activation mapping, `loop epoch in 0..epochs`, and `share Mlp` backpropagation updates.
- [src/main.mb](src/main.mb): `main() -> i32 ! Error` trains the network and returns the count of correctly classified XOR inputs (`Ok(4)`).

The [project manifest](project.toml) loads [portable Core](../../../crates/memobits-core/portable) as a source dependency. The sigmoid calls `portable::exp` through `mlp::exp_f64`. Both branches use a nonpositive exponent so large inputs saturate without overflowing the exponential.

Run from the repository root:

```sh
cargo run -p memobits-cli -- run --project examples/apps/xor-mlp/project.toml
cargo run -p memobits-cli -- build --core --project examples/apps/xor-mlp/project.toml
cargo run -p memobits-cli -- run examples/apps/xor-mlp/target/cli/xor-mlp.wasm
```

## Tests

`test fn` items verify PRNG determinism, `Vec2`/`Vec3` operators and helpers, `sigmoid`/`dsigmoid` properties, saturation at extreme inputs, and full XOR convergence.

```sh
cargo run -p memobits-cli -- test --project examples/apps/xor-mlp/project.toml
```

The report ends with:

```text
test result: ok. 5 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr:

```text
Result: Ok(i32(4))
```
