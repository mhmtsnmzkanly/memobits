# nbody

Deterministic 3D fixed-point (Q43.20 `i64`) N-body gravitational simulation using softened Newtonian pairwise forces and Symplectic Euler / Velocity Verlet integration.

Features exercised: `List<T>` (`push`, `insert`, `remove`), `Box<T>` (boxed `SimConfig` and recursive `SnapshotNode` energy history chain), `core::ops` (`Add`, `Sub`, `AddAssign`, `SubAssign`, `PartialEq` on `Vec3`), payload-free enums (`BodyKind`, `Integrator`), derived error `SimError` and `T ?! E` (`u32 ?! SimError`, `Body ?! SimError`) with `is_ok`/`is_err`/`is_some`/`is_none`, closures (`var fn() -> i64` jitter PRNG and `borrow fn(borrow Body) -> bool` filter), `const` parameter arrays, `char as u32`, integer `checked_*` methods, numeric suffixes, and `write_str` with string interpolation.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/nbody/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/nbody/project.toml
cargo run -p memobits-cli -- run examples/apps/nbody/target/cli/nbody.wasm --allow console
```

The formatter rounds the fractional remainder separately, including carry into the whole part at both ends of the signed range.

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/nbody/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 17 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
nbody fixed-point Q43.20 (Velocity Verlet, dt=1/128)
step=   0 n=7 KE=0.401 PE=-0.802 E=-0.401 Lz=0.947
+---------------------------------+
|                                 |
|                                 |
|                                 |
|                                 |
|                .                |
|                                 |
|   d      b     *  a     c       |
|                                 |
|                                 |
|                .                |
|                                 |
|                                 |
|                                 |
+---------------------------------+
step=  96 n=7 KE=0.392 PE=-0.793 E=-0.401 Lz=0.947
step= 192 n=7 KE=0.392 PE=-0.793 E=-0.401 Lz=0.947
step= 288 n=7 KE=0.395 PE=-0.797 E=-0.401 Lz=0.947
step= 384 n=7 KE=0.394 PE=-0.795 E=-0.401 Lz=0.947
+---------------------------------+
|                                 |
|                                 |
|                                 |
|                c                |
|                    .            |
|                a                |
|                *   .b           |
|                                 |
|                                 |
|                                 |
|         d                       |
|                                 |
|                                 |
+---------------------------------+
summary: snapshots=5 inner=5 ejected=0 |dE|=0.000
Result: Ok(i32(0))
```
