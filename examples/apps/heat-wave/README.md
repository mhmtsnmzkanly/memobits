# heat-wave

1D and 2D finite-difference solvers for the heat equation (FTCS) and wave equation (leapfrog with Taylor half-step startup), supporting Dirichlet, Neumann (insulated), and Periodic boundary conditions.

Features exercised: `List<T>` (`push`, `insert`, `remove`, `swap` double-buffering), `Box<T>` (boxed `SimParams` and recursive `HistoryNode` snapshot chain), closures (`borrow fn(...) -> f64` initializers), `T ?! E` (`check_stability`, `probe_2d` with `is_ok`, `is_err`, `is_some`, `is_none`), payload and unit enums (`Boundary`, `Equation`), `const` char lookup arrays (`HEAT_RAMP`, `WAVE_RAMP`), `char as u32`, numeric suffixes (`0u32`, `0.25f64`), and CLI `write_str` with float interpolation.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/heat-wave/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/heat-wave/project.toml
cargo run -p memobits-cli -- run examples/apps/heat-wave/target/cli/heat-wave.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/heat-wave/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 18 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
== 1D Heat Diffusion (Neumann insulated rod, N=21, r=0.40) ==
t= 0 [         ###         ]
   step= 0 min=0.000 max=10.000 center=10.000 sum=30.000
t= 6 [      .::---::.      ]
   step= 6 min=0.000 max=4.906 center=4.906 sum=30.000
t=24 [   .....:::::.....   ]
   step=24 min=0.344 max=2.662 center=2.662 sum=30.000

== 1D Wave Propagation (Dirichlet fixed ends, N=17, C=1.00) ==
t= 1 [......+^^^+......]
   step= 1 min=0.000 max=0.500 center=0.500 sum=2.000
t= 8 [.................]
   step= 8 min=0.000 max=0.000 center=0.000 sum=0.000
t=16 [.......~v~.......]
   step=16 min=-1.000 max=0.000 center=-1.000 sum=-2.000
t=32 [.......^#^.......]
   step=32 min=0.000 max=1.000 center=1.000 sum=2.000

== 2D Heat Plate (Neumann 13x7, r=0.20, dynamic HeatSources) ==
2D Heat t=16 (center heater active, corner removed at t=9):
+-------------+
|........     |
|.........    |
|.....:-:.    |
|  ..:-#-..   |
|   ..:-:.    |
|    .....    |
|     ...     |
+-------------+
   step=16 min=0.028 max=16.710 center=16.710 sum=160.000
  probe(6,3)=16.710

== 2D Wave Membrane (Dirichlet 13x7, C^2=0.40) ==
2D Wave t=6:
+-------------+
|.............|
|...+.~.~.+...|
|....-+.+-....|
|.............|
|....-+.+-....|
|...+.~.~.+...|
|.............|
+-------------+
   step= 6 min=-0.246 max=0.123 center=-0.039 sum=-0.745

summary: snapshots=9
Result: Ok(i32(0))
```
