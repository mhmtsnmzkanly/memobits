# sir-epidemic

Deterministic compartmental SIR and SEIR epidemic simulator using a 4th-order Runge-Kutta (RK4) ODE integrator and timed non-pharmaceutical intervention policies.

Features exercised: `List<T>` (`push`, `insert`, `remove`, indexing, iteration), `Box<T>`, payload-free and payload-carrying enums (`ModelKind`, `Policy`), structs with `pub extend`, derived error `SimError: Error`, `T ?! E` tri-state outcomes (`first_day_where`), `is_some`/`is_none`/`is_ok`/`is_err`, `share fn` / `borrow fn` closures, `const` arrays, `char as u32`, numeric suffixes (`0u32`), string interpolation with float/width formatting, and `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/sir-epidemic/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/sir-epidemic/project.toml
cargo run -p memobits-cli -- run examples/apps/sir-epidemic/target/cli/sir-epidemic.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/sir-epidemic/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 11 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
=== Baseline SIR [SIR, unmitigated] ===
R0=2.50  HIT=60.0%  peak_I=233.5 @ d24 (S=417.3)  attack=88.9% (R=888.6)
I>=50: first=d14 (27d)  top_incidence=[d21,d22,d20]
day |      S |      E |      I |      R |   Rt | infected_bar
  0 |  999.0 |    0.0 |    1.0 |    0.0 | 2.50 | ............
 15 |  874.7 |    0.0 |   72.1 |   53.1 | 2.19 | #...........
 30 |  220.2 |    0.0 |  174.9 |  604.9 | 0.55 | ##..........
 45 |  117.6 |    0.0 |   26.7 |  855.7 | 0.29 | ............
 60 |  108.3 |    0.0 |    3.1 |  888.6 | 0.27 | ............
=== Latent SEIR [SEIR, unmitigated] ===
R0=2.50  HIT=60.0%  peak_I=128.3 @ d48 (S=344.9)  attack=69.3% (R=692.6)
I>=50: first=d31 (30d)  top_incidence=[d40,d41,d39]
day |      S |      E |      I |      R |   Rt | infected_bar
  0 |  997.0 |    2.0 |    1.0 |    0.0 | 2.49 | ............
 15 |  969.4 |   10.9 |    8.4 |   11.2 | 2.42 | ............
 30 |  813.7 |   57.3 |   47.8 |   81.3 | 2.03 | #...........
 45 |  417.4 |  109.4 |  124.9 |  348.3 | 1.04 | #...........
 60 |  176.5 |   46.4 |   84.5 |  692.6 | 0.44 | #...........
=== Timed Lockdown SEIR [SEIR, lockdown(d20..45, x0.35)] ===
R0=2.50  HIT=60.0%  peak_I=41.3 @ d60 (S=744.3)  attack=16.7% (R=167.2)
I>=50: first=none (0d)  top_incidence=[d60,d59,d58]
day |      S |      E |      I |      R |   Rt | infected_bar
  0 |  997.0 |    2.0 |    1.0 |    0.0 | 2.49 | ............
 15 |  969.4 |   10.9 |    8.4 |   11.2 | 2.42 | ............
 30 |  913.3 |   12.0 |   16.7 |   58.0 | 0.80 | ............
 45 |  880.0 |    8.2 |   11.6 |  100.3 | 2.20 | ............
 60 |  744.3 |   47.1 |   41.3 |  167.2 | 1.86 | ............
Lockdown attack-rate reduction vs unmitigated SEIR: 52.5 percentage points
Result: Ok(i32(0))
```
