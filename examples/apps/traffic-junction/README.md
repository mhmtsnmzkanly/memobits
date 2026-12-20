# traffic-junction

Discrete-time 4-way NEMA-style signalized traffic junction simulator comparing an actuated controller (min/max green extension, empty-phase skipping, and emergency preemption) against a fixed-time controller over the same deterministic 60-tick vehicle arrival stream.

Models four conflict-free phases (`NsLeft`, `NsThrough`, `EwLeft`, `EwThrough`) with mandatory `Yellow` and `AllRed` clearance intervals, start-up lost time, per-vehicle saturation headway (`Car`/`Emergency` = 1 tick, `Bus` = 2 ticks), lane priority queueing (`Emergency` vehicles jump ahead of queued traffic via `List::insert`), and an Eastbound rush platoon + tick-26 emergency vehicle preemption.

Features exercised: `List<T>` (`insert`, `remove`, `push`), `Box<T>` (`SimConfig` and recursive `PhaseLog`), `var fn() -> u32` PRNG closure and `fn(borrow Vehicle) -> bool` predicate closure, `T ?! E` (`validate_phase_green`, `try_pop_lane_front`) with derived `JunctionError`, `is_some`/`is_none`/`is_ok`/`is_err`, `const` phase timing and conflict-mask arrays, numeric suffixes (`0u32`, `0x5A17_C0DE_u32`), `char as u32`, string interpolation, and CLI `write_str`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/traffic-junction/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/traffic-junction/project.toml
cargo run -p memobits-cli -- run examples/apps/traffic-junction/target/cli/traffic-junction.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/traffic-junction/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 12 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
traffic-junction (4-phase NEMA signal, 60 ticks)
arrival stream: 52 vehicles (incl. EW rush & tick-26 emergency)
t= 0 NS-T NS(G/R) EW(R/R) q=[N:0 S:0 E:1 W:0] tot= 1 dep= 0
  phase NS-T [ 0..11] green= 8 -> EW-L
  phase EW-L [12..18] green= 4 -> EW-T
t=19 EW-T NS(R/R) EW(G/R) q=[N:6 S:1 E:6 W:3] tot=16 dep= 3
t=26 EW-T NS(R/R) EW(Y/R) q=[N:8 S:3 E:1 W:1] tot=13 dep=13
         | N T: 6(R) L: 2(R) |
  W T: 0(Y) L: 1(R) +-------+ E T: 0(Y) L: 1(R)
         | S T: 2(R) L: 1(R) |
  phase EW-T [19..30] green= 8 -> EW-L
t=32 EW-L NS(R/R) EW(R/G) q=[N:9 S:3 E:3 W:0] tot=15 dep=15
  phase EW-L [31..37] green= 4 -> EW-T
  phase EW-T [38..50] green= 9 -> NS-L
  phase NS-L [51..58] green= 5 -> NS-T
t=59 NS-T NS(G/R) EW(R/R) q=[N:12 S:6 E:1 W:4] tot=23 dep=29
         | N T:12(G) L: 0(R) |
  W T: 3(R) L: 1(R) +-------+ E T: 0(R) L: 1(R)
         | S T: 6(G) L: 0(R) |
actuated: arrived=52 departed=29 queued=23 total_wait=848 avg_wait=16.3 max_wait=51 emerg=1 phases=6 cycles=2
fixed   : arrived=52 departed=29 queued=23 total_wait=1009 avg_wait=19.4 max_wait=48 emerg=1 phases=5 cycles=2
Result: Ok(i32(0))
```
