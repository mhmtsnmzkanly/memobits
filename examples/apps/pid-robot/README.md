# pid-robot

Differential-drive PID line-follower simulation with a 5-channel noisy IR reflectance sensor array, weighted centroid estimator, 5-tap median filter, and line-loss search recovery over a 2400 mm S-curve chicane course.

The [heading helpers](src/math.mb) call `portable::sin` and `portable::cos`
from the [portable source package](../../../crates/memobits-core/portable/src/trigonometry.mb).
Both take radians. The tests include a heading of `1e20`, where subtracting
one turn from an `f64` leaves its value unchanged. The [sensor test](src/sensors.mb)
uses `??` for a missing reading.

Features exercised: `List<T>` (`push`, `insert`, `remove`, indexing, iteration), `Box<T>` deref coercion (`ctrl.share()`), payload-free enums (`TrackKind`, `RobotState`), structs with `pub extend`, derived error `SimError: Error`, `T ?! E` tri-state outcomes (`estimate_line_position`), `is_some`/`is_none`/`is_ok`/`is_err`, closures (`noise_std_fn`, `count_samples` predicate), `const` arrays (`SENSOR_OFFSETS`, `SENSOR_BIAS`), `char as u32`, numeric suffixes (`0u32`, `0x9E37_79B9_u32`), float string interpolation, and `write_str`/`write_scalar`.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/pid-robot/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/pid-robot/project.toml
cargo run -p memobits-cli -- run examples/apps/pid-robot/target/cli/pid-robot.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/pid-robot/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 18 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
PID line-follower simulation (track=2400mm, 5 IR sensors, dt=10ms)
clean_pid: steps=606 final_s=2401.0mm rms=3.61mm max=6.14mm lost=0 within_3mm=26/61
noisy_p_raw: steps=607 final_s=2400.0mm rms=4.10mm max=6.99mm lost=0 within_3mm=25/61
noisy_pid_med5: steps=607 final_s=2403.1mm rms=3.76mm max=6.99mm lost=0 within_3mm=26/61
Trace (-20mm .. 0mm .. +20mm):
  s=     4mm |..........|..*.......| ey=  6.00mm
  s=   204mm |..........*..........| ey= -0.48mm
  s=   404mm |..........*..........| ey= -0.48mm
  s=   602mm |........*.|..........| ey= -3.89mm
  s=   799mm |........*.|..........| ey= -3.52mm
  s=   997mm |..........*..........| ey=  0.47mm
  s=  1197mm |..........|.*........| ey=  3.21mm
  s=  1393mm |..........|..*.......| ey=  6.18mm
  s=  1587mm |..........|.*........| ey=  4.90mm
  s=  1783mm |..........|.*........| ey=  3.62mm
  s=  1982mm |.......*..|..........| ey= -5.70mm
  s=  2179mm |........*.|..........| ey= -3.34mm
  s=  2379mm |..........*..........| ey= -0.52mm
Result: Ok(i32(0))
```
