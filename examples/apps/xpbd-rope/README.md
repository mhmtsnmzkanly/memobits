# A suspended chain with XPBD distance constraints

Run at the repository root.

```sh
mb run --project examples/apps/xpbd-rope/project.toml
mb test --project examples/apps/xpbd-rope/project.toml
```

Nine points start at rest in a horizontal line with one metre between
neighbours. Point zero is fixed. Each other point has mass 1 kg. Gravity
is 9.81 m/s² in the positive y direction. The result is the vertical
position of the free tip in millimetres after one second at 60 Hz and
eight solver sweeps per step.

The predictor uses the difference of consecutive positions at a fixed
step size. For each link, compute C = length − 1, a = compliance / dt²
and Δλ = (−C − aλ) / (w₁ + w₂ + a), where w denotes inverse mass.
Apply opposite corrections along the link weighted by inverse mass.
Accumulate λ over sweeps and reset it for each new step. With compliance
zero this reduces to ordinary distance projection. See the
[XPBD paper](https://mmacklin.com/xpbd.pdf).

## Numerical controls

An independent calculation used complex coordinates, explicit velocities
and the same ordered projections. Predict q = p + dt(v + dt g), project
in increasing link order, then update v = (q − p) / dt. Tests compare
both tip coordinates and the largest absolute deviation from rest length
within 1e-8 m at the final frame. At compliance 0.0001 m/N the reference
deviations in millimetres are as follows.

| Steps per second | 1 sweep | 8 sweeps | 32 sweeps |
|---|---:|---:|---:|
| 30 | 117.887 | 21.265 | 12.326 |
| 60 | 41.490 | 13.168 | 12.402 |
| 120 | 20.249 | 12.632 | 12.628 |

Stretch includes physical compliance and incomplete convergence. These
values describe one trajectory, not a bound on solver error. The chain
resists compression as well as extension. Links shorter than 1e-12 m skip
projection because their direction is undefined. There are no collisions,
bending constraints or adaptive timesteps. Positions and multipliers use
fixed arrays. The example needs no host permissions.

## Tests

```text
test result: ok. 7 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: Ok(i32(4985))
```
