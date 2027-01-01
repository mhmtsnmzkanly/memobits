# Continuous collision of two disks

Run `mb run --project examples/apps/disk-sweep/project.toml` and
`mb test --project examples/apps/disk-sweep/project.toml` at the repository root.

Subtract the second body's center and step displacement from the first's.
Pass those relative vectors p and d and the positive sum of the radii r.
Both endpoints of the demo are outside. First contact occurs 400 thousandths
of a step after the start. This is the [tunneling problem](https://box2d.org/documentation/md_collision.html).

Solve |p + td|² = r² on [0, 1]. Initial overlap counts as time zero.
For approaching disks the quarter discriminant is
|d|²r² − cross(p,d)². This avoids subtracting two large squared longitudinal
terms on a long head-on trajectory. Use the [rationalized quadratic root](https://www.pbr-book.org/4ed/Utilities/Mathematical_Infrastructure)
to avoid cancellation when contact is close to the start.

Each nonzero input magnitude must be in [1e-12, 1e12] to bound intermediate
products. Invalid inputs are distinct from misses. This f64 demo assumes
constant translation. Near tangency or initial contact rounding may change
the classification. It provides neither certified predicates nor collision
response. The tests include a billion-unit approach and reversed body order.

## Tests

```text
test result: ok. 4 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: Ok(i32(400))
```

## Further experiments (not implemented)

| Question | Candidate and control | Acceptance evidence |
|---|---|---|
| How often does a rounded sign change contact? | Compare this kernel with a bounded integer oracle, then study [adaptive geometric predicates](https://www.cs.cmu.edu/~quake/robust.html). A 2D orientation test alone cannot certify the entire discriminant. | Count false hits and misses on either side of tangency, fallback frequency and worst-case cost. |
| How should contact work with acceleration? | Use an analytic constant-acceleration reference on one axis. Compare adaptive [DOP853 integration and event location](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.solve_ivp.html) with fixed substeps. | Measure first-contact error and derivative evaluations. Include grazing roots and two crossings inside one step, which sign-change detection can miss. |
| Can an inextensible rope and a soft rope share a solver? | Compare [XPBD](https://mmacklin.com/xpbd.pdf) distance constraints against ordinary position projection on the same pinned chain. | Vary timestep and solver iterations independently. Record extension under load, maximum constraint error, allocations and time per simulated second. |

For each trial keep initial conditions and step counts fixed, separate setup
from stepping, and compare the same Core artifact across engines. Use
physical tolerances for validation and report bitwise agreement separately.
