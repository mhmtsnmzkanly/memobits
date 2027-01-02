# DOP853 orbital integration

Run from the repository root.

```sh
mb run --project examples/apps/dop853/project.toml
mb test --project examples/apps/dop853/project.toml
```

A unit gravitational parameter and unit semi-major axis give a period
of 2π. The initial radius is 1 − e and the transverse speed is
sqrt((1 + e)/(1 − e)). At half a period the expected radius is 1 + e.
The program reports the negative x coordinate in millionths of the unit
length for e = 0.6. The body is then at the far end of the ellipse.

## Solver

[main.mb](src/main.mb) implements a forward, autonomous four-component
Kepler problem. Each trial evaluates 12 stages. Column weights for the
endpoint derivative in the two error estimates are zero, so the endpoint
derivative is unnecessary here. [table.mb](src/table.mb) uses numerical
coefficients from [SciPy 1.15.3](https://github.com/scipy/scipy/blob/v1.15.3/scipy/integrate/_ivp/dop853_coefficients.py)
under the [SciPy license](SCIPY-LICENSE.txt). See also the
[DOP853 method description](https://docs.scipy.org/doc/scipy/reference/generated/scipy.integrate.DOP853.html).

The component scale is tol × (1 + max(|old|, |trial|)). Let S3 and S5
denote sums of squared scaled derivative estimates. The error norm is
h S5 / (2 sqrt(S5 + 0.01 S3)), or zero when both sums vanish. Accept at
most unit error. Use a safety factor of 0.9 and the inverse eighth root
of the norm, with growth between 0.2 and 5. Do not grow immediately after
a retry. Only accepted steps advance time and replace state.

## Controls and limits

Each row runs one full period. Position error is the Euclidean distance
from the initial position in normalized units. Change the arguments of
`orbit` and inspect the report as in the tests. Step counts are observations,
not portable requirements.

| Eccentricity | Tolerance | Accepted | Rejected | Position error |
|---|---:|---:|---:|---:|
| 0.6 | 1e-6 | 15 | 6 | 9.29e-6 |
| 0.6 | 1e-10 | 40 | 17 | 3.25e-9 |
| 0.6 | 1e-12 | 67 | 15 | 5.45e-11 |
| 0.9 | 1e-10 | 70 | 33 | 1.42e-8 |

Local tolerances do not guarantee global accuracy. The tests also check
specific energy −0.5 and angular momentum sqrt(1 − e²) after one orbit.
This explicit solver has no stiffness detection, dense interpolation,
event location or long-term conservation guarantee.

Error 1 rejects eccentricity outside [0, 0.9], final time outside (0, 100]
or tolerance outside [1e-13, 1e-3]. Error 2 means the attempt budget ran
out, including rejected trials. Error 3 covers a singular field, nonfinite
arithmetic or a step too small to advance time.

## Tests

```text
test result: ok. 6 passed; 0 failed; 0 filtered out
```

## Expected output

```text
Result: Ok(i32(1600000))
```
