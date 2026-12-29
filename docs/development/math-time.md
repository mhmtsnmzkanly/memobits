# Portable math and civil time

The [portable source dependency](../../crates/memobits-core/portable/README.md)
provides the [linear algebra and statistics](../../crates/memobits-core/portable/src/linear.mb)
and [calendar](../../crates/memobits-core/portable/src/calendar.mb) modules.
They operate on values or fixed buffers and need no heap or host imports.
Use the same dependency declaration as the
[collection report](../../examples/apps/collection-report/project.toml).
A direct `use portable;` activates the extension methods.
The [numeric review](numerics.md) covers elementary functions, fixed
decimals and conversion to binary32 and binary64. The
[navigation example](../../benchmarks/development/numerics/navigation/src/main.mb)
combines sensor parsing with bearings, a two-variable solve and projection.

## Example

Rotate a measurement, compute a running mean and advance an event across
midnight on a leap day. This complete program returns 42.

```mb
use portable;

fn main() -> i32 {
    let event := try portable::parse_utc("2024-02-29T23:59:59.975Z") else { return 1; };
    let delay := portable::duration_ms(25);
    let next := try event.checked_add(delay.borrow()) else { return 2; };
    var bytes: array<u8, 24> = [0; 24];
    assert(next.write_utc(bytes.share()));
    assert(next.month == 3);
    assert(next.day == 1);
    assert(next.millisecond == 0);

    let transform := portable::mat2(0.0, -1.0, 1.0, 0.0);
    let sample := portable::vec2(24.0, 32.0);
    let rotated := transform.apply(sample.borrow());
    var stats := portable::running_stats();
    assert(stats.try_push(rotated.length()));
    assert(stats.try_push(44.0));
    (stats.mean() ?? 0.0) as i32
}
```

## Geometry and measurements

[Boids](../../examples/apps/boids/src/boids.mb) computes component differences,
[XOR](../../examples/apps/xor-mlp/src/mlp.mb) writes out a two-component dot
product, and [Monte Carlo](../../examples/apps/monte-carlo/src/stats.mb)
maintains mean and variance locally. Floating-point clients can now use a
shared set of operations. The examples retain their own integer rules,
rounding policies and application-specific behavior.

| Before | Portable operation | Contract |
| --- | --- | --- |
| `a.x * b.x + a.y * b.y` | `a.dot(b.borrow())` | `vec2(x, y)` holds two `f64` components. `cross` returns the signed parallelogram area. |
| `(x * x + y * y).sqrt()` | `v.length()` | Scale before squaring to handle large and tiny finite inputs. `normalized()` returns `None` for zero or nonfinite vectors. |
| Two component-wise updates | `a.plus(b.borrow())`, `a.minus(b.borrow())`, `a.scaled(factor)` | Return a fresh vector. `distance` takes the norm of the difference. |
| Projection, division and endpoint clamping | `portable::closest_on_segment(p.borrow(), a.borrow(), b.borrow())` | Return the nearest point on a closed segment. Equal endpoints select that point. Nonfinite inputs, direction, projection or result return `None`. |
| Axis-aligned clipping | `portable::bounds2(a.borrow(), b.borrow())` | Build closed bounds from either order of finite opposite corners. Nonfinite input returns `None`. |
| Two row dot products | `m.apply(p.borrow())` | `mat2(a, b, c, d)` stores rows `(a, b)` and `(c, d)`. `m.compose(n.borrow())` applies `n` first. |
| Adjugate and determinant division | `m.inverse()` | Normalize rows before inversion. A zero row, zero scaled determinant or nonfinite input or result yields `None`. The ordinary `determinant` and `transpose` also remain available. |

`Bounds2.contains(point.borrow())` includes the edges and returns false for
nonfinite points. `closest(point.borrow())` clamps both coordinates or returns
`None` for nonfinite input. `intersection(other.borrow())` returns `None`
for disjoint rectangles. Shared edges and single points count as nonempty
intersections. All three use comparisons without subtracting potentially
large endpoints. The [pointer projection](../../benchmarks/development/projection/README.md)
uses a closed viewport. For pixel indices choose the last valid index on
each axis as the maximum corner.

Ordinary arithmetic uses Wasm `f64` semantics. Rounding and cancellation
can still affect nearly singular matrices and nearly collinear points.
An inverse result carries no condition estimate. This module covers two
dimensions. The [LU example](../../examples/apps/matrix-lu/src/main.mb)
demonstrates separate algorithms for larger matrices.

### Streaming statistics

Create an empty accumulator with `portable::running_stats()`. Replace
local count, mean and squared-deviation updates with `stats.try_push(value)`.
It merges each incoming sample as a singleton. The mean carries one
additional `f64` for its rounding residual. The second moment uses the
weighted squared difference of the two means before rounding the updated
mean. This preserves the variance of `1e16` and `1e16 + 2` in both orders.
Combine disjoint batches with
`stats.try_merge(other.borrow())` using their counts, means and second
central moments. A refused update leaves all prior fields intact. Reasons
include nonfinite input, overflowing the `u32` count or an unrepresentable
intermediate moment. Merging an empty batch succeeds without change.
Storage is constant and no sample history is retained.

`count()` returns zero for an empty stream. `minimum()`, `maximum()`,
`mean()` and `population_variance()` return `None` until the first sample.
`sample_variance()` requires two. Floating-point differences can depend on
merge order. Applications that render zero for missing data can explicitly
select that policy with `stats.sample_variance() ?? 0.0`.

### Compensated reductions

Use `portable::sum_f64` to sum a borrowed list and `portable::dot_f64`
to combine two equally long borrowed lists. The [accuracy checks](numerics.md#m4-cancellation-and-linear-systems)
also document `CompensatedSum`, `Vec2.project_onto` and `Mat2.solve`,
including finite-precision limits.

## Calendar and durations

The [scheduler](../../examples/apps/generic-scheduler/src/main.mb) adds
durations to timestamps and [Cron](../../examples/apps/cron/src/calendar.mb)
calculates month lengths and weekdays. For millisecond workloads, construct
signed `Duration` values via `duration_ms(i64)` or the checked
`duration_seconds(i64) -> Duration?`. Read `milliseconds` directly or use
`whole_seconds()` to truncate toward zero. Use `checked_add` or `checked_sub`
with a borrowed duration and `checked_mul` with an integer factor. All three
return `None` on overflow.

A caller can pass `time::unix_ms()` from a separately granted
[wall clock](../language/builtins-and-stdlib.md#clocks-and-randomness) to
`portable::from_unix_ms`, or use a recorded value without requesting any
clock. The caller must keep elapsed monotonic counters separate. No
operation requests the current time, sleeps or applies local time-zone rules.

- `from_unix_ms(i64)` maps every signed timestamp to a `DateTime`. All
  seven public fields are `i32`. Month and day start at 1. Hours run from
  0 through 23. The maximum second is 59 and millisecond is 999.
- `is_valid()` checks those fields using proleptic Gregorian leap years
  with a year zero. `is_leap_year(year)` and `days_in_month(year, month)`
  also work independently. An invalid month returns `None`.
  `weekday()` returns Monday 1 through Sunday 7 for valid dates.
  Cron numbers Sunday as zero, so use `weekday % 7` for that convention.
- `unix_ms()` returns `None` on invalid fields or overflow. The conversion
  follows the March-based cycle described in
  [Howard Hinnant's calendar algorithms](https://howardhinnant.github.io/date_algorithms.html).
  It floors the quotient for negative times. To cover the first partial
  day at `i64::MIN`, the encoder counts backward from the next midnight.
- Replace unchecked timestamp addition with
  `date.checked_add(delay.borrow())` or `date.checked_sub(delay.borrow())`.
  `date.duration_since(other.borrow())` returns a signed duration.
  These methods require representable input timestamps and return `None`
  for an out-of-range result.
- `parse_utc` accepts a strict subset of the
  [RFC 3339 timestamp syntax](https://www.rfc-editor.org/rfc/rfc3339.html#section-5.6).
  The exact forms are `YYYY-MM-DDTHH:MM:SSZ` and
  `YYYY-MM-DDTHH:MM:SS.mmmZ`. Non-ASCII digits, numeric offsets, leap
  seconds, lowercase markers and other fractions are rejected.
  `write_utc` writes exactly 24 bytes including milliseconds and returns
  `true`. Invalid dates and years outside 0000–9999 return `false`
  without writing. The caller owns the complete destination buffer.

## Verification

Run these from the checkout root with the built CLI.

```sh
target/release/mb test --project crates/memobits-core/portable/project.toml calendar::
target/release/mb test --project crates/memobits-core/portable/project.toml linear::
```

The calendar tests cover millisecond extrema, leap centuries, negative
years, day and weekday transitions over 801 March boundaries, overflow
and unchanged buffers after refusal. Linear tests include degenerate
segments, tiny and huge vectors, unequal matrix row scales, singular
matrices, absent statistics and atomic refusal of nonfinite or excessive
updates. The example above was checked on source, Core under Wasmi and
Wasmtime, and Component with a one-page fixed heap and growable memory.
