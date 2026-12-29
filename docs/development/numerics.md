# Numeric accuracy and portability

The baseline is `c467c668`. Its release compiler matches `37a1e6ee` (the
intervening changes concern tests, measurements and documentation).
This series covers the [numeric contracts](../compiler/numeric-verification.md)
without changing the language grammar, host permissions or binary interfaces.

## M0. Independent reference

Run these commands from the checkout root on Linux x86-64 with Python 3.10+,
GNU MPFR (`libmpfr.so.6` with the standard 64-bit GMP layout), a default
release build of `mb` and Node with Playwright and Chromium installed.
Set `MBBIN` to select a different CLI. Use `--native-only` for the basic
probe to omit the browser, and record this omission.

```sh
python3 -B -m unittest discover -s benchmarks/development/numerics
python3 -B benchmarks/development/numerics/matrix.py
```

[The reference](../../benchmarks/development/numerics/oracle.py) uses
[MPFR](https://www.mpfr.org/mpfr-current/mpfr.html) to round directly to
53 significant bits with binary64 exponent bounds and gradual underflow.
Passing the initial rounding direction to `mpfr_subnormalize` resolves
subnormal ties. NaNs compare by class, infinities by sign. The distance
counts representable steps, with the two zeros adjacent. Tests requiring
a signed zero demand an exact match. The tool runs outside the guest.

[The driver](../../benchmarks/development/numerics/matrix.py) checks
round-trip decimal results from source, plain and optimized Core on Wasmi
and Wasmtime, plus separate Components on Wasmtime. Source execution
also uses the compiler. [Chromium](../../benchmarks/development/numerics/browser.cjs)
checks each Core file by SHA-256 on a page and in a Worker. It directly
instantiates trusted, bounded probes without imports. Pages refer to total
visible linear memory, including the stack. The fixed heap has one page.

At baseline with MPFR 4.2.1 and Chromium 161.0.8219.4, all 38 selected
binary64 arithmetic and square root results matched exactly across these
paths, including signed zero, infinities and subnormals. Both modes emitted
the same 18,678-byte Core module on this workload. This smoke test covers
selected operands. An accuracy claim about an entire function needs
additional evidence beyond a sampled maximum.

## M1. Decimal output and running variance

Run `python3 -B benchmarks/development/numerics/regressions.py` with
the same prerequisites. It checks 39 powers for binary32 and 309 for
binary64, starting at exponent zero, each at zero and two decimal places.
The expected strings use Python fixed formatting of the actual stored
width. The baseline had 302 unwanted leading zeros out of these 696
boundary cases. This sample deliberately concentrates on decimal powers.

For example, runtime `1e11f32` used to produce `099999997952` at precision
zero, while constant interpolation produced `99999997952`. Fixed formatting
now scales by the exact ratio of the stored value and its denominator.
Only shortest formatting uses the upper rounding margin. Explicit padding
is applied independently. [Wasm tests](../../crates/memobits-wasm/src/float_format.rs)
cover signs, adjacent values, carry and padding.

The [statistics implementation](math-time.md#streaming-statistics) previously
reported population variance 2 or 0 for the two exactly representable inputs
`1e16` and `1e16 + 2`, depending on order. Both orders should give 1.
The update keeps the low part of the mean and computes the change in the
second moment from the two input means. This costs one extra binary64
field with constant space, including for batch merges. Other streams can
still vary by order and a nonfinite intermediate still causes refusal.

After the fixes all 698 checks matched on the M0 matrix with a one-page
fixed heap. The guide includes the runtime formatting reproductions.
A singleton stream preserves the sign of a negative zero sample in its mean.

## M2. Operators, casts and optimization

```sh
python3 -B benchmarks/development/numerics/operators.py
python3 -B benchmarks/development/numerics/floating.py
```

The [cast generator](../../benchmarks/development/numerics/operators.py)
uses unbounded integers, modular narrowing and direct nearest-even rounding of
dyadic values. This avoids double rounding a large integer through binary64
when the target is binary32. It includes all 100 ordered primitive
conversions, comparisons, shifts, bitwise operators and nontrapping
arithmetic. [Floating checks](../../benchmarks/development/numerics/floating.py)
exercise constants and calls, subnormals, signed zeros, comparisons, square
roots and integer-valued rounding. MPFR also rounds directly to binary32 with
24-bit precision. The probe widens binary32 results exactly before printing.

Both scripts compare plain builds, explicit constant folding with dead-code
elimination and the automatic optimizer. Each emits a per-module digest
ledger. The [static checks](../compiler/numeric-verification.md#arithmetic-inside-integer-casts)
also inspect float arithmetic inside integer casts. The separate CLI tests
check diagnostics and traps. Operand sets are deterministic samples.

The three-mode matrix passed 813 cast assertions, 1,024 integer operator
assertions and 1,076 floating comparisons per mode. Independent review also
identified an overload returning a primitive integer. A nominal `Div` or
`Rem` implementation can accept a zero argument. The checker now leaves
that decision to the implementation. A regression covers both operations.

## Elementary functions

M3 adds eight `f64` functions to the [portable package](../../crates/memobits-core/portable/README.md).
The [navigation client](../../benchmarks/development/numerics/navigation/src/main.mb)
checks bearings, travel distances and signal attenuation. Use the dependency
alias, for example `portable::atan2(dy, dx)`. No JS math, host imports, heap
allocation or language extensions are needed by these functions.

- [sin, cos, tan](../../crates/memobits-core/portable/src/trigonometry.mb)
  use radians. Nonfinite input gives NaN. Sine and tangent preserve signed
  zero. A rounded approximation to π/2 generally has a finite tangent.
  Small and medium arguments use a split π/2. Starting at 262144 radians,
  [Payne–Hanek reduction](https://maths-people.anu.edu.au/~brent/pd/mca-cup-0.5.7.pdf#page=117)
  uses 24-bit words and at most 42 normalization steps. This avoids a loop
  that ceases to make progress when the input spacing exceeds a full turn.
- [atan2 and hypot](../../crates/memobits-core/portable/src/geometry.mb)
  take two arguments. `atan2(y, x)` returns the principal angle in
  [−π, π], distinguishing signed zeros on the axes. A NaN input gives NaN.
  `hypot(x, y)` scales before squaring and checks the overflow midpoint
  with compensated products. Infinity dominates NaN for this function.
- [exp, log and pow](../../crates/memobits-core/portable/src/exponential.mb)
  use the natural base for exponential and logarithm. Log of either zero
  is negative infinity, and log of a negative value is NaN. Power accepts
  real exponents. A finite negative base with finite nonintegral exponent
  gives NaN. Zero exponent and base +1 each return 1 even with a NaN
  counterpart. Odd integer exponents preserve the negative sign of zero.
  Power carries a low part of the logarithm through exponent multiplication.

```sh
target/release/mb test --project benchmarks/development/numerics/navigation/project.toml
python3 -B benchmarks/development/numerics/trig_constants.py
python3 -B benchmarks/development/numerics/elementary.py
python3 -B benchmarks/development/numerics/elementary.py --memory growable
python3 -B benchmarks/development/numerics/sweep.py
```

The [matrix](../../benchmarks/development/numerics/elementary.py) compared
1,546 cases under both memory policies. A separate [scalar sweep](../../benchmarks/development/numerics/sweep.py)
called optimized Wasm exports directly in Node 20.20.2 on 58,890 inputs
including the smaller corpus. It removes decimal formatting from the
comparison. The table lists maximum observed steps from the MPFR result.

| Function | Cross-engine matrix | Direct V8 sweep |
| --- | ---: | ---: |
| sin | 1 | 2 |
| cos | 1 | 2 |
| tan | 2 | 3 |
| atan2 | 1 | 2 |
| hypot | 1 | 1 |
| exp | 1 | 1 |
| log | 0 | 0 |
| pow | 1 | 1 |

These are sample maxima. There is no claim of correct rounding everywhere.
Both checks require matching signed zeros and nonfinite classes. The
[constant generator](../../benchmarks/development/numerics/trig_constants.py)
recomputes the table and split at two decimal precisions and checks the source.

## M4. Cancellation and linear systems

Use [compensated_sum](../../crates/memobits-core/portable/src/summation.mb)
for a stream. `try_push` and `try_merge` retain both parts on refusal.
`total()` returns zero for an empty stream. `sum_f64(xs.borrow())` and
`dot_f64(xs.borrow(), ys.borrow())` use constant extra space and return
`None` for a nonfinite input or intermediate total. Dot products also
reject mismatched lengths. They compensate the rounding of multiplication
before accumulation. No intermediate wider than binary64 is required.

- Left-to-right addition of `[1e16, 1, -1e16]` gives 0. The compensated
  result is 1. The running mean now combines weighted high and low parts
  before division and returns 1/3 for this stream.
- The rounded product `(2^27 + 1)(2^27 - 1)` can lose its final unit.
  The compensated dot with a second term of `-2^54` recovers −1.
- `Mat2.solve(rhs.borrow())` normalizes rows by powers of two and retains
  product residuals. For rows `(n+1,n)`, `(n,n−1)` with `n=2^27`, the
  naive determinant rounds to zero. For RHS `(1,1)`, solve returns
  `(1,−1)`. `Vec2.project_onto(axis.borrow())` projects onto a line
  through the origin. Both return an option and reject nonfinite inputs,
  degenerate directions or systems, and a nonzero coefficient or axis
  coordinate lost entirely during scaling.

These operations remain finite-precision. Contributions below the smallest
subnormal can vanish, including a residual of half that value. There is
no condition estimate. Intermediate overflow can refuse an otherwise
representable answer. Existing plain dot, determinant and inverse APIs
retain their behavior.

Run `python3 -B benchmarks/development/numerics/reductions.py`. The
[exact rational checks](../../benchmarks/development/numerics/reductions.py)
matched all 52 sampled outputs across the M0 paths. They include input
permutations, separate groups and a cancelling dot. Sharing the residual
helpers reduced the optimized scalar library in the M3 sweep from 21,581
to 21,143 bytes with the same observed accuracy.

## M5. Fixed decimals and large integers

An [invoice](../../benchmarks/development/numerics/invoice/src/main.mb)
can now multiply `8.405` by 5 exactly and round the resulting `42.025`
once to `42.02`. Use `portable::parse_fixed(text)` or
`portable::fixed_decimal(units, scale)`. Import `use portable;` for
methods and `use portable::FixedDecimal;` when naming the type.

[FixedDecimal](../../crates/memobits-core/portable/src/fixed.mb) stores
signed `i64` units and a scale of 0 through 18. Read these with `units()`
and `scale()`. Missing or invalid ASCII digits give DecimalError code 1,
coefficient overflow 2 and excess fractional digits 3. The offset marks
the byte or end of input. The grammar allows an optional sign followed by
digits and an optional point followed by digits. No whitespace or exponent
is accepted. `to_text()` preserves scale, normalizes negative zero and
returns None on allocation refusal.

`checked_add` and `checked_sub` require equal scales. `checked_mul` uses
the sum of the scales. Overflow or excess scale returns None even if a
later division could bring the value into range. `rescale_exact` refuses
lost digits. `rescale` rounds once to nearest, ties to even. Neither
operation silently wraps. General decimal division, arbitrary precision
and a new primitive type remain outside this package.

The [ledger](../../examples/apps/ledger/src/ledger.mb) already stores signed
minor units. The [order book](../../examples/apps/order-book/src/main.mb)
uses the full unsigned tick range, so it keeps its unsigned formatting.
The [BigInt example](../../examples/apps/bigint/src/bigint.mb) supports
larger signed arithmetic and division toward zero. Its List allocation
and front insertion costs preclude promising bounded or fallible storage
for arbitrary inputs. It remains an application example.

```sh
target/release/mb test --project benchmarks/development/numerics/invoice/project.toml
python3 -B benchmarks/development/numerics/decimal_matrix.py
python3 -B benchmarks/development/numerics/bigint.py
```

The [decimal matrix](../../benchmarks/development/numerics/decimal_matrix.py)
compared 135 rescalings and 21 operations to [Python Decimal](https://docs.python.org/3/library/decimal.html).
The [integer matrix](../../benchmarks/development/numerics/bigint.py)
ran the unchanged BigInt module on 12 signed multi-limb cases including
two zero divisors, internal zero limbs and quotient reconstruction. All
matched on the M0 paths with one fixed heap page.

## M6. Numeric text and result display

The [scanner](../../crates/memobits-core/portable/src/scan.mb) and
[conversion](../../crates/memobits-core/portable/src/floating.mb) support
`portable::parse_f32(text)` and `portable::parse_f64(text)`. Both return
a value or `DecimalError`. They accept an optional sign, ASCII digits,
an optional point followed by digits and an optional decimal exponent
(`e` or `E`, optional sign, digits). They also accept the exact output
tokens `NaN`, `inf` and `-inf`. Code 1 identifies the first invalid byte
or missing digit. Code 2 at the end indicates overflow of a numeric literal.
Underflow rounds to a subnormal or signed zero.

For instance, `1.0000000596046447753906250000000001` rounds up in binary32.
Parsing into binary64 first would turn it into an exact binary32 midpoint
and then round down. The parser extracts bits directly on the destination
grid, with ties to even. It scans the entire input, retaining 768 significant
digits and a flag for nonzero discarded digits. A binary64 midpoint needs
no more significant decimal digits. The largest denominator is 10^1091.
Two 116-word arrays and the 768-byte digit array bound the main workspace
on the guest stack. No input-dependent heap buffer or unbounded exponent
loop is needed. This favors accuracy over throughput on long inputs.

Run `python3 -B benchmarks/development/numerics/parse.py`. The
[exact fraction comparison](../../benchmarks/development/numerics/parse.py)
passed 228 cases on the M0 paths. The corpus includes midpoint neighbors
at zero, the normal boundary and overflow, direct binary32 rounding,
very long significands, signed zeros, and explicit nonfinite tokens.
The portable tests also reject malformed syntax and exercise round trips.

`parse_u64` and `format_u64` complement the signed radix helpers, including
values above `i64::MAX`. The [navigation client](../../benchmarks/development/numerics/navigation/src/main.mb)
shows both float and unsigned parsing. For a raw standalone integer result,
use [unsigned display](../../crates/memobits-cli/README.md#unsigned-artifact-display)
when the producer is known to return unsigned bits. The default display
and representation of typed outcomes remain unchanged.
