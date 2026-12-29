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
1,560 cases under both memory policies. A separate [scalar sweep](../../benchmarks/development/numerics/sweep.py)
called optimized Wasm exports directly in Node 20.20.2 on 58,904 inputs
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
recomputes the table and split at two decimal precisions. It also checks the
rounded reciprocal factorials in the exponential polynomial against the source.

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

## M7. Application checks

[PID Robot](../../examples/apps/pid-robot/README.md) now calls the portable
sine and cosine in its motion and sensor models. The old loop could fail
to reduce a heading of `1e20` radians. The test for this input runs only
on the candidate. [XOR MLP](../../examples/apps/xor-mlp/README.md)
replaces its local exponential and hard cutoff above 709. Its sigmoid
uses a nonpositive exponent on both branches. Each manifest selects
just the functions the application uses. The
[streaming report](../../examples/apps/stream-report/README.md) exercises
the shared statistics implementation under a single fixed heap page.
Its JSON includes an integer percentage. The independent mean and variance
checks in M1 and M4 cover floating-point accuracy separately.

### Reproduce the checks

Run the [serial suite](../../benchmarks/development/numerics/verify.sh)
on the current release-profile tools. This includes the independent
comparisons, the portable package, the navigation and invoice clients and
the three application test suites. The two before/after commands need
Python 3.11+ for TOML parsing, a previous default release CLI, the corresponding source tree, GNU time
at `/usr/bin/time` and the prerequisites in M0. Set `previous_mb` to
the absolute path of the saved compiler. Keep the reports outside the
checkout. These commands create a fresh directory for the comparison.

```sh
work=$(mktemp -d)
mkdir "$work/baseline"
git archive c467c668 -- crates/memobits-core/portable examples/apps/pid-robot \
  examples/apps/xor-mlp examples/apps/stream-report | tar -x -C "$work/baseline"
suite=benchmarks/development/numerics
bash "$suite/verify.sh" "$work/numeric"
python3 -B "$suite/app_accuracy.py" --before-root "$work/baseline" \
  --before-bin "$previous_mb" > "$work/accuracy.json"
python3 -B "$suite/applications.py" --before-root "$work/baseline" \
  --before-bin "$previous_mb" > "$work/applications.json"
```

[Wrapper checks](../../benchmarks/development/numerics/app_accuracy.py)
export the application's actual math helpers as optimized scalar functions
in temporary libraries. Node calls them directly on a uniform grid with
both signed zeros. The PID interval is [−π, π]. The XOR interval is
[−20, 20] plus ±709.5 and ±745. MPFR supplies the trigonometric and
exponential targets. The sigmoid target uses 100 decimal digits before
conversion to binary64. The grid measures these helpers independently
of the training sequence and track trajectory.

The [paired driver](../../benchmarks/development/numerics/applications.py)
builds ordinary Core and Component files with the corresponding compiler
and source dependency tree. It compares the entire source transcript
from each version with both sets of artifacts on the candidate runtime.
Each [Chromium page and Worker](../../benchmarks/development/numerics/app_browser.cjs)
also verifies the Core SHA-256 and matches that transcript. These are
trusted local modules. The harness supplies only the PID console imports.

Three warmup pairs precede ten measured pairs with alternating order.
Build times include CLI startup, source loading and output replacement
with no cache directory. Native execution times include the timing tool,
process launch and cold engine setup. RSS measures the native process.
Browser times include only `main()` and its callbacks on fresh instances
of compiled modules. Page counts cover linear memory including the stack.
A private memory has no observable end count. Neither process RSS nor an
unchanged page count proves that guest allocations were released.

### Local results

The [raw samples](../../benchmarks/development/numerics/linux.csv) retain
each timing and process RSS, including outliers. The [artifact ledger](../../benchmarks/development/numerics/linux.json)
records tool and module hashes, memory limits, browser observations and
errors. This Linux x86-64 run used a Ryzen 9 9950X, rustc 1.99.0, default
release tools, Wasmi 2.0.0, Wasmtime 38.0.4, Chromium 161.0.8219.4 and
the normal CLI fuel budget. The candidate CLI was built without a revision
stamp. Its executable hash identifies the measured binary. No optimizer
flags were passed for the full application comparison.

The table shows before → after medians in milliseconds. Native and browser
columns have different timing boundaries.

| Application | Build | Wasmi | Wasmtime | Chromium page | Chromium Worker |
| --- | ---: | ---: | ---: | ---: | ---: |
| PID Robot | 14.53 → 18.26 | 21.42 → 22.44 | 38.21 → 38.16 | 0.785 → 0.740 | 0.745 → 0.730 |
| XOR MLP | 9.75 → 13.85 | 70.50 → 54.99 | 54.01 → 51.36 | 8.385 → 6.953 | 8.283 → 6.900 |
| Stream Report | 80.89 → 87.98 | 5.62 → 5.89 | 60.96 → 62.86 | 0.058 → 0.060 | 0.048 → 0.048 |

| Application | Core bytes | Component bytes | Linear memory pages | Median peak RSS in KiB, build / Wasmi / Wasmtime |
| --- | ---: | ---: | --- | --- |
| PID Robot | 34,544 → 42,108 | 35,321 → 42,885 | 17 before and after each call | 16,832 → 17,664 / 10,240 → 10,112 / 17,654 → 17,964 |
| XOR MLP | 12,902 → 14,618 | 13,268 → 14,984 | 17 before and after each call | 15,744 → 16,768 / 9,600 → 9,600 / 16,384 → 16,512 |
| Stream Report | 82,784 → 87,077 | 82,841 → 87,134 | private, minimum and maximum 18 | 23,068 → 24,260 / 10,112 → 10,112 / 19,478 → 19,432 |

The PID transcript matched across builds, including the three step counts
606, 607 and 607. XOR trained for 4,000 epochs and classified all four
inputs. A separate profile generation and use run preserved that result
on both Core engines and Component. The streaming example returned 42. To check the profile separately,
use a fresh path for training. That step only writes a profile.

```sh
mb=target/release/mb
project=examples/apps/xor-mlp/project.toml
"$mb" build --project "$project" --profile-generate "$work/counts"
"$mb" build --project "$project" --profile-use "$work/counts" --optimize --core --output "$work/xor.wasm"
"$mb" run "$work/xor.wasm" --engine wasmi
"$mb" run "$work/xor.wasm" --engine wasmtime
"$mb" build --project "$project" --profile-use "$work/counts" --optimize --output "$work/xor.component.wasm"
"$mb" run "$work/xor.component.wasm"
```

- For 2,050 arguments per PID helper, maximum absolute error in both
  functions fell from 6.02e−12 to 1.11e−16. Each finished within one
  representable step. Rebuilding the old client with the new compiler
  produced 34,574 Core bytes. Most growth came from replacing the old
  limited-range approximation with bounded reduction for all finite angles.
- For 2,054 arguments per XOR helper, the old exponential clamped
  `exp(745)` to a finite value. The candidate matched the overflow class,
  and the maximum finite error was one step. The sigmoid's maximum error
  fell from 36 steps to two. A first portable exponential ran slower than
  the old client in Chromium. In an exploratory trial, retaining the original
  division order while unrolling the loop took 8.445 ms on the page. Using precomputed reciprocal
  factorials took 6.975 ms in the same comparison. This second variant
  also uses a single power of two for exponents −31 through 31. It can
  change low bits. Both variants kept the same sampled maximum errors
  for `exp` and `pow`. The final optimized scalar sweep library grew from
  21,143 to 22,091 bytes.
- The old XOR client still compiled to 12,902 bytes on the candidate.
  The new client pays for the wider range and the unrolled polynomial.
  The extra bytes buy a measured reduction in XOR runtime on Wasmi and
  Chromium. Wasmtime wall samples overlap substantially, with occasional
  runs above 110 ms on both versions. The shorter PID and streaming
  browser trials are also sensitive to timer resolution and tiering.
- The Stream Report application source stayed the same. Its larger
  artifact includes the revised running mean and moment code. It kept
  its one-page fixed heap. There was no clear execution speedup.
- All three uncached builds cost more. To isolate import selection the
  driver also rebuilds temporary copies with all portable exports selected.
  Selecting only sine and cosine reduced PID build time from 26.65 to
  16.38 ms in that comparison. Selecting only exponential reduced XOR
  from 23.69 to 12.97 ms. Both selections preserved the exact candidate
  Core bytes. The comparison with the original applications still
  includes loading and checking the newly added dependencies.

### Verification scope

The serial suite ran five Python reference tests, 99 portable package tests,
three navigation tests, one invoice test and 18 PID, five XOR and six
streaming tests. Its 430 Core build records include different optimizer
and allocator configurations. Some configurations emit identical bytes.
For each record the page and Worker checked the same Core file as the
native engines. The direct V8 scalar sweep is a separate library test.

The Linux default workspace passed 3,096 Rust tests. The light CLI and
runner passed 1,697. Both profiles also passed the two individually
invoked memory workloads. The [guide](../../examples/guide/README.md)
passed all 436 tests with working source and standalone runs. Local checks
included formatting, workspace checking, Clippy with warnings denied,
the editor timing feature, [Core](../compiler/tools/v3-matrix.sh) and
[owner](../compiler/tools/owner-matrix.sh) application matrices, and
57 [host commands](../compiler/tools/host-matrix.sh). Browser hardware
checks used diagnostics and test devices. Physical hardware, other
operating systems and browsers, and remote CI were outside this run.
