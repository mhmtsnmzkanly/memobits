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
