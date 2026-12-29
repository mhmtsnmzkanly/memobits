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
