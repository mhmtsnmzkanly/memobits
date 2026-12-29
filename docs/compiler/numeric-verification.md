# Numeric verification

The [numeric rules](../language/rules.md#4-numbers-and-text) define checked
integer arithmetic, explicit alternatives, bounded shifts and saturating
float-to-integer casts. The [core reference checks](../../crates/memobits-core/tests/numeric_reference.rs)
exercise signed and unsigned widths from 8 to 64 bits against independent
wide arithmetic, including boundary products and shift counts.

The [CLI differential checks](../../crates/memobits-cli/tests/numeric_differential.rs) compare source and baseline and optimized Core execution for 64-bit boundaries, float casts, NaN, infinities, signed zero and division traps.

The analysis evaluator converts integers directly to the requested float
width. Going through f64 can round a 64-bit integer to an f32 midpoint and
then round in the wrong direction. The analysis unit test covers this case
with a value one integer above a midpoint. Wasm lowering uses the direct
conversion instructions.

Run the focused checks with `cargo test -p memobits-core --test numeric_reference`
and `cargo test -p memobits-analysis integer_to_f32_rounds_once`.

## Integer language matrix

The [CLI matrix](../../crates/memobits-cli/tests/numeric_matrix.rs) generates
bounded programs for all signed and unsigned widths. It checks every integer
cast pair at seven boundary values against modular arithmetic, and checks
division, remainder and shifts against independently calculated results.
Successful programs run from source and as baseline and optimized Core Wasm.
Separate cases check static diagnostics and dynamic traps for overflow, zero
divisors and out-of-range shift counts.

Run `cargo test --locked -p memobits-cli --test numeric_matrix` for the matrix.
The checks cover selected boundaries, not every possible operand pair.

## Literal and expression regressions

The [language regression tests](../../crates/memobits-cli/tests/review_language.rs)
compare module and local f32 literals at a rounding boundary and check static
arithmetic diagnostics in extension methods and anonymous functions, and
compound shifts with folded counts and shared targets. They also check that
type-only analysis preserves shift diagnostics. The analysis unit test bounds
evaluations of a right-nested division expression. Constant results are cached
for the diagnostic walk of each function body.

```sh
cargo test --locked -p memobits-cli --test review_language
cargo test --locked -p memobits-analysis nested_division_evaluates_each_node_once
```

See [numeric accuracy and portability](../development/numerics.md) for the independent MPFR reference and Chromium matrix.

## Arithmetic inside integer casts

A literal tree of same-width primitive floating additions, subtractions,
multiplications and divisions can prove a subsequent integer failure.
For example, `1 / ((1.0f32 - 1.0f32) as i32)` now reports LE002 during
checking. With a dynamic input in place of a literal, a zero divisor still
traps at execution. Float division by zero itself remains valid. Each
intermediate uses the declared width and the cast retains its saturation
and NaN rules. The [differential suite](../../crates/memobits-cli/tests/numeric_differential.rs)
checks adjacent valid cases and the dynamic counterpart. This can reject
a previously accepted program with a provable integer failure.
