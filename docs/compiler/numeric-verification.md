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
