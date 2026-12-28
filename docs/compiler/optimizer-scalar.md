# Repeated scalar work and loop invariants

These opt-in rules operate on verified typed IR. Both recognize a capture of
the left operand immediately followed by a binary operation that reads the
capture and the right operand. Both inputs must be immutable, owned integer
parameters of at most 32 bits. Reject a parameter assigned, consumed or
exclusively accessed anywhere in the function, including a reinitialization
in hand-built IR. An immutable binding inside a loop could be
initialized on every iteration, so local bindings do not qualify.

The allowed operations are equality, inequality, ordered comparisons and
saturating addition, subtraction and multiplication. The general IR effect
summary conservatively marks binary instructions as potentially trapping.
The narrower proof here depends on integer comparisons being total and on
the [narrow saturation emitter](../../crates/memobits-core/src/overflow.rs)
using widened arithmetic, comparisons and clamping. It performs no division
or checked trap. Changes to this lowering require review of both rules.

## Reuse within one block

The [repeated computation pass](../../crates/memobits-compiler/src/passes/repeated.rs)
indexes earlier results by operation and parameter IDs. For equality,
inequality, saturating addition and saturating multiplication, the lookup key
orders the two IDs. Ordered comparisons swap their direction with the inputs,
so `x < y` matches `y > x` and stays distinct from `y >= x`. Saturating
subtraction always keeps the original order. Only lookup keys change.
The planner scores each additional match with the existing `ReuseScalar`
cost and verification gates.

The [stereo kernel](../../benchmarks/optimizer/stereo.mb) mixes two byte
channels with a common clamped sum and separate directional differences.
It checks asymmetric inputs and a sweep over all complementary byte pairs.
The [optimizer workload test](../../crates/memobits-cli/tests/optimizer.rs)
requires the rule to apply and checks the source and optimized output.

Each duplicate becomes a read of the first result, retaining its own
output ID and span. Its preceding capture remains in place. A fresh table for each block
keeps the definition before every replacement in the same dynamic execution.
No expression is propagated across a join.

## Hoisting out of cycles

The [loop pass](../../crates/memobits-compiler/src/passes/loops.rs) uses the
[inliner's cycle search](../../crates/memobits-compiler/src/passes/inline.rs)
with a 64-edge budget per candidate block. It moves at most 32 capture and
operation pairs per function to the end of the entry block, before its
terminator. Functions with edges into entry are skipped. The entry dominates
every reachable use and the incoming integers remain available throughout
the function. The original instructions keep their value IDs and spans.

A zero-trip loop or an untaken branch can now incur extra scalar work.
Neither rule moves calls, allocation, local writes, checked arithmetic,
memory accesses, loans or cleanup. Neither promises a runtime improvement.
Compare optimized and baseline execution for both short and long loops under
the [verification contract](verification.md), including signed and unsigned
saturation boundaries and zero trips. The module tests check the transformed
IR and refusal cases for changed inputs, different blocks and trapping
operations.
