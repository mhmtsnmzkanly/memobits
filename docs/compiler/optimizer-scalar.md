# Repeated scalar work and loop invariants

These opt-in rules operate on verified typed IR. Both recognize a capture of
the left operand immediately followed by a binary operation that reads the
capture and the right operand. Both inputs must be immutable, owned integer
parameters of at most 32 bits. An immutable binding inside a loop could be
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
indexes earlier results by operation and ordered parameter IDs. Each duplicate
becomes a read of the first result, retaining the duplicate's output ID and
span. Its preceding capture remains in place. A fresh table for each block
keeps the definition before every replacement in the same dynamic execution.
No expression is propagated across a join.
