# Wasm dispatch

The Wasm backend exposes `compile_core_optimized` with the same arguments
as `compile_core_cached`. Both validate the program and use the existing
frame and ABI machinery. The dispatch policy participates in the shared
function-body cache key. Both modes use the same basic-block routing.
Dense enum switch tables still require optimized emission.

## Task and enum dispatch

The task parser builds a state match in the generated poll method.
The backend examines the resulting IR switch using the same checks as
an ordinary enum match. A direct `br_table` requires contiguous tags
starting at zero, at least five numbered targets, forward edges and no edge
arguments. The table evaluates the tag once. Its default label selects
the explicit default or the last arm of an exhaustive match. Other
switches retain the compare chain.

The cutoff prices a lookup at 2.5 comparisons, with equal weights on
numbered arms. The mean crosses this threshold at five arms for both an
explicit fallback and an exhaustive final arm. The tests check the cutoff
against a byte model for tag loads, signed and unsigned LEB widths, nested
branches and fallthrough. The emitter uses the equivalent constant cutoff
to avoid recomputing instruction sizes. No switch speedup is attributed
to the introduction of IR cost scoring.

In the structured dispatcher, leaving the innermost label enters the
next block. A jump from block i to block j therefore uses label depth
j − i − 1. Structured routing covers 2 through 512 blocks. Larger
functions use comparisons to cap nesting. The number of switch arms
and the number of blocks are independent.

## Fallthrough

An unconditional transfer to the immediately following structured block
falls through its closing `end` after any edge assignments. A branch can
use `br_if` when the taken arm is forward and has no arguments. Inverting
the condition can let the other arm fall through. When neither arm
qualifies, both retain their explicit moves and jumps inside `if`.

For entry at block zero, only backward and self edges can restart at a
nonzero label. If there is at most one such label, dispatch needs at most
one conditional branch. Multiple nonzero targets or nonzero entry retain
the general table. See [control flow](architecture.md#control-flow-and-values).

## Single-entry loops

A structured header can branch to the immediately following body on
true and exit forward past it on false. If the body jumps straight back
to the header, all three edges carry no arguments and the header is the
only way into the body, emit a Wasm `loop`. The body cannot be the
function entry. Count incoming edges from all blocks, including switch
defaults and unreachable blocks. Saturation preserves the distinction
between one and multiple predecessors.

Keep the body label outside the loop. The false branch exits at depth
j − i to account for the loop label. The backedge uses `br 0` without
writing the program counter. All other shapes retain ordinary routing.
The backend test `native_loop_requires_exclusive_body_entry_and_preserves_the_exit_label`
checks a nonadjacent exit, entry through the body and a second incoming edge.

## Checks

The `dense_dispatch` tests in `memobits-wasm` exercise switch eligibility,
count emitted branch tables with wasmparser, execute all arms in wasmi,
and switch cache policy in both directions. For generated task dispatch
compare the [task-flow workload](../../benchmarks/task-flow/src/main.mb)
with both policies. Inspect each body's branch tables separately because
the general program-counter dispatcher can emit a separate table.

## Resumed payloads and descriptor loads

Count SSA uses across instructions and terminators, including edge arguments.
When a primitive enum or record extraction feeds exactly one adjacent
initialization, the load can write the destination Wasm local directly.
The same proof covers List length, List capacity and String byte length.
An address-taken binding or an aggregate retains the regular path. This
removes a temporary write and read. Local numbering, task layout, cancellation,
cleanup, tickets and the 64-transition budget stay unchanged.
