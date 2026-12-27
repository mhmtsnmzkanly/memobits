# Opt-in Wasm dispatch

The Wasm backend exposes `compile_core_optimized` with the same arguments
as `compile_core_cached`. Both validate the program and use the existing
frame and ABI machinery. The dispatch policy participates in the shared
function-body cache key. The default encoder keeps the control flow of
revision `4ceb8b0e`.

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
j − i − 1. The table layout requires 8 through 256 blocks. Outside this
range functions retain their existing dispatch. A four-way comparison
chain was faster than a table on Wasmi in the initial trial.

## Fallthrough

An unconditional transfer to the immediately following table block
can fall through its closing `end`. The encoder still stages and assigns
edge arguments before that point. Nested conditional arms, backedges
and jumps across any intervening block keep their explicit branches.

## Checks

The `dense_dispatch` tests in `memobits-wasm` exercise switch eligibility,
count emitted branch tables with wasmparser, execute all arms in wasmi,
and switch cache policy in both directions. For generated task dispatch
compare the [task-flow workload](../../benchmarks/task-flow/src/main.mb)
with both policies. Inspect each body's branch tables separately because
the ordinary program-counter dispatcher already emits its own table.

## Resumed payloads and descriptor loads

Count SSA uses across instructions and terminators, including edge arguments.
When a primitive enum or record extraction feeds exactly one adjacent
initialization, the load can write the destination Wasm local directly.
The same proof covers List length, List capacity and String byte length.
An address-taken binding or an aggregate retains the regular path. This
removes a temporary write and read. Local numbering, task layout, cancellation,
cleanup, tickets and the 64-transition budget stay unchanged.
