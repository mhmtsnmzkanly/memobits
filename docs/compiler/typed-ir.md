# Typed intermediate representation

## Boundary

`memobits-ir` holds compiler data independently of syntax, project loading, and
name resolution. Analysis produces this representation after successful name,
type, and structural control-flow checking. Structural IR validation, source
analysis, and ownership checking run as separate checks. See the
[implementation plan](../roadmap.md) for the executable subset.

### Verification boundaries

| Boundary | Checks | Failure behavior |
| --- | --- | --- |
| [Lowering](../../crates/memobits-analysis/src/lower.rs) | Validate standalone and resolved programs, including each candidate recovery program | Reject invalid IR before handing it to consumers |
| [Program validation](../../crates/memobits-ir/src/validate/mod.rs) | Type shapes, control-flow targets, local and value IDs, operand types, owner cleanup, escaping loans and ordered source ranges | Return structural errors in traversal order |
| [Ownership](../../crates/memobits-ownership/README.md) | Validate once per combined request, then check availability and conflicting loans | Keep structural failures separate from move and loan diagnostics |
| [Emission](../../crates/memobits-wasm/src/lib.rs) | Check raw input independently, including ownership and export rules | Reject invalid programs before encoding |
| [Function erasure](../../crates/memobits-wasm/src/function_values.rs) | In debug builds compare blocks, entry, parameter slots, spans, erased signatures, local and value types and indirect-call records with validated input | Fail verification before encoding if the conversion breaks its contract |

[Program::validated](../../crates/memobits-ir/src/program.rs) returns an
opaque view borrowing exactly one immutable program. The backend shares
this structural proof with both ownership checks. Mutation requires ending
the borrow and validating the new revision. Public raw input and the output
of each typed pass still pass through validation.

Function erasure borrows the input when the full scan of signatures,
locals, SSA values, struct fields and enum payloads finds no function types
or recognized function wrappers. A validated indirect call requires a
typed callee. The borrowed path keeps empty per-function call maps.
Otherwise the emitter clones and rewrites a private program. Debug builds
verify both paths against the original program.

For a copyable field read such as `panel.size?.width`, lowering saves
the address of the optional field once. `EnumTag` reads through that
borrow. Only the `Some` edge takes a `VariantAddr` and reads the field.
The parent remains available, and a temporary parent is released after
the edges join. The same path supports indexed places and borrowed
receiver methods. Owned receivers retain their consuming extraction.
See the [regression tests](../../crates/memobits-analysis/tests/outcomes.rs)
and [fixed-pool checks](../../crates/memobits-cli/tests/alloc_layer.rs).

IR spans use half-open byte ranges. Zero-width spans and absent optional
locations are valid. Reversed ranges are rejected. The IR has no source
text, so file bounds and UTF-8 boundaries require the caller's source
snapshot. The erased representation stores indirect signatures separately
and no longer has typed function values. It requires a representation-specific
check. Future typed transformations must validate their output before erasure.

See the [corruption tests](../../crates/memobits-compiler/tests/verification.rs).

Type inference must remain in one analysis traversal. The checker should retain
typed expressions and resolved local/function identities, then lower them to
control flow. Re-running a second, slightly different inference algorithm in the
backend would allow analysis and execution to disagree.

## Identity and source mapping

Functions use canonical module/declaration identities. Locals receive distinct
IDs per function, including shadowed bindings. Basic blocks and temporary values
also receive function-local IDs. Instructions retain the original source spans
of operations and operand uses. Compiler-generated edges may have no source
span; they must not invent positions in user source.

Resolve each span against the source table owned by the same checked
revision. The IR validator checks range order. Only a client with the
source text can check the file identity, byte length and UTF-8 boundaries.
The [revision test](../../crates/memobits-compiler/tests/snapshot.rs)
moves a division across Unicode comments and different line endings.
Both core and component trap tables must still identify `84 / n`.

## Effects and changes to IR

`InstructionKind::effects()` reports traps, allocation, memory reads and
writes, and host effects. Its `is_pure()` predicate only tests those flags.
For example, an assignment can change a local and a capture can consume an
owner even with all five flags clear. Check operand modes, local definitions
and uses, loan provenance, owner cleanup, control dependencies and possible
divergence independently. Treat an unknown call as potentially performing
all effects. A recursive cycle can diverge even without a host call. The
[transitive summary](../../crates/memobits-compiler/tests/effects.rs)
remains an experiment.

The [pass driver](../../crates/memobits-compiler/src/passes.rs) builds an
immediate dominator tree from reachable blocks in reverse postorder.
Block parameters are available at entry. An instruction output becomes
available after its definition. Arguments to successor blocks are uses
in the predecessor terminator. Unreachable blocks still need structural
validation. Each pass gets a fresh dominance and ownership check.

Before any [approved transform](../roadmap.md#compiler-decision-gates),
establish structural validity and ownership on the input. After a rewrite,
discard stale analysis results, check definitions dominate all uses and
check edge arguments and cleanup on every exit. Repeat structural and
ownership validation before emission. Compare trap locations, host calls,
observable evaluation order and output with the unchanged program.
`Program::validate` alone cannot prove dominance or exclusive access.
[Negative emission tests](../../crates/memobits-compiler/tests/verification.rs)
exercise malformed IR and a structurally valid use after move across
application, library and component output.

## Control flow

Blocks contain ordered instructions and one terminator. Conditions branch to
blocks, loops have backedges, and break/continue target their enclosing loop.
Returns terminate the current path. A block that cannot complete normally must
not produce an ordinary Unit result merely because it has no tail expression.
Short-circuit operators require branches so the right operand is not evaluated
on the skipped path.

## Ownership operations

Operand uses distinguish reading from consuming ownership. Arithmetic,
comparisons, and conditions read their inputs. Binding transfer, owned argument
passing, assignment transfer, and return consume move-only inputs. Primitive
values copy implicitly. Compound assignments read and then write the destination.
Borrow and share operations preserve their access distinction in the IR.

Multiple assignment stages all right-hand values in order before it captures
any destination indices. Staging consumes an owner and snapshots a scalar.
Each temporary participates in ordinary exit cleanup. Whole local writes
use `Assign`. This includes a mutable owned aggregate parameter whose incoming
value already resides in a callee-owned slot. A replacement consumes a
same-typed staged local and can restore a moved slot. It cannot initialize
a parameter a second time. A projected owner write exchanges the old value
into the staged local for cleanup. Scalar projections use `Store`.

Move analysis propagates availability for locals and temporaries through the
control-flow graph. A use after a move on any reachable incoming path is an
error. Loops require a fixed point; checking only one traversal of a loop body
would miss reuse on the next iteration. Reinitialization restores availability
when permitted by the binding's mutation rules.

Move checking computes available, unavailable or mixed availability at
reachable block entries, then replays the same transfers for diagnostics.
Mixed slots are unavailable for reads and moves. Cleanup can use this
distinction to tell a definitely empty local from one that may still own
a value on an incoming path.

`EndStringLocal` marks an owned String local's lexical exit. Lowering emits
it on fallthrough, return, break and continue, using local IDs to distinguish
shadowed bindings. Results move out before the marker. It invalidates the
binding even if its value was already moved, and a loan may not survive it.
Static literal bytes require no runtime action.

## Verification targets

- Repeated arithmetic reads of one scalar remain valid.
- Repeated owned transfer of an aggregate is rejected.
- A move on one reachable branch is reflected at the join.
- Loop backedges preserve move state across iterations.
- Shadowing gives the new binding a fresh identity.
- Call arguments retain left-to-right evaluation order.
- Library roots exclude unrelated application entry code.

Aggregate layout and Wasm emission consume validated IR. A function-local
`(borrow T)?` can store a read-only handle in its `Some` variant. Enum
creation, consuming local transfer and extraction preserve its loan. IR
validation gates signatures, nesting, wrapper addresses and block parameters.
This reference-wrapper subset does not by itself authorize heap-backed
reference payloads or general wrapper transport; owner cleanup is implemented
for the owner forms accepted elsewhere in the IR. The IR is an internal
compiler format.

## Current lowering and validation

The IR data model and its validator are implemented. Functions carry an explicit
mapping from parameters to initialized local slots. The ownership gate
checks availability and loan conflicts for supported internal borrow/share uses.

Standalone analysis now retains expression types and resolved identities with
per-function expression IDs. Standalone lowering uses those retained facts and
returns structurally validated IR. Source diagnostics prevent IR from escaping.
Project-wide retained facts and lowering preserve canonical identities across
local modules and feed the same ownership and Wasm pipeline.

`Capture` materializes an operand before subsequent side effects. Owned call
arguments consume the original local at capture time; arithmetic reads snapshot
the value without moving the local. Binary left operands, local callees, and
compound-assignment destinations are captured before later expressions execute.
Short-circuit right operands remain in conditional control flow.

### Scalar passes

The [optimization planner](optimization-planner.md) selects
passes from checked IR with `mb build --optimize`. Production flags remain opt-in.

The [scalar implementation](../../crates/memobits-compiler/src/passes/scalar.rs)
runs only on request. Folding scans SSA definitions once in storage order.
It accepts matching decimal integer operands at all eight widths and
signs. Checked arithmetic uses [Core](../../crates/memobits-core/src/integer.rs).
Comparisons use the represented numeric value. Signed `MIN % -1` is zero,
and signed `MIN / -1` stays checked.
Overflow, zero divisors, unsupported operations and unknown inputs keep the
original instruction and span. It never propagates through a mutable local.

Dead code elimination selects a successor only for a known boolean. It
retains the chosen edge arguments, walks reachability from the entry and
renumbers blocks and values together. In the remaining blocks, a
[backward liveness walk](../../crates/memobits-compiler/src/passes/scalar/liveness.rs)
can remove chains of unused primitive computations proven to have no
effects and no possible trap. It follows single initializations of ordinary
immutable locals through their temporary values. Calls, potential traps,
mutable writes, moves from locals and loop back edges stay live. Shared
operand visitors cover instruction operands, switch defaults and edge
arguments. Functions with nonprimitive locals or SSA values skip pruning.
Automatic pruning also checks transitive callees before removing an
unreachable call, since a dependency can affect imports or heap diagnostics.
See [execution comparisons](../../crates/memobits-cli/tests/optimization.rs)
and [measurements](research.md#scalar-pass-comparison).

### Fixed array proofs

Lowering sets `ElementAddr.bounds_proven` to false. The
[fixed-index pass](../../crates/memobits-compiler/src/passes/bounds.rs)
can set it for a fixed array or a reference to one. The array type
determines the length even through a mutable alias. The immediately
preceding instruction in the same block must define the index SSA value
as an integer constant. Its value must fit the declared width and lie
in the half-open interval from zero to the array length.

[IR validation](../../crates/memobits-ir/src/validate/mod.rs) repeats the
proof before emission. A forged or stale flag is an error. The flag
discharges only the unsigned comparison and its trap. Address calculation,
the original loan, access mode, owner, stride and element layout remain
unchanged. Each nested array dimension needs its own proof. Dynamic
indices, lists and boxes never receive this proof. See the
[negative cases](../../crates/memobits-compiler/tests/pipeline.rs) and
[boundary and alias tests](../../crates/memobits-cli/tests/optimization.rs).
