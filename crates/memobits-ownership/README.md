# memobits-ownership

The combined check and a fresh editor revision can [split validated
functions](src/parallel.rs) into contiguous ranges. At least 256 functions
and 128 with five or more total locals, values and blocks are required.
The caller participates, with at most two extra workers and at most one
parallel ownership check per process. Partial editor revisions and the
individual move and loan APIs remain serial. When a worker cannot start,
the caller checks its range. A worker panic propagates. Merge by function
order, with all move diagnostics before any loan diagnostics.

`check_moves(&Program)` performs a first-stage availability check over a valid
typed IR control-flow graph. Each parameter, including a reference handle, begins available. Other
locals become available after assignment or initialization. A `Consume` makes
a local or temporary unavailable; `Read`, `Borrow`, and `Share` require availability without consuming the source. Assignment
evaluates its value before restoring the target, including `x = x`. Lowering
never emits `Consume` for primitive values (it emits `Copy`, a `Read`), so only
aggregates and reference handles become unavailable after a use; the pass itself
is type-agnostic.

At joins, a value is available only if every incoming path has it available.
Loops are iterated to a fixed point. Unreachable blocks are ignored. The pass
reports BE001 at the original operand use, BE003 for malformed IR, and BE004 when an
assignment marks an immutable local as a reassignment rather than an
initialization.

This pass does not prove borrow lifetimes, mutable sharing, dominance, or all
language ownership rules. Call it only on IR produced after successful name
and type analysis.

`check_loans(&Program)` is a separate experimental pass over validated typed
IR. Run it alongside `check_moves` when both availability and loan checks are
needed. It tracks reference provenance through captures, reborrows, assignments,
and block parameters; reference liveness ends after its last use. It checks
owner writes and consumes, overlapping `Share` access, call argument loans,
and repeated live `Share` loan sites in loops. BE005 reports loan conflicts in source terms (for example "cannot write `l.a.x`
while it is shared") with notes at the place where the live loan began and where
it is used later; identical diagnostics (same code and span) are reported once.
Invalid IR is rejected with BE003. General reference-valued function returns
remain unsupported and are reported with BE006. A bounded borrowed String
Option result form carries explicit source provenance through its dedicated
analysis and lowering path; it does not enable general returned-reference
provenance. This pass is conservative at control-flow joins and does not
implement complete language-level borrow semantics.

Struct owners follow the array rules: `StructNew` consumes its field operands,
`FieldAddr` reads (not consumes) its owner (a struct local or a reference to one) and
creates a loan. `Extract` (destructuring) reads or, last, consumes its owner like any
other owner operand. Whole structs move like arrays (`Assign`, `Capture`, call arguments,
returns, join arguments); a field write or a move while a borrow of the struct is live
is BE005, and two `Share` arguments of one struct in a call are BE005. A2 and A3
(nested structs, array fields, arrays of structs; mixed `FieldAddr`/`ElementAddr` chains)
needed no new rules beyond the paths below.

Enums (B1) need no new rules: `EnumNew` consumes its payload operands, an enum owner moves
as a whole value (BE001 afterwards), and a `Borrow` of an enum owner is a loan rooted at its
place. With no projection into an enum yet, every access overlaps the whole enum
(BE005 for an assignment, move or conflicting reference while one is live).

Owned `match` (B2): `EnumTag` is a read and `VariantExtract` follows `Extract` (a read, or the
consuming use on the last payload of an arm). `Switch` is a branching terminator like
`Branch`: its tag and edge arguments are operands, and availability and liveness flow along
each edge, so a payload move is legal only on its arm's path and an enum consumed in some
arms is unavailable after the join (BE001). Lowering moves the scrutinee into a hidden local
first, which is the single consume of the source value.

Borrowing `match` (B3): `VariantAddr` is an address instruction like `FieldAddr` whose loan
path step is `Step::Variant(variant, field)`. Different variants of one enum overlap (shared
storage); the same variant's different payload fields are disjoint. A live payload borrow
therefore blocks writes to the scrutinee place or its enclosing places (BE005, with the place
rendered as `` `l.a::Rect.0` `` in the "borrowed here" label) and allows disjoint places.

Field-disjoint loans (A4). Provenance and loans track *places*: a root (local, temporary,
reference parameter, or external) plus a projection path of steps `Field(i)`,
`Const(n)` (an index that is an integer `Constant` instruction) and `Dynamic` (any other
index). `Borrow` keeps the owner's path; `FieldAddr` and `ElementAddr` extend it by one
step (a path below an external root is not extended). Two places overlap when they have the
same root and every step of the shorter path may equal the corresponding step of the longer
one: distinct fields never overlap, distinct constant indices never overlap, a dynamic index
may equal any index, and a prefix (a parent) overlaps everything below it. External roots
overlap each other. This rule is applied to loan creation, loads, stores, owner moves and
assignments, terminator operands and call arguments (`f(l.a.share(), l.b.share())` and
`f(m[0].share(), m[1].share())` pass; `f(m[i].share(), m[j].share())` does not). Two
refinements keep chains precise: an address value used exactly once as the base of another
address instruction (`g.rows` in `g.rows[0]`) is path computation, so its creation is not
checked as an access of its own place; and a loan that is live only as an ancestor of a live
reference does not conflict by itself, the live descendants cover the memory still
reachable. When in doubt, places overlap.

Run tests with `cargo test --offline -p memobits-ownership`.

`check_ownership(&Program)` combines availability and loan analysis and is used
by CLI and backend gates. It validates the input once, then gives both
workers the same immutable checked program. The standalone entry points
still validate independently. Only fixed-point propagation collects loan
metadata. Diagnostic replay computes one reversible change per instruction.
A change replaces one slot, swaps two slots or leaves the state unchanged.
Replay observes the outgoing loans, restores the incoming state for conflict
checks against the converged table, then commits the change. A block
copies an ordered map of nonempty slots. Roots, loans and direct loans are
shared within this function check until a join grows them. Original IR slot
numbers index the liveness bits. Omitting slots with three empty sets does
not discard nonempty facts about holders that happen to be dead.

Reference availability covers locals, temporary handles,
and block arguments; joins require availability on every incoming path. Edge
arguments bind target parameters simultaneously without making an unavailable
argument available. This IR support does not enable source or Wasm references.

Reference transport through Capture, assignment, and CFG arguments requires
Consume. Explicit Borrow instructions create reborrows with a fresh loan site;
nonconsuming handle duplication reports BE002. Relocation is rejected while
conflicting descendant loans remain live. Store through a local share handle
requires a mutable binding; incoming share parameters retain write permission
without `var`. Scalar Load instructions produce snapshots, not memory views.

## Loan dataflow

One [instruction context](src/loans/check.rs) borrows the immutable program,
function, loan metadata, constants and intermediate addresses for the entire
function. Each instruction receives its own incoming provenance, active
loans on both sides and diagnostic buffer. The context owns no snapshots.

The checker computes liveness to a fixed point over reachable blocks.
The first successor initializes the outgoing row. Later edges remap
parameters in a scratch row before union. The same scratch row then
computes the block entry. Only changed entries feed the next sweep.
A terminal block keeps an empty outgoing row.
The converged successor entry masks also bound forward propagation.
An SSA temporary absent from a successor's live-in set need not be copied
into that block. All local facts are retained because a write can reach
a container indirectly through a view. Parameter replacements read the
entire predecessor state before filtering. This includes swapped arguments
on a self-edge. A plain assignment shares immutable provenance until a
join or partial update needs its own copy. The entry masks are released
before diagnostic replay.

When converged loan metadata is empty, no live slot can produce an
active loan. Replay skips the instruction boundary matrix in this case.
It still checks provenance, moves, transport and borrowed returns. Otherwise
replay starts at the block's outgoing row and marks terminator uses.
Walking backward, it records each bit that changed and the number of
changes per instruction. Forward replay reverses those flips in order,
including both changes when a statement reads its own destination.
The reusable storage holds one live row, instruction counts and flips.
The fixed-point solver still needs block entry and exit rows. Tests
compare forward replay with a dense per-boundary oracle.
Move analysis reuses independent buffers for the incoming snapshot
and alternative edges. Each branch or switch arm starts with a fresh copy
of the state after evaluating the condition or tag.
A block with N instructions has N + 1 boundaries. The last boundary includes
terminator operands even in an empty block. The next instruction uses the
preceding instruction's outgoing active loans while the older provenance
remains available for the current diagnostic. Active entries borrow the
converged loan metadata. They track direct reachability separately from
ancestor membership and visit conflicts in loan identity order. The first
overlap wins regardless of hash seeding or insertion order.
Read-only checks borrow operand facts. Ancestor traversal borrows the loan
set when it already contains every parent and expands a private copy only
for missing ancestors. Cycles cannot enqueue a loan twice.

Each edge reads all arguments from the unchanged predecessor. Validated
block parameters have distinct destinations and can arrive in any slot
order. An empty argument masks the predecessor's old destination without
erasing information from other paths. First delivery (even empty) and
subsequent growth schedule the successor in forward sweep order. Self-edges
and edges to earlier blocks can schedule the next sweep. Transfer reads the
block input and immutable IR, never the accumulating loan metadata. Only
diagnostic replay reads that converged metadata.

List conflict labels retain the same index and field path as array labels.
For example, `rows[_].a` denotes field a at a dynamic position. The
checker computes the set of ancestor loans once per call and still checks
every argument against active loans and other arguments. See the
[diagnostic regression](../memobits-cli/tests/loan_diagnostics_cli.rs).

## Incremental ownership checks

`OwnershipCache` borrows one immutable pass input. Check that input first.
Structural errors return `Err`. Ownership errors return a nonempty vector
in `Ok`. Either failure resets reuse. Moves precede loan diagnostics in
program order. The [Wasm input gate](../memobits-wasm/src/lib.rs) rejects
both failure forms.

`CheckedRevision` owns an editor snapshot only after both checks succeed.
A uniformly translated body can reuse a successful check at the same
slot after the IR verifier establishes complete equality in the original
coordinates. Errors always use the current revision's sites and labels.
Move checks read local IR. Loan checks also consult referenced types and
direct callee signatures, including the source of a borrowed result.
Indirect calls use the signature in local IR. The editor can therefore
reuse ownership checks when changes to heap summaries or possible indirect
targets require [structural validation](../memobits-ir/README.md#incremental-validation)
of an otherwise unchanged caller. Extend the dependency test if either
analysis starts consulting other functions' bodies.
