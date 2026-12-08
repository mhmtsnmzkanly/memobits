# Owned heap foundation

> **Design and implementation record.** “Current starting point” and staged
> progression notes capture the heap as it was introduced. Check the
> [roadmap](../roadmap.md) and [accepted decisions](../language/decisions.md) for the
> present implementation boundary.

This proposal follows the [accepted memory layout and ownership decisions](../language/decisions.md).
Storage placement is private to the backend. Owned aggregate transfers move,
borrows read, and shares grant exclusive mutable access. The heap follows
static data and grows at the end of linear memory.

## Initial String-heap checkpoint (historical)

The [Wasm backend](../../crates/memobits-wasm/src/lib.rs) reserves the first
16 bytes, then lays out the configured stack, the optional outcome return
cell, and reachable String literal descriptors and bytes. The initial Wasm32
memory covers these regions rounded up to 64 KiB pages. The fixed-memory and
concat-specific statements describe the first String heap slice; Lists, Boxes,
recursive owner release, and additional String consumers were added later.
Frame entry checks the stack bound, and normal return restores the stack
pointer. The [typed IR](typed-ir.md) records consuming operands,
initialization, reassignment, and control-flow edges. Cleanup is now emitted
for supported String, List, Box, and nested owner forms; the
[roadmap](../roadmap.md) identifies remaining unsupported placements.

The [static layout planner](../../crates/memobits-wasm/src/memory.rs) now
places the stack, outcome cell and literal regions using one checked cursor.
It preserves the current memory limit and leaves the cursor unchanged after
a failed reservation. The byte heap starts at the exclusive end of static data.

## First consumer

`let joined := left.concat(right);` borrows both inputs and initializes an
independently owned String. The inputs stay usable after the call. The
combined bytes remain valid UTF-8 and can be read with the existing String
operations or lent to an internal borrow parameter.

Concat can initialize a whole String local or replace a mutable whole
String local. Direct moves between local bindings transfer the owning
descriptor. Replacement evaluates the RHS first, so it can still borrow
the previous value. After evaluation, assignment releases the previous
allocation and installs the replacement. Moved and static slots have zero
provenance, so the same code handles mixed move paths. A self-move keeps
the descriptor in place.
A direct internal call can take multiple owned String arguments in any
parameter position. Arguments evaluate left to right. An earlier move from
a local stages the descriptor in a hidden immutable binding, which gets
lexical cleanup if later evaluation returns, breaks, or continues out of
the call. Invocation transfers the staged descriptors to callee parameters.
A trap discards the instance, including any staged allocations.
A function can return an owning local through a direct internal call whose
result directly initializes or replaces a whole caller local. A standalone
concat or direct String-returning call can also discard its result. The
statement binds the result to a hidden owner and ends its scope immediately.
An early exit during evaluation cleans up only owners already initialized.
Immediate `.len()`, `.byte_at()`, `.is_char_boundary()` and `.scalar_at()`
reads can also use concat or direct call results. A hidden local owns the
receiver before the offset is evaluated. It releases the allocation after
the read or on an early normal exit while evaluating the offset. A direct
internal `borrow string` parameter also accepts an explicit `.borrow()` on
a concat or owned String call result. The caller keeps that owner live
through later argument evaluation and the call. Cleanup releases it when
the call returns or when later argument evaluation exits normally without
invoking the callee. The existing reference rules prevent escape. A direct
owned String parameter can also take an inline concat or owned String call
result. The caller stages the owner during argument evaluation. Invocation
moves it to the callee. A normal exit before invocation releases it in the
caller. A whole mutable caller local can be passed as `text.share()` to a
direct internal `share string` parameter. The callee can replace it with
concat, a literal, or an owned local. Use a named local for a heap-producing
call result on the RHS. Replacement reads the RHS before releasing the old
allocation, then moves the new descriptor into the caller's existing slot.
The caller remains responsible for its eventual cleanup. Simply borrowing
or sharing that slot leaves its descriptor intact. Installing heap text through
a forwarded share or stored share alias remains gated. Owner cleanup and
transport now support many nested combinations, including Lists, Boxes,
tuples, arrays, and enums. A struct can take ownership of a named
`array<string, N>` when initializing a field. Its cleanup then releases the
array elements.

A direct `share Record` parameter can also replace one of its String fields.
The same RHS forms and sequencing rules apply as for a direct mutable local:
the RHS is staged before the previous field descriptor is released, and a
named local is required for a heap-producing call result. The caller keeps
the only owning descriptor and cleans it up after the call. Field loans remain
exclusive for the written field, while disjoint sibling field loans remain
available. Whole-owner reassignment of String-owning records is implemented
with RHS staging (F4); forwarding a share alias through an additional call
still has the specific gate described above.

`text.push_str(suffix)` appends a read-only String suffix and returns unit.
The receiver must be a named mutable String local or a direct `share string`
parameter. The exclusive loan covers suffix evaluation, so the suffix
cannot alias the receiver. Early exit during suffix evaluation leaves the
append unperformed. The implementation allocates through checked concat and
then replaces the descriptor. This slice makes no in-place growth or
capacity guarantees.
A nonzero descriptor provenance field points to the owned block's header. A move clears that
field in the source. Zero provenance covers static bytes and moved slots,
and cleanup skips either.

The private allocator takes two live byte ranges whose contents are
already valid UTF-8. Concat supplies the addresses and lengths from its
String descriptors. The allocator grows memory only as needed, after
checking the widened exclusive byte end and its page ceiling. A failed grow traps at the concat
call before publishing a descriptor or changing the allocator state.
Scope exit puts the block on a private free list. Concat tries the first
fitting block before extending the heap. Headers are four-byte aligned and
store capacity independently of the String's current byte length, so a
smaller reuse preserves the larger block's capacity. Blocks are reused
whole, and memory pages remain at their high-water mark. The existing
lexical gate still verifies scope exits and prevents unsupported escapes.

Primitive List push shares block reservation and release with String.
The [List design](features/list-slice.md) records its private growth rules and the
remaining element-access and ownership work.

## Audit of scoped allocation

At each reachable block entry, the IR validator requires every incoming
edge to agree on the heap bindings still in scope, even when their move
states differ. A callee must end all of its heap bindings before returning.
Heap capability propagates through direct arguments and returns, including
forwarding calls. A return stages the descriptor and clears the source
provenance before lexical cleanup. The caller receives the descriptor in its
private result cell and moves it into the new binding after staged argument
cleanup. Calls that may return heap text require this binding even on paths
that return static text. Static-only results retain ordinary String behavior.
The callee copies the incoming descriptor into its owned parameter cell
and clears the caller slot's provenance before executing the body.
Release uses the block address, so it preserves other live allocations
regardless of their order. The move and loan checks run before Wasm emission
and reject a move or release while a borrow remains live. Two inputs may
borrow the same String. Both reads finish
before the result is published. Copies target a freed block or a new extent
disjoint from both live inputs. These guarantees assume the generated guest controls its
memory. A host with access to the private outcome memory export must preserve
the guest's descriptors and bytes.

Regression cases exercise aliased input, recursive borrowing of a heap
String, reuse after a callee releases its allocations, and an intentionally
premature exit with a live borrow. Normal return, break and continue also
have page-reuse coverage.

## Progression to arbitrary ownership

1. The lexical consumer now uses the
   [shared descriptor layout](../../crates/memobits-wasm/src/string_descriptor.rs)
   to locate an allocation record and reuse freed blocks. Tests cover a
   larger block reused for a smaller request, then reused at full size.
2. Local moves now transfer the release obligation with the descriptor.
   Scope exit consults provenance, so mixed paths need no separate flag.
   Tests cover moving an older allocation while a newer allocation remains
   live, and moving on one branch while retaining the original on another.
3. Direct return transfers the result before dropping the callee's other
   owners. Tests cover early returns, a static alternative, forwarding and
   repeated reuse in the same Wasm instance.
4. Whole-local replacement releases the previous block after RHS evaluation.
   Tests cover live loans, moves on one branch, and repeated reuse.
5. Standalone discard reuses lexical cleanup. Repeated concat and call
   discards reuse one block within the same Wasm instance.
6. Immediate read-only receivers stay live through offset evaluation and
   reuse the same cleanup on fallthrough and early control flow.
7. Explicit temporary String borrow arguments use the same cleanup for
   direct calls and early exits during argument evaluation.
8. Inline owned String arguments transfer their staged owners at invocation
   or release them on a normal exit during later argument evaluation.
9. Direct exclusive parameters support whole String replacement with a
   proven caller-owned destination. Track ownership through forwarded
   shares and aliases before allowing them to install heap text.
10. Extend normal-exit cleanup to general temporaries. Verify exact returned bytes, mixed ownership
   joins, and bounded memory use under repeated source and standalone Wasm
   execution. A trap still discards the whole instance.

## Allocation and failure

For modules that allocate, compute an aligned heap base after the final
static byte, including the outcome cell when present. Leave the stack limit
fixed. Check size, alignment, address addition and page rounding before any
guest load or store that depends on the allocation. Use widened arithmetic
for the page calculation and keep allocation ranges within the supported
Wasm32 address space. A zero-byte result can use the empty static
representation.

The private guest allocator uses an end cursor and a free list of
whole blocks. Reuse a fitting aligned block when available and extend the
cursor when necessary. Grow memory only when the requested end lies past
the current page boundary. Preserve live addresses. Check the Wasm
`memory.grow` failure result before publishing an allocation or changing
the cursor or free list. A failed attempt leaves existing owners and free
blocks usable. A later allocator call can retry after space is freed.
Splitting, coalescing and tuning can follow measured need.

Keep allocation and deallocation in generated guest code so source runs
and standalone artifacts use the same mechanism. The runtime enforces the
module and engine memory limits and reports guest failures. For the first
consumer, translate size overflow or allocation failure into a controlled
guest failure with a source span. The caller's borrowed inputs stay intact.
The guest does not resume after a trap. A user retry runs in a fresh
instance, as it does for other [runtime failures](../../crates/memobits-runtime/src/lib.rs).
No host allocator imports or new manifest setting are needed for this slice.

## Ownership and cleanup

### Local structs with String fields

A plain local struct can own String fields alongside primitive fields. A
String field initializer can be a direct literal, a move of a named owned
String (an owned parameter, a literal binding, or heap text), a direct
concat, or a direct internal String-returning call. A named String holds
either a static literal descriptor, whose zero allocation makes release a
no-op, or heap text tracked by the heap facts, so the move is sound in both
cases. Bind a constructor that uses a String move, concat, or call directly
to a new local or return it. A whole-local move into another new binding transfers cleanup to
that binding. Read a String field by borrowing it from a named struct local.
A live field loan blocks moving or ending the heap-owning struct.

A direct internal call can take a `borrow` or `share` parameter for one of
these structs. Pass `record.borrow()` or `record.share()` directly from a
named owning local. The callee receives the address of the caller's struct
and can read or borrow its String fields. A share is exclusive for the loan's
duration; field writes through it remain gated. The caller keeps ownership and
performs cleanup. The whole-struct loan stays live through later argument
evaluation and the call, so it prevents a move or write to the struct during
that interval.

Lowering evaluates fields in source order and stages each String move,
concat, or call result as a lexical owner. If a later initializer returns,
breaks, or continues, the staged owner releases its allocation. Construction
transfers the descriptor to the struct and clears the staging slot's
allocation provenance. Whole-local
moves likewise clear provenance in the old slots. Lexical exit releases
each still-owned allocation, including on paths where other branches have
moved the struct. Literal descriptors have zero allocation provenance.
Structs whose fields always hold literal storage need no guest deallocation.

A mutable local struct can replace a direct String field with a named owned
String, a literal, a direct concat, or a direct internal String-returning
call. Lowering stages a temporary RHS as a lexical String owner. It evaluates
the RHS before the write, so `record.text = record.text.concat("!")` reads the
old field while its allocation is live. The write releases the old allocation
if present, moves the descriptor into the field, and clears the source's
allocation provenance. A return, break, or continue during RHS evaluation
bypasses the write and runs the normal lexical cleanup.
Borrow checking rejects a live loan of the field, an overlapping enclosing
loan, or a live loan of the consumed RHS. Loans of other fields can remain
live. A field that acquires heap ownership is included in the struct's
lexical cleanup, including after a whole-local move.

Wasm gates general block and branch results and indirect calls as String
field initializers, heap-owning struct temporaries that escape their
constructor, whole-value replacement of a heap-owning struct, consuming
field extraction and other field writes on heap-owning structs, aggregate
nesting, and Error inheritance. Owned arguments, struct returns, exported
struct reference parameters and storing whole references in local bindings
are gated. A `borrow`/`share` parameter (or an element or field chain rooted
at one) forwards whole to an internal helper; installing heap text through
that forwarded share stays gated by IR validation (TE018). String field
replacement through a reference or projection chain, indirect calls, and
general block or branch results as field replacements are gated. Direct
literal initializers still need to be evaluated in the constructor's
basic block. See the checked examples in the
[runnable language guide](../../examples/guide/src/text.mb).

### Whole String locals

Move checking distinguishes definitely available, definitely unavailable and
mixed ownership at reachable block entries. It computes those facts separately
from diagnostic replay. Both run the same block and edge transfers,
including consumption of return values and parallel binding of successor
parameters. This gives cleanup elaboration a common starting point.
Reads require definite availability. A mixed slot owns a value on some
incoming paths, and move diagnostics now say so.
Lowering now emits `EndStringLocal` for owned String bindings and parameters
at normal lexical exits. A String result moves out before its binding ends.
The move checker invalidates the local and the loan checker rejects a live
loan across its exit. The marker accepts a moved local and emits no Wasm
operation for static locals. For a heap String local, the backend releases
the allocation if its descriptor still owns a block. The move transfer
clears the source's ownership field, and scope exit marks the local
unavailable regardless of its incoming state. Other owner types and
temporary cleanup remain separate work.

Extend the private String descriptor so cleanup distinguishes static
literal storage from an owned allocation. Stack cells still hold descriptors.
Moves transfer the obligation to free dynamic storage, while a borrow leaves
it with the owner. Static literals and empty static values require no free.
Releasing a heap allocation makes its block available for guest reuse.

Add a consuming cleanup operation to IR and place it where an initialized
owner is discarded on normal control flow. Use move availability and lexical
scope exits to cover discarded temporaries, fallthrough, return, break and
continue. A return moves its result out before cleanup of remaining owners.
On reassignment, evaluate the
new value first, then drop the old value if it is initialized and still
owned. At joins, drop only on paths that retain the owner. Borrowed and moved
values must never be freed by the old binding. The existing loan checker must
also reject a drop that would invalidate a live view. Trap and fuel failure
continue to discard the instance without guest unwinding.

## Verification

- Validate emitted Wasm and test region separation with literals and an
  outcome return cell present. Retain the existing stack exhaustion checks.
- Test alignment, exact page boundaries, checked size overflow, and forced
  grow failure using controlled limits in tests. Verify that an unsuccessful
  allocation preserves live data and allocator state, then free a block and
  verify a retry can reuse it.
- Check normal cleanup on scope exits, replacement, branch joins and loop
  exits. Verify transfer through calls and returns frees once, static
  literals are never freed, and live loans block invalidation. Repeat scoped
  allocations under a small test limit to make leaks and missing reuse visible.
- Check concat length and exact bytes for ASCII, multibyte and empty inputs.
  Run the same example from source and from a standalone artifact built into
  a temporary directory. Check that a forced failure has a controlled diagnostic
  and a fresh run still succeeds.
