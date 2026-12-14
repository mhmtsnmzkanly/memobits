# Core migration inventory

This inventory tracks the integer, String and List migrations and the next boundaries.
The [Core contract](../../../crates/memobits-core/README.md) describes how to
extend it. The [goal](CORE_GOAL.md) lists planned work.
For the Dec 14 implementation state and next KeyMap task, see the
[collection handoff](HANDOFF.md). The rows below describe verified API slices,
not closure of the full MEM-01 acceptance contract.

## Current integer path

All 34 integer method names are defined in the [registry](../../../crates/memobits-core/src/registry.rs).
The checker in [types.rs](../../../crates/memobits-analysis/src/types.rs)
selects a method after considering user extensions and records it in
`ExpressionFact.core_method`. The [static evaluator](../../../crates/memobits-analysis/src/constants.rs)
and [lowerer](../../../crates/memobits-analysis/src/lower.rs) consume that choice.
The evaluator uses the input width even if the expression returns u32.
All receivers are read as integer values. No method in this group allocates
guest memory or imports a host function.

| Family | Count | Result | Emission boundary |
| --- | ---: | --- | --- |
| Population, leading and trailing bit counts | 6 | u32 | Unary Core operation, [bit_count.rs](../../../crates/memobits-core/src/bit_count.rs) |
| Rotations | 2 | Receiver | Binary Core operation, [rotate.rs](../../../crates/memobits-core/src/rotate.rs) |
| Bitwise methods | 3 | Receiver | Binary Core operation shared with primitive operators, [lib.rs](../../../crates/memobits-core/src/lib.rs) |
| Wrapping | 6 | Receiver | Unary and binary Core operations in [wrapping.rs](../../../crates/memobits-core/src/wrapping.rs) |
| Saturating | 3 | Receiver | Typed arithmetic in [overflow.rs](../../../crates/memobits-core/src/overflow.rs) |
| Checked | 8 | Optional receiver | Core emits flag and payload, [numerics.rs](../../../crates/memobits-wasm/src/numerics.rs) stores them |
| Overflowing | 4 | Receiver and flag | Tuple construction and flag calculation during lowering |
| Absolute value and power | 2 | Receiver | Core emits checks, backend supplies trap locations |

The IR verifier rejects malformed inline receivers, argument counts, operand
types and result types. The backend only sees typed operation identities.
Primitive 8-, 16- and 32-bit addition, subtraction and multiplication use
[arithmetic.rs](../../../crates/memobits-core/src/arithmetic.rs) to widen
operands and check bounds. Source-located traps remain backend callbacks.
The separate 64-bit, float and nominal operator paths retain their behavior.

## String operations

The [String catalog](../../../crates/memobits-core/src/string.rs) covers
12 methods. Analysis resolves a name once, respects extension precedence,
and records the selected String operation after separating `List.len()`.
Lowering keeps temporary owners live until the read completes. It keeps a
loan on the named source of a view. The explicit concatenation destination
and mutation paths stay in analysis.

The [descriptor](../../../crates/memobits-core/src/string_descriptor.rs)
defines Wasm32 address, UTF-8 byte length and allocation header fields.
`StringLen` reads the second field. A literal has a zero allocation header.
`concat`, `push_str`, `slice`, `to_utf8_string` and runtime string
interpolation allocate from the guest heap in both memory modes. With
`[build] alloc = false`, they use the fixed reusable pool and trap on
exhaustion; they do not emit `memory.grow`. The host interface and memory
limits are unchanged.

The [fixed pool estimator](../../../crates/memobits-wasm/src/fixed_string_sizes.rs)
uses UTF-8 byte ranges for known text. For an append or concatenation it
retains the byte length without materializing the result. Zero and the
total length are always scalar boundaries, so a full slice adds a separate
allocation. Interior boundaries on unknown text are not inferred.

## List operations

The [common descriptor](../../../crates/memobits-core/src/descriptor.rs)
uses the same field offsets for String and List. A List counts elements.
[Core List helpers](../../../crates/memobits-core/src/list_descriptor.rs)
emit initialization, length, capacity, slot append, reserve and shrink.
Capacity uses the allocation size divided by the element width, or the
length for zero-width elements. An empty unallocated owner has zero capacity.

[Module encoding](../../../crates/memobits-wasm/src/module_encode.rs)
supplies allocation and release function indices, header size, the capacity
reader and the address-space ceiling. It includes helpers only when needed.
The allocator, runtime memory limits, element ownership and cleanup remain
in their existing layers. Core Lists work without imports and retain legacy imports. Fixed-mode
modules reserve a bounded reusable pool when needed. See the
[fixed List example](../../../examples/topics/fixed-list/README.md).

## List-backed Core collections

The resolver makes [embedded collection types](../../../examples/guide/src/core_collections.mb)
available on demand. The [explicit source dependency](../../../examples/guide/src/collections.mb)
uses the same implementation. Both paths use ordinary type checking and
method resolution. No extra host imports are required.
Each type in the [source package](../../../libraries/collections/README.md) delegates `with_capacity(n)` to `List::with_capacity(n)`.
The resulting collection starts empty with room for at least `n` elements.
For recoverable allocation failure, use `new()` followed by `try_reserve(n)`.

| Type | Representation and lookup | Refusal and ownership |
| --- | --- | --- |
| `IntMap<V>` | List of entries, linear `u32` key comparison | Replace in place. Reserve before constructing a new entry so refusal returns the original value. |
| `KeyMap<K, V>` (source dependency) | Scan `KeyIdentity` IDs; `contains`, `take` and `remove` borrow the query | Keep the original key on replacement. `try_put` returns both incoming owners on refusal; `try_insert_entry` retries that pair. `take` removes and returns the stored pair. A non-removing value read is still open. |
| `KeySet<T>` (source dependency) | Compare stable `u32` identities from `KeyIdentity`; lookup and removal borrow a query | Duplicate insertion retains the first record. Refusal returns the incoming record. |
| `Map<i32, i32>` | Linear search by signed integer equality | Replace in place. Refusal returns the integer value. |
| `Set<i32>` | Linear search by signed integer equality | Duplicate insertion returns `Some(false)`. Refusal returns `None`. |
| `Map<string, i32>` | Linear search with a borrowed string | Replace only the integer on a match. Return the incoming key on reserve refusal. |
| `Set<string>` | Linear search with a borrowed string | A duplicate consumes the incoming string. Only refusal returns it to the caller. |
| `IntSet` | List of distinct `u32` values, linear comparison | Check for duplicates before trying to append. Refusal is distinct from a duplicate. |
| `Queue<T>` | List in insertion order, remove at index zero | Forward `try_push` to return an unconsumed owner on refusal. |

The [one-page test](../../../crates/memobits-cli/tests/alloc_layer.rs)
fills the queue and both integer collections in sequence, reusing released storage. The
[host-limit test](../../../crates/memobits-wasm/tests/stack.rs) exercises
both outcomes of a nested List insertion with the same growable Wasm.
The package specializes the copying `get_or` helper for `IntMap<i32>`.
A generic field read by value would reject `IntMap<string>` with TE022
even when lookup is unused. The one-page test returns rejected owned text
and replaces a value 4,096 times without reserving another slot.

### Public collection design questions (L21, partially addressed)

| Decision | Evidence and proposed acceptance check |
| --- | --- |
| Key equality | Verified collections compare integer keys by value and string keys by exact UTF-8 bytes. `KeyIdentity` opts user types into identity by a stable `u32` projection; this does not provide general `PartialEq` semantics. Any broader equality contract needs a stable equivalence relation and tests with distinct representations of an equal key. Partial equality alone does not establish reflexivity. |
| Hashing | Linear search needs no hash. Before adding a hash table, require equal keys to hash alike and test collisions between unequal keys. |
| Ordering | Queue removal must preserve FIFO. Decide separately whether map and set iteration order survives deletion, reinsertion and growth. |
| Owned lookup | Current `KeyMap` supports borrowed membership/removal and `take`, which removes the entry. A non-removing value read still needs a safe access/lifetime contract; copying lookup must be limited to copyable values. |
| Failure | `KeyMap.try_put` returns both incoming owners on reserve refusal; `try_insert_entry` can retry the pair. Test that rejected owners remain recoverable and replacements release the incoming duplicate key and old value once. |

L21 remains deferred for general equality, hashing and ordering. Its explicit
`u32` identity-projection slice is implemented in the source package. All
current map and set variants use linear scans.

## Other boundaries

- The [intrinsic catalog](../../../crates/memobits-core/src/intrinsics.rs)
  defines seven built-ins shared by syntax and analysis. The type checker
  retains specialized ownership and type rules. Core emits the Unicode
  scalar check for `char::from_u32`. The backend writes the validity tag
  and payload for `InstructionKind::CharFromU32`.
- Growth is selected through `CompileOptions.fixed_heap_pages`. The default
  is `None`. Rust callers using struct literals must supply this field or
  use `..Default::default()`. Existing element ownership checks remain in
  analysis. No new platform namespaces are enabled.

## Regression references

- [G6 numerical tests](../../../crates/memobits-cli/tests/g6_numerics.rs)
  cover widths, signedness, evaluation order, diagnostics and static checks.
- [Backend tests](../../../crates/memobits-wasm/tests/backend.rs) and
  [trap reports](../../../crates/memobits-cli/tests/trap_reports_cli.rs)
  check runtime overflow and diagnostic locations.
- [Guide](../../../examples/guide/src/numbers.mb) exercises the public syntax.


## Rust integration changes

The internal IR now carries typed Core operations. Rust consumers matching
former per-method enum variants need to match the Core, Checked or Saturating
variants instead. The syntax numeric module re-exports its previous public
functions, including `rotate` and `bit_count`. Guest imports do not change.
