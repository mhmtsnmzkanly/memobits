# Portable collections, text, JSON and outcomes

This local source package provides independent algorithms over `List<T>`.
Import it from a project manifest with `type = "source"`, a relative `path`
to this directory and `import = []`. Call exported functions through the
dependency alias, such as `portable::stable_sort`. The
[collection report](../../../examples/apps/collection-report/README.md) shows
the complete setup.

From the repository root, run

```sh
mb test --project crates/memobits-core/portable/project.toml
```

## Operations

- `visit` stops when its callback returns false and reports whether it
  completed. `fold` accumulates a result in traversal order.
- `map` and `filter_map` project borrowed elements into new owned values.
- `filter` and `partition` consume the input and preserve the order of
  retained elements. `reverse` updates a list in place.
- `find_index` scans for the first matching element. `lower_bound` finds the
  first element not less than the query, and `binary_search` returns the
  first equal index or `None`. Both require input sorted by the comparator.
- `stable_sort` sorts in place using insertion sort. It takes quadratic time
  in the worst case. `merge` consumes two sorted lists and prefers the left
  list on ties. It takes linear time in the combined length.

Comparators return a negative, zero or positive integer. Use the same
ordering for sorting, searching and merging. Callbacks borrow elements, so
records may own strings or lists. Filtering and partitioning transfer ownership
of retained elements. The functions use ordinary List allocation behavior.
The package is intended for bundled source dependencies. Generic exports
cannot currently be built as a standalone binary library.

## Text, JSON and outcomes

The same dependency exports UTF-8 text helpers `equal`, `matches_at`, `join`
and `surround`. Offsets are byte offsets. `skip_json_space` skips only the
four whitespace bytes allowed by JSON. `decimal_i32` accepts leading zeros
and returns a value and end offset, or a `DecimalError` with the failing
offset. Error code 1 means no digit and code 2 means overflow.

`unsigned_i32` scans a nonnegative JSON integer, rejecting leading zeros
and values above the i32 maximum. `quoted_string` decodes a JSON string
including Unicode escapes and paired surrogates. `quote` encodes a string,
escaping control characters. Scanners return the first unconsumed byte
offset. The caller must check the delimiter or end of input for a complete
token. These functions do not parse arbitrary JSON documents.

`option_map` and `option_then` transfer an optional payload to a callback.
`option_to_result` supplies an error for a missing value. Its error argument is
evaluated eagerly and released when the value is present.
`result_to_option` releases an error on failure. `result_map`,
`result_then` and `result_map_error` transform or chain results while
preserving the other branch. All these functions consume their input.

## 1. Initialized storage

Use `grow_slots(slots.share(), size)` on a List of options. It reserves
the full shortfall before publishing vacancies. Smaller sizes leave slots
alone. `put_slot` returns the incoming owner on conflict or bad index.
`take_slot` leaves a vacancy and returns None for a missing owner.
These use the existing fallible allocator. Optional tags cost space.
[Storage tests](src/storage.mb) cover partial cleanup and overflow.

## 2. Opt-in collections

Use both `use portable;` for method activation and selective imports for
type names, as in [the cross-engine probe](../../../benchmarks/portable-collections/src/main.mb).
Run `mb run --project benchmarks/portable-collections/project.toml` for 42.

* `ring_queue<T>` creates a bounded FIFO. Construction initializes each
  option. Enqueue and dequeue are constant time. Full queues return the
  input. Explicit try_reserve grows the logical limit and rotates the old
  range only after successful allocation. Growth takes linear time. A two-slot test cycles 20,000 times with owned strings. The
  [existing Queue](../collections.md) retains its dense memory budget.
* `hash_map<V>` and `hash_set` take a nonzero bucket count. Keys are u32.
  Tables grow automatically. A single collision chain can still be linear.
  Duplicate keys and failed reservation both refuse insertion. Map
  refusal returns the input. Use read and update for scoped access without removal. Custom policies can force collisions in a single bucket.
* `priority_queue<T>` is a binary min-heap using `Ranked.rank` from the
  [scheduler pattern](../../../examples/apps/generic-scheduler/src/heap.mb).
  try_push returns the owner on reservation failure. Push and pop take logarithmic comparisons. Equal ranks have no FIFO guarantee.

## 3. Checked pair access

`update_pair(items.share(), a, b, transfer)` checks both indices and
rejects equal indices before calling the writer. One element temporarily
moves to a separate local. The other stays in the list. The function
restores both positions on normal return without growing the list.
The [account test](src/algorithms.mb) covers either argument at the tail.
Ordinary unchecked dynamic loans still conflict under BE005.

## 4. Generic records and interfaces

HashMap.take consumes a complete Entry using a [generic record pattern](src/hash.mb).
The type checker recovers its actual arguments from the owner. A different
declaration with the same fields fails. PriorityQueue dispatches through
the caller's Ranked implementation. Interface signatures still follow
the [existing restrictions](../../../docs/language/known-limits.md).

## 5. Traversal and reuse

Replace `filter_map` followed by a consuming loop with `stream` when
the sink can consume outputs immediately. Returning false stops projection.
`map_into` reuses a caller-owned output List, reserving any shortfall before
clearing it. The [projection test](src/algorithms.mb) checks early stop
and unchanged capacity. Callback allocations have their own failure policy.

## 6. Cooperative events

An [Agenda](src/events.mb) holds bounded owned tasks under unique active
u32 IDs. Supply absolute u64 deadlines in a single monotonic clock domain.
Schedule returns the task on duplicate ID, quota or allocation failure.
Cancel takes the task back. Poll consumes at most one due task, FIFO on
ties. Dispatch after poll returns, then use next_deadline to arm a host
timer. Schedule and cancel cost O(n), poll costs O(1). The cross-engine
probe checks a pending and a ready task. This is cooperative dispatch.
It does not suspend a stack, spawn threads or drive a host event loop.

Use `drive(now, budget, step)` to dispatch due jobs automatically up to a
callback budget. The callback receives an ID and exclusive access to the
job. None completes it. Some(deadline) reschedules it in place, clamped to
now and after other equally due jobs. The result counts callbacks. Each
reschedule costs O(n) without extra queue storage. A callback must return
for the budget to take effect. See the [nested task example](../../../benchmarks/task-tree/src/main.mb).

## 7. Refusal and error propagation

`try_append(dst.share(), src.share(), limit)` checks the final length
and reserves before moving anything. On refusal both lists are retained.
On success the source is empty. `try_fold` returns the first callback
error without evaluating later elements. [Tests](src/algorithms.mb) cover
quota refusal and numeric overflow. The one-page cross-engine probe refuses
20,000 string slots and then runs useful work. Infallible operations can
still trap on exhaustion.

## 8. Unicode coordinates

Use `utf16_to_byte` for browser selections and `byte_to_utf16` for
the reverse conversion. Both walk the string once without an intermediate
buffer. End is valid. Mid-surrogate, mid-UTF-8 and out-of-range offsets
return None. [Tests](src/text.mb) include combining marks and an emoji.
Offsets count code units, with no normalization or grapheme segmentation.
For extended clusters and normalization, import the [Unicode package](../unicode/README.md).

## Untagged storage

`dense_slots<T>(capacity)` reserves uninitialized backing space using
the existing typed List allocator. Only indices below len can be read,
updated or taken. Insertion initializes the next slot. Taking an item
moves the last live owner into its place, so indices are transient.
Clear and normal exit drop only live values. No per-element tags or
vacancy map are needed. Use SparseSlots for stable sparse indices or grow_slots for a tagged array.

Run `mb run --project benchmarks/dense-slots/project.toml`. The [probe](../../../benchmarks/dense-slots/src/main.mb)
fills and drains 20,000 u32 slots on two fixed heap pages, where the
tagged reservation fails. Source, Wasmi, Wasmtime and Component return
Ok(42). Dense removal is unordered and does not replace the FIFO.

## Hash policies

Use `Table<K, V, P>` and `KeyedSet<K, P>` with a policy implementing
`HashPolicy<K>`. The hash must remain stable during membership. Equal
keys must hash identically and same must define an equivalence relation.
TextPolicy compares exact UTF-8 bytes. U32Policy preserves full integer
identity. Both are deterministic and provide no collision attack resistance.
HashMap and HashSet keep their u32 signatures.

Before exceeding one item per bucket on average, the table doubles the
bucket count. It counts destination sizes from cached hashes and reserves
all chains before moving owners. This temporarily holds both directories
and a u32 histogram. A duplicate or allocation refusal returns the original
key and value. Take also returns both owners. No iteration order is promised.

Run `mb run --project benchmarks/hash-growth/project.toml` to exercise
[owned record keys](../../../benchmarks/hash-growth/src/main.mb), forced
collisions and a refused resize with 1,024 live pairs on a one-page heap.
Every original pair remains retrievable. The expected result is Ok(42).

## Sparse storage

`sparse_slots<T>(size)` returns an optional `SparseSlots<T>`. Each group
of 32 indices has one u32 mask and a List descriptor. Set bits map to live
owners in increasing index order. Counting lower bits gives a position
within that group. No uninitialized value is addressable. Removing one
owner preserves all other logical indices.

- `capacity()` is the logical index limit. `grow` reserves the directory
  before changing the limit. Value storage allocates on demand.
- `put` returns the owner unchanged for an occupied or invalid index or
  a refused allocation. It reserves before setting the bit. `take` clears
  the bit and moves the value out once. Either operation can move up to 31
  neighbors within its group.
- `contains`, `read` and `update` use the mask before accessing storage.
  Callback loans end in the call. `clear` releases live values but retains
  backing capacities. Drop the container to free those allocations.
- Directory cost scales with the index limit. Dense storage avoids page
  descriptors, shifts and fragmented per-group allocations when stable
  indices are unnecessary. The original optional List API remains available.

Run `mb run --project benchmarks/sparse-slots/project.toml`. The
[fixed probe](../../../benchmarks/sparse-slots/src/main.mb) addresses 20,000
logical string slots on two heap pages where the tagged array cannot be
reserved. It exercises a full group, the highest index and rejection during
dense filling, then retrieves every accepted value. The probe does not
claim that 20,000 live strings fit. Keep its fixed allocator for the
deliberately oversized growth request.
