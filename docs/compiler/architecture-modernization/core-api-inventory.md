# Common Core API inventory

This is the CORE-04 inventory for roadmap D2. It separates available
operations from possible additions. The [language reference](../../language/builtins-and-stdlib.md)
specifies current signatures. Examples illustrate demand and alternatives.
They do not add names to the prelude.

## Numbers and text

| Family | Available now | Decision before expansion |
| --- | --- | --- |
| Math | Integer `abs` on signed values and `pow`. [Matrix LU](../../../examples/apps/matrix-lu/src/lu.mb) uses floating-point arithmetic. | Specify NaN, signed zero and rounding behavior across both engines before adding float helpers. |
| Checked arithmetic | [34 integer methods](core-and-collections.md#current-integer-path) include checked shifts, negation and division, wrapping, saturation and overflow flags. | Distinguish an optional result from a trapping operator. Check widths and constant evaluation together. |
| Conversions | Explicit `as`, `byte.to_u32()` on a `u8` and `char::from_u32`. | Define failure for out-of-range input and lossy float conversion before adding more fallible forms. |
| Comparison | Primitive operators, `core::ops` interfaces and source key equality. | Sorting needs an ordering contract. A partial order alone does not resolve unordered float pairs. |
| UTF-8 | Byte-array validation, copying and views, byte offsets and character boundaries. | Keep invalid offsets distinct from allocation failure. Preserve zero-copy loans. |
| Characters | Scalar literals, conversion, string iteration and scalar reads. | Unicode case conversion may expand a single scalar. Tables would affect artifact size. |
| Text | [String methods](core-and-collections.md#string-operations) include `starts_with`, `ends_with`, `split_next`, `view` and `slice`. | State empty-pattern and boundary semantics for each new operation. |
| Formatting | [Interpolation](../../../examples/guide/src/text.mb) accepts expressions and format specifications. | A formatter writing into a fixed buffer needs a truncation or failure policy and UTF-8 boundary checks. |
| String builder | `push_str`, `concat` and interpolation already construct owned text. | Measure repeated growth and peak pages before adding another owner type. Compare a caller-provided buffer. |

## Traversal, outcomes and storage

| Family | Available now | Decision before expansion |
| --- | --- | --- |
| Slices | UTF-8 string views and [byte windows](../../../crates/memobits-core/packages/byte_io/README.md) with checked offsets. | General slices need lifetime, mutation and overlap rules. The byte package borrows the array on each operation. |
| Ranges | [Range values and loops](../../../examples/guide/src/numbers.mb), inclusive bounds, steps and reversal. | Preserve endpoint and overflow rules when composing traversals. |
| Iterators | `loop`, List comprehensions and [ordered visits](../../../crates/memobits-core/packages/collections/README.md). | Compare scoped callbacks with stateful cursors before permitting a loan to escape a step. |
| Option | `T?`, matching, propagation, lazy `??`, `is_some` and `is_none`. | A new transformation must specify whether it transfers or lends the payload and when fallback code runs. |
| Result | `T ! E`, optional success, `try`, propagation and predicates. | Specify error conversion, cleanup and short-circuit order for composition. |
| Memory | [Fixed pools and growable storage](core-and-collections.md#mem-01-acceptance-review), fallible List operations, `Box` and explicit ownership. | Measure refusal, retained pages and release order on the same instance. Keep raw allocation private. |

## Algorithms and data structures

| Family | Available now | Decision before expansion |
| --- | --- | --- |
| Hashing | Linear equality maps and sets, plus an [application table](../../../examples/apps/lru-cache/src/hashmap.mb). | The [B13 measurements](core-and-collections.md#hashing-demand-decision) leave general hashing conditional on workload size, collision policy and iteration order. |
| Search | String `find`, `contains` and `index_of` on numeric or bool arrays and non-Unit primitive Lists, key lookup. | A binary search must define sorted input, duplicate handling and the insertion point. |
| Sorting | [Scheduler algorithms](../../../examples/apps/generic-scheduler/src/algo.mb) include stable insertion sorting. | Compare stable and in-place costs, comparator access and movement of owners. |
| Deque | FIFO Queue and a [bounded application ring](../../../examples/apps/generic-scheduler/src/ring.mb). | Specify both ends, empty behavior and ownership on capacity refusal. |
| Priority queue | [Scheduler heap](../../../examples/apps/generic-scheduler/src/heap.mb) uses a local ranking interface. | Define tie order and comparator requirements before sharing it across applications. |
| Deterministic random | [Seeded generators](../../../examples/apps/prng-harness/src/rng.mb) and [repeatability tests](../../../examples/apps/prng-harness/src/props.mb). | A public generator fixes the algorithm, seed mapping and stream vectors. Entropy belongs to a separately granted platform service. |

## Follow-up criteria

Prefer a source implementation when an application already demonstrates
the algorithm. Start with a second consumer, compare the existing example
and the shared version on identical inputs, and record size, time and
allocation costs under the [verification contract](verification.md).
A change to language semantics needs an owner decision. Physical library
layering remains subject to DG-2.
