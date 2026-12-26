# Core receiver coverage

The [CLI regression](../../crates/memobits-cli/tests/builtin_receivers.rs) compares
source execution with standalone Wasm execution. It exercises local values,
fields, nested fields, explicit loans, and named borrow and share parameters
where each operation permits them.

| Family | Operations covered |
| --- | --- |
| Integers | All methods in the Core integer registry, across signed and unsigned widths, and the u8 to_u32 conversion |
| Strings | Length, UTF-8 boundaries, byte and scalar access, scalar steps, slicing, concatenation, prefix and suffix checks, find, split, view, and push_str |
| Arrays | Integer search, UTF-8 validation, conversion to string, and borrowed string views |
| Lists | Length, capacity, get, contains, index_of, push, try_push, pop, clear, remove, insert, reserve, try_reserve, and shrink |
| Outcomes | Option and error-union predicates |

The regression also checks deliberate restrictions. String and byte-array
views require a stable receiver. String mutation requires a whole mutable
local or direct share parameter. List search requires a primitive element
and a supported place or direct internal call result. List mutation requires
a writable place. UTF-8 string conversion results must be returned directly
or immediately matched with explicit Ok and Err arms.

Receiver handling depends on both the operation's access contract and the
expression's place. A field or indexed element can need different lowering
from a named local, especially when the operation borrows storage or writes
through it. The regression checks observable values and mutations across
these forms.

The [Core collection and byte receiver matrix](../../crates/memobits-cli/tests/core_receiver_matrix.rs)
covers maps, sets, queues, byte views and cursors. Window queries include
`slice`, `is_empty` and `find` on locals, fields, nested fields and through
borrowed owners. [Embedded resources](../language/static-resources.md) carry
their own immutable storage and take no separate array argument.

## Receiver selection and lowering

The original `h.map.len()` symptom was TE017 for a String receiver.
`h.map.try_reserve(2)` similarly reported TE017 for a mutable List receiver.
The checker used the method name before establishing the projected receiver's
type. The [type checker](../../crates/memobits-analysis/src/types.rs)
now resolves inherent methods using the checked receiver type and passes that
type to built-in checking when needed. This also avoids checking the receiver
twice. Selected-call lowering preserves reference operands.

For example, this program returns 42.

```mb
type H { map: IntMap<i32> }
fn main() -> i32 {
    var h := H { map: IntMap::new() };
    h.map.put(1, 42);
    let n := h.map.len();
    let b := h.map.try_reserve(2);
    assert(n == 1);
    assert(b);
    h.map.get_or(1, 0)
}
```

The matrix also exercises explicit loans,
including `h.map.borrow().get_or(1, 0)`, and checks rejected writes through
borrows, immutable owners and overlapping loans.

## Temporary and projected receivers

The remaining minimal cases were `make_map().len()` and
`h.borrow().map.len()`. The former could miss inherent-method selection
because the place-only lookup did not recognize call results. The latter
could report that a temporary field receiver must be an owned aggregate
because the field checker excluded references to aggregates. The checker
now uses the checked receiver type and admits aggregate references for
field access. [Place lowering](../../crates/memobits-analysis/src/lower.rs)
preserves the reference result as the projection root.

Read-only calls such as `make_map().len()` keep the returned owner alive
until the call completes, then release it. In `h.borrow().map.len()`, the
field is accessed through the original loan. The call cannot move or mutate
the field through that read-only loan.

Fresh owned values can also receive custom `share self` methods, such as
`make_counter().increment()`. The call uses a scoped mutable temporary.
An immutable named owner or a borrowed projection cannot be mutated.
An exclusive projection permits mutation and disjoint access under the
ordinary loan rules.

The receiver is evaluated once before the call. Temporary owners are
released on completion or early exit. A temporary loan cannot be stored
or returned, and a returned text view requires an explicit source. Bind
the owner first when a longer-lived loan is needed. Consuming methods
transfer ownership under the ordinary move rules. Borrowed projections
cannot be consumed.

The [Core guide checks](../../examples/guide/src/core_collections.mb) and
[custom method checks](../../examples/guide/src/collections.mb) exercise
temporary and projected receivers.
The [receiver regression tests](../../crates/memobits-cli/tests/temporary_receivers.rs)
cover rejection, evaluation and cleanup boundaries.

Box field and inherent-method forwarding are covered by the
[Box acceptance tests](../../crates/memobits-cli/tests/h4_box.rs).
Built-in integer methods on a Box are outside that forwarding contract.
