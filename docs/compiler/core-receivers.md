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
covers maps, sets, queues, byte views and cursors.

## Receiver selection and lowering

Inherent receiver recognition previously looked only at bare local names.
A projected Core type could consequently be routed to a built-in String or
List operation with the same name. Selected-call lowering also staged some
reference operands as owned records. Receiver selection now examines the
type of supported places, and call lowering preserves reference operands.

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

The baseline reported TE017 for the String receiver of `len` and the mutable
List receiver of `try_reserve`. The matrix also exercises explicit loans,
including `h.map.borrow().get_or(1, 0)`, and checks rejected writes through
borrows, immutable owners and overlapping loans.

## Current limits

Bind a returned map to a local before querying it. Direct
`make_map().len()` and `h.borrow().map.len()` are unsupported receiver forms.
A named borrowed parameter or local supports field queries, as does borrowing
the field itself with `h.map.borrow().len()`.

Box field and inherent-method forwarding are covered by the
[Box acceptance tests](../../crates/memobits-cli/tests/h4_box.rs).
Built-in integer methods on a Box are outside that forwarding contract.
