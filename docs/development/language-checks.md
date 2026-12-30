# Language behavior checks

These checks cover the first four phases of the [pre-release work plan](readiness.md).
They exercise existing [language rules](../language/rules.md) on small programs.

## P0 and P1 · Replacing a borrowed view

At `9f5c05b9`, constructing a record with a view of immutable text worked.
Using that same view to replace a field in a record update produced BE005
at the field initializer. Making the text mutable hid the error.

The update exchanges two containers. The ownership checker included the
borrowed string among the destinations of the exchange. It now keeps the
write address of a view container separate from the loans it holds. The
source can be a string, a byte buffer or a field of another record that
itself contains a view. Each source loan stays live while in use.

The [guide](../../examples/guide/src/text.mb) updates a view and then
appends to its old source. The [record tests](../../crates/memobits-cli/tests/record_update.rs)
also require BE005 when the program mutates a new or inherited source
before the updated view's last use.

### Arrays and records with multiple views

A direct array literal previously dropped its element loans. A second gap
appeared when replacing one element of a returned array. The checker
transferred the entire array's loans to the replaced value, so discarding
it could permit a write to text still used by a sibling. A record with
two view fields could also lose the incoming loan on a field update.

Array construction now collects the loans of its elements. Indexed writes
and field updates in records with multiple views keep the union of the old
and incoming loans for the affected aggregate. This is conservative. Even
a source used only by a replaced element may remain borrowed until the
aggregate's last use. Replacing the only view in a record still releases its
old source when the replaced value dies.

Direct field and indexed assignments use the same transfer rule as
`replace`. Matching the resulting Option or binding its payload with
`let Some(v)` keeps the source borrowed until the last use of `v`, even
if the containing record or array is never read again.

The [repetition loop](../../crates/memobits-analysis/src/lower/arrays.rs)
also stores each element. In `[text.view(0, 1); 2]` the second iteration
would reuse the same [frame descriptor](../../crates/memobits-wasm/src/emit/instructions/strings.rs)
while the first element still refers to it. BE005 rejects this re-entry
even if no subsequent mutation occurs. Write
`[text.view(0, 1), text.view(0, 1)]` to give each view its own descriptor.

## P2 · Child tickets and owned arguments

The [task fixture](../../crates/memobits-cli/tests/fixtures/async_rotate.mb)
exchanges two owned strings during a tail call. A parent delegates twice.
The second child starts with its own ticket 1 while the parent expects 3.
A stale parent reply with ticket 1 must yield `Waiting(3)`. Over 1,024
iterations on one fixed heap page, the caller alternates cancellation and
completion. The final value checks both child results.

## P3 · Map entries with owned fields

The [map fixture](../../crates/memobits-cli/tests/fixtures/owner_composition/map_updates.mb)
propagates an error after constructing a replacement string, then inserts
two records containing strings and Lists. It takes one key and repeatedly
replaces the other. Distinct List contents check the identity of the moved
values. The test runs 2,048 iterations with one fixed heap page and repeats
with growable allocation. Finishing on a bounded heap catches repeated
allocation losses large enough to exhaust the pool.

## Reproduce

Run from the repository root with the default CLI features.

```sh
cargo test --locked -p memobits-cli --test record_update --test async_tasks --test owner_composition
```

The record tests check source and standalone Core on Wasmi. The task and map
tests also run Core and Component on Wasmtime. Follow the
[guide commands](../../examples/guide/README.md#running-the-guides-tests)
for the complete source suite.
