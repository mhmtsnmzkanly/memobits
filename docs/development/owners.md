# V2 · Composite ownership and memory

V2 implements more of the existing [composition rule](../language/rules.md#7-ownership-and-references)
inside a program. It follows the [Beta checks](beta.md) at `eb890ce3`.
The release binaries used for the baseline report `cfc70921`. The intervening
commit changed documentation only. Internal moves do not change any public
package, Component or host signature.

## What an application can do

A dispatch service can now keep a fixed routing index and two growable
queues in one value. Each parcel owns its text and a box. The service
borrows a depot to inspect the queue, lends it exclusively to remove a
parcel, then moves the entire depot. See the [runnable guide](../../examples/guide/src/ownership.mb)
and the [generic dispatch program](../../crates/memobits-cli/tests/fixtures/owner_composition/dispatch.mb).

| Operation | Previous behavior or workaround | V2 behavior and check |
| --- | --- | --- |
| Return `Depot { order: array<u32, 2>, lanes: array<List<Parcel>, 2> }` | LE900 on mixed fields. Keep unrelated locals in sync. | Move, reborrow and replace a job in a boxed generic depot. Both allocators run the dispatch case. |
| Return a record that owns only a tuple, then read `pair.0.0` | Some complete transfers failed. The lexer could read adjacent indices as a decimal. | Whole owners compose in both nesting orders. [Tuple checks](../../examples/guide/src/tuples.mb) exercise projections and destructuring. |
| Pass `ship(make(), ["a".concat("b")], n)` | Bind the Box, text and List separately to satisfy different call and initializer checks. | [Arguments](../../crates/memobits-cli/tests/fixtures/owner_composition/arguments.mb) covers direct calls, function values, blocks, branches and a return while evaluating the third argument. |
| Initialize a field with `relay(input)?` or `row.label()` | Some successful payloads and method results still failed during lowering. | [Payloads](../../crates/memobits-cli/tests/fixtures/owner_composition/payloads.mb) moves the result into fields, tuples, calls and variants. Missing input or suffix exits early. |
| Move a mutable parameter and initialize it again, or assign through `share` | The backend could treat the parameter as a borrowed address or leave the old allocation live. | [Replacement](../../crates/memobits-cli/tests/fixtures/owner_composition/reassignment.mb) checks the old and new values over 2,048 iterations. |
| Fail while constructing a batch | An earlier temporary could lose its release path. An inferred aggregate with a diverging operand could fail lowering. | [Exits](../../crates/memobits-cli/tests/fixtures/owner_composition/exits.mb) exercises partial arrays, records, tuples and propagated errors. |
| Keep a job when a queue cannot grow | A fresh item could depend on the success path for cleanup. | [Refusal](../../crates/memobits-cli/tests/fixtures/owner_composition/refusal.mb) recovers the item and checks the old collection. The allocator tests also discard rejected record and enum payloads. |
| Cancel work with a fixed index and owned List | The mixed record could fail before the task ran. | [Cancellation](../../crates/memobits-cli/tests/fixtures/owner_composition/task.mb) checks cancellation before polling, while pending and after completion. |

## Where the release obligation lives

The [shared predicate](../../crates/memobits-ir/src/owner_model.rs) classifies
inline fields and memoizes repeated definitions. A zero-length array has no
live elements. List and Box descriptors stop inline traversal. Their live
contents still need cleanup. The editor and compiler accept the supported
record layouts and still reject address-space overflow.

Lowering evaluates written operands in order. When a later operand can
exit, an earlier owner lives in a tracked local until the final transfer.
An early exit releases only initialized values still owned by that scope.
A successful move clears the old descriptor. A discarded fresh tuple must
itself be released. Discarding a block that only names an outer local
leaves that binding available. A mutable owned parameter may be initialized
again after moving out. Assignment through a mutable reference retains the
reference, updates the referent and releases its previous contents.

The [Wasm allocator tests](../../crates/memobits-wasm/src/tests.rs) inspect
live blocks inside a test instance. They cover repeated calls, discarded
temporaries, replacement, direct IR stores, recursive owners, allocation
refusal and partially initialized values. A fixed heap reserves one 64 KiB
heap page in these tests. Stack, static storage and allocator metadata
also count towards the instance's memory. A freed block may stay in the
free list. The live-block check distinguishes reuse from a leak.

The [cleanup planner](../compiler/architecture.md#recursive-owner-release)
uses private release and clear helpers for recursive types and large
repeated subgraphs. It drains pending elements without allocating per
node. This limits generated code at the cost of helper calls. It does
not bound the number of live objects or the time to destroy them.

## What remains restricted

- Moving a projected owner out of a live named aggregate remains invalid.
  Destructure the complete owner or use an operation such as `replace`.
  A fresh temporary and a consuming receiver have separate transfer rules.
- No conflicting exclusive loans, mutation through a read-only reference,
  access after move or escaping temporary reference is enabled.
- Inline type cycles, frame and address-space limits, allocator capacity
  and existing [export restrictions](../language/known-limits.md#engine-and-tooling-boundaries)
  still apply. The cleanup tests concern normal exits, explicit errors and
  cancellation. They imply no recovery or unwinding guarantee after a trap.
- The matrix below is finite. Adding a new producer, consumer or storage
  form still requires separate lifetime and backend evidence.

## How to reproduce

Run the [workspace and profile checks](../compiler/verification.md#local-and-ci-checks)
in order. Use the default native tools for the browser comparison. The
browser script needs Node with Playwright and Chromium. The graph comparison
uses GNU time and two optimized Linux executables. Set `previous` to the
absolute path of the baseline release executable before running it.

```sh
cargo test --locked -p memobits-cli --test owner_composition
cargo test --locked -p memobits-wasm --lib
cargo build --locked -p memobits-cli -p memobits-runner
target/debug/mb test --project examples/guide/project.toml
bash docs/compiler/tools/owner-matrix.sh
cargo build --release --locked -p memobits-cli -p memobits-runner
python3 -B docs/compiler/tools/owner_graphs.py "$previous" target/release/mb
```

The [composition test](../../crates/memobits-cli/tests/owner_composition.rs)
wraps a newly concatenated String three times. Each position independently
selects a fixed array, a record with an inline array, a Box, a tuple with
another fresh String or a List. Each program returns the value, forwards
it through an owned argument, reads its length and releases it 768 times.
On the baseline all 125 programs failed before execution. First diagnostics
were TE017 in 101 cases, SE002 in 10, LE900 in 10 and TE018 in four.
These counts attribute only the first diagnostic in each program.
V2 executes all 125 with one fixed heap page. Thirteen separate negative
cases expect BE001, BE005, TE017 or TE022 and verify that no Core file
is written.

The [body cache regression](../../crates/memobits-wasm/src/tests.rs) changes
the interpolation parts in valid IR while holding the formatter signature
constant. Before the fix a cached body still called cleanup helpers at
their old indices. A cold build and the cached result differed. Now the
test compares complete outputs, validates and runs each module, switches
back, and requires full body reuse on an unchanged repeat.
