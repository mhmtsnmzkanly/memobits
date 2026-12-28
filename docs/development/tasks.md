# Owned tasks across browser turns

Run the [timer session](../../benchmarks/async-session/README.md) from the
repository root. Its browser command checks a page and a dedicated Worker
with identical import-free bytes. Run the deadline command separately for
the intentionally nonterminating variant. The original single-request
`advance` convention remains local to that fixture.

For multiple independent roots, see [task groups](../../crates/memobits-runner/web/task-group.md).
The browser SDK schedules one session per root. It bounds outstanding work,
retires late replies and closes valid sessions on completion or cancellation.
Traps can invalidate a session. Forced Worker termination discards the
instance without running guest cleanup.
Use the Worker option when a trusted synchronous guest might fail to return.

## Three timers, two polling conventions

The [guest](../../benchmarks/async-session/src/jobs.mb) keeps one root in
a private record. The tree combines the forwarding pattern from
[task-tree](../../benchmarks/task-tree/src/main.mb) and the yielding loop
from [task-flow](../../benchmarks/task-flow/src/main.mb). Its child owns a
label through the loop and two requests. The parent issues the third.
The linear task requests the same delays directly. The example uses only
timer events. No network or storage authority is required.

| Session method | Tree | Linear |
| --- | --- | --- |
| Start | `tree` | `line` |
| Exclusive update with ticket and reply | `poll_tree` | `poll_line` |
| Consuming disposer | `cancel_tree` | `cancel_line` |

Zero ticket means no input. A scalar result of 1 schedules a fresh turn
with no input. A pending request is `100 + 10 * ticket + delay_ms` with
tickets 1 through 3 and single-digit delays. Repeated pending results on
the linear path reuse the same timer. The tree transfers each request once
and replies `20 + ticket` while waiting. Completion is `1000 + result`
once, followed by 0 for closed. Only this bounded example uses these codes.

The [adapter](../../benchmarks/async-session/jobs.mjs) associates one active
generation and ticket with a fresh external ID. It retires that ID before
passing the reply into the guest. A new session may reuse ticket 1. An old
ID cannot deliver to it. Guest cancellation consumes the tree. Clearing a
timer is a separate host operation. Close does both, even after a lost
reply. A trapped instance is discarded. The test explicitly checks that
the fixed-heap allocation trap prevents further polls.

The synchronous guest reference computes the requests and result without
tasks. With replies 2, 2 and 38 both paths must emit
`[112, 122, 134, 1042, 0]` after filtering waits, repeats and yields.
The test injects a future ticket and a duplicate ticket as well as bad
external IDs. Chromium page and Worker runs each measured 14 tree polls including six yields
and eight linear polls including repeats. Each poll uses one scalar update
and zero list transfer bytes. The reference projection copies 20 bytes once.
Peak live roots and request timers were one each. The tree also holds one
child while delegated. These are logical counts, not allocator statistics.
Both fixed instances used 18 pages including one heap page.

## Interactive applications

The [inventory event handler](../../crates/memobits-runner/platform/inventory/src/main.mb)
already drives a different state machine. Startup schedules timer 1,
then GET 2, save 3 and load 4 advance on the matching events. Each
[interactive call](../../crates/memobits-runner/web/platform/README.md)
enters `main() -> i32`. A local task owner drops on return. The
[state operations](../../crates/memobits-runner/web/platform/system.mb)
store text or event data and expose no operation for moving a guest record
into the next invocation. The [session interface](../language/artifact-header.md#instance-local-owners)
requires import-free library bytes and a persistent owner cell. Interactive
handlers use broker imports and have no such cell or consuming disposer.
A ticket or saved offset cannot reconstruct a live owner.

Keep the two paths separate. Integration needs an owner decision on
initialization, exclusive access per event, teardown and authority for a
persistent guest owner. Keep dispatch policy local until another consumer
needs the same protocol. No scheduling or ABI change is proposed here.

The [cooperative budget](../language/rules.md#cooperative-control-flow)
of 64 transitions cannot preempt synchronous work. No loan spans a yield.
Interactive fuel remains unchanged. For synchronous deadline enforcement
use the [Worker client](../../crates/memobits-runner/web/state-session.md#deadline-for-synchronous-guest-calls).
Termination destroys the instance and cannot run its disposer.
