# Event replay

Replay a finite stream of account adjustments in timestamp order. A bounded
FIFO holds events at the same timestamp. Advancing the clock drains it in
arrival order. A late event is rejected, a full queue drops the new event,
and an overflowing adjustment leaves the account balance unchanged.
The account map uses checked insertion so storage refusal is counted too.

The fixed allocator and dependency-free entry make this project suitable
for a Core Wasm host. The simulation returns the balance for account 7.
The report also counts applied, full, overflow, unordered and storage events.

Run from the repository root with `mb` on the path.

```sh
mb run --project examples/apps/event-replay/project.toml
mb build --core --project examples/apps/event-replay/project.toml
mb run examples/apps/event-replay/target/cli/event-replay.wasm
```

## Tests

```sh
mb test --project examples/apps/event-replay/project.toml
```

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Core runs print the following.

```text
Result: i32(42)
```
