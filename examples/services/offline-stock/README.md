# Depot · offline stock desk

Reserve parts without a connection, then replay the outbox to the
[stock service](../stock-service/README.md). The browser uses the trusted
[Core list adapter](../../../crates/memobits-runner/web/list-session.md).
[Memobits](src/main.mb) computes projected stock and decides whether to
admit an order. The native Memobits service validates every movement again
and owns the authoritative SQLite ledger. JavaScript handles the UI,
IndexedDB, cache and browser events. Python serves a fixed set of assets
and translates two same-origin routes into loopback REST calls.

## Run locally

Use the checkout with the default release CLI and debug runtime already
built. Choose a private writable directory for a persistent stock database.
The following command starts both the native service and browser bridge.

```sh
python3 -B examples/services/offline-stock/serve.py --database "$HOME/depot-stock.sqlite"
```

Stop with Ctrl+C. Relaunch with exactly the same path to retain orders.
An absent file is initialized. Existing files must match the stock tables.
Use only a dedicated database. The startup checks are not a migration tool.

Alternatively, follow the stock service build and run instructions on port 18082.
Keep that process running. In another terminal at the repository root run

```sh
python3 -B examples/services/offline-stock/serve.py --backend 18082
```

Open http://127.0.0.1:18181/ in Chromium. The first visit must be online.
Wait for the confirmed balances. Go offline, reserve seven copper spools,
and reload. The projected count should be 93 against a fresh database.
Reconnect and choose **Sync now**. The confirmed count becomes 93. Sync
is manual. The connectivity indicator reflects browser status only.

The stock service has a five-minute idle limit. If needed restart it with
the original database and policy, or relaunch the combined command. Use a dedicated browser origin for each
database. Do not point an existing origin at a replacement database. The
browser can otherwise replay pending orders to the wrong ledger. This demo
has no authentication, TLS, or multi-user identity. Use trusted local
processes only. Keep a private database and remove the site's data after
settling all pending orders when retiring the example.

## Failure and replay

- The v1 schema supports three fixed products and at most 256 pending
  orders. Every record has a UUID assigned before the IndexedDB transaction
  commits. A Web Lock serializes updates across tabs on this origin.
- Sync submits in insertion order. A successful response includes fresh
  balances. One transaction replaces balances and removes the confirmed
  head. An interrupted request can therefore be repeated with the same ID.
- On HTTP 409, the managed bridge checks the durable reference directly.
  The external backend mode can only check the 500 most recent orders.
  Only an exact match of reference, order type, product and amount retires
  an operation as replayed. Older unconfirmed references require review.
- **Sync now** retries the same operation. A rejected head blocks the queue.
  If the order cannot be fulfilled, reconcile its full ID with the operator,
  choose **Remove local reservation**, and confirm. Sync again to refresh.
  This discards only that queued request. It cannot reverse an order that
  reached SQLite. Concurrent tabs serialize updates through Web Locks.
  A review token prevents acting on another tab's replacement decision.
- The snapshot may be stale while other clients are active. The server
  enforces the final balance. Browser storage can be evicted. The v2
  shell reuses the v1 ledger and caches only static resources. Close all
  older tabs when upgrading. Never clear storage with unsettled operations.

## Offline administration

Use only databases initialized by this example and private local paths.
First reconcile pending browser orders, then stop the service. The
[ledger CLI](ledger.py) uses Python's SQLite API for administration.
Ordinary stock mutations still run through the native Memobits service.

```sh
admin=examples/services/offline-stock/ledger.py
db="$HOME/depot-stock.sqlite"
python3 -B "$admin" backup "$db" "$HOME/depot-before.sqlite"
python3 -B "$admin" migrate "$db" "$HOME/depot-rollback.sqlite"
python3 -B "$admin" restore "$HOME/depot-before.sqlite" "$HOME/depot-restored.sqlite"
python3 -B examples/services/offline-stock/serve.py --port 18182 --database "$HOME/depot-restored.sqlite"
```

The migration is opt-in. Version 0 remains supported. Version 1 adds a
covering balance index and an order history index. A writer reservation
covers verification, rollback snapshot, both index creations and the
user_version update. Failed DDL rolls back the transaction. A repeat at
version 1 is a no-op. Allow disk space for a full snapshot and both indexes.
All snapshot destinations must be unused. Backup and restore stage a copy,
check integrity, foreign keys, table shapes and supported versions, then
publish using a local hard link. Use a filesystem with hard link support.
A restore creates a separate database. Keep the original until checking
the restored ledger on a fresh browser origin. To undo a migration, restore
its rollback file the same way. A snapshot omits browser queues and later
writes. These checks do not authenticate an external file or simulate
power loss.

## Verify

From the repository root use Node with Playwright and Chromium installed.
The script creates a temporary database, browser profile and two ephemeral
loopback listeners. Set MEMOBITS_MB and MEMOBITS_RUNTIME to override tools.

```sh
target/release/mb test --project examples/services/offline-stock/project.toml
python3 -B examples/services/offline-stock/serve.py --verify
```

Three guest tests cover overlapping reservations, malformed state, conflicts
and the outbox cap. The Chromium check closes and relaunches a persistent
profile offline, then verifies failed sync, recovery of a previously applied
order, insufficient stock after another writer, successful retry, reference
collision, cancellation and confirmation of local removal, two tabs competing
for the last units and cross-origin refusal. Restarting the native service
against the same database must preserve all five committed orders. A direct
service call simulates an acknowledgement lost after commit. The test does not cut power during a write.

## Load and recovery

```sh
python3 -B examples/services/offline-stock/stress.py --rows 100000 --seconds 180
```

This separate private fixture seeds an even number of offsetting adjustments
to product 1 through SQLite. It checks a failed migration on the second
index, rollback of the first, refusal to overwrite a backup, rejection of
an unsupported schema, repeat migration, and restart after restoring both
versions. Six HTTP clients compete for fourteen units each against a stock
of twenty. Exactly one order should succeed and five should return 409.
The final balance is checked about once per second. Linux process RSS
includes the engine and host. Increase the duration to 3600 for an hour.

On one local Linux x86-64 run, 50 SQL reads of the sparse product 3 balance
took 103.55 ms with a table scan and 0.30 ms with the covering index.
The access plans are printed by the driver. These are warm SQLite timings
on the deliberately skewed fixture. They exclude startup, HTTP and writes.
The indexes increase storage and write costs.
