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
- On HTTP 409 the bridge checks up to 500 recent orders. Only matching
  reference, product and amount count as a recovered acknowledgement.
  An unmatched rejection can mean insufficient stock or an older duplicate.
  The head remains queued and blocks later submissions. Inspect the ledger
  and replenish stock when appropriate. An identity conflict or a duplicate
  outside the lookup window requires manual reconciliation. The UI does
  not provide destructive overrides.
- The snapshot may be stale while other clients are active. The server
  enforces the final balance. Browser storage can be evicted. There is no
  backup, schema migration or automatic shell upgrade. The service worker
  caches only v1 static resources. Use a new cache version when updating
  them. Never clear storage with unsettled operations.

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
collision and cross-origin refusal. Restarting the native service against the same database must preserve all five committed orders. A direct service call simulates an
acknowledgement lost after commit. The test does not cut power during a write.
