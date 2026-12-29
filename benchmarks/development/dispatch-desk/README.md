# Dispatch Desk

Run a six-slot loading board with two docks. Each order has a ticket,
direction, priority and location. All application code lives in
[app/src](app/src). The [Web SDK](../../../crates/memobits-runner/web/platform/build.md)
supplies the shell, Worker, IndexedDB bridge and offline service worker.

## Start locally

From this directory, use an installed `mb` with its matching Web SDK.
Choose a fresh output directory and a dedicated loopback port.

```sh
cd app
mb check
mb test
mb build --web --output ../site
mb serve ../site --port 8137
```

Open the printed URL. Allow the service worker to install, then reload
on the same origin. To check offline use, switch the browser to offline
mode and reload again. Keep the port unchanged to access the same board.
Use one tab at a time. Browser eviction or clearing site data can remove
both records and the offline shell.

## Reproduce the checks

From the repository root, with Node, Playwright and its Chromium installed,
choose a new directory for the built site.

```sh
app=benchmarks/development/dispatch-desk/app
mb check --project "$app"
mb test --project "$app"
mb coverage --project "$app"
mb build --web --project "$app" --output ./desk-site
node benchmarks/development/dispatch-desk/check.cjs mb ./desk-site
```

Coverage measures the five board tests. The [browser check](check.cjs)
uses a fresh Chromium context to exercise the UI, abort one IndexedDB
write, retry without consuming a ticket, handle dock conflicts, restore
the board offline at a narrow viewport and preserve a damaged record.
The injected fault exists only in the test harness.

## Work a shift

Choose **Operation** and **Slot**, then **Apply**. Wait for the status
message before moving on.

1. Add northbound in slot 1 and southbound in slot 2. On a fresh board
   these get tickets #0001 and #0002.
2. Toggle priority in slot 2. **Next up** recommends rush orders first,
   then the oldest waiting ticket. The recommendation allows manual overrides.
3. Assign slot 2 to dock A. Try the same dock for slot 1. The board explains
   the conflict and keeps the first assignment. Reload to check the saved
   routes, priority and occupancy.
4. Release slot 2 to the queue, assign it to dock B and complete it.
   Completion frees the slot and dock. Cancel the waiting order in slot 1.
   Both totals now read one. The next addition gets ticket #0003.

Orders can only be added to empty slots. Complete requires a dock.
Release an assigned order before moving or cancelling it. The board
holds up to six live orders and issues at most 9,999 tickets per dataset.
Departed orders contribute to totals only. There is no history or undo.

## Implementation and limits

- [board.mb](app/src/board.mb) owns validation, scheduling and the snapshot
  format. Its source tests run without browser imports. Browser event and
  offline behavior require a browser run.
- [desk.mb](app/src/desk.mb) builds a fixed set of responsive rows and
  updates their text. The SDK allows 128 commands per turn. Initial creation
  and the first data render happen on separate turns.
- [main.mb](app/src/main.mb) handles asynchronous events. A click carries
  no snapshot of the two selects. The guest captures each change in SDK
  session state and reads the selections in sequence. The host locks Apply
  on click. Selection and feedback reset on reload.
- One 51-byte versioned decimal record in IndexedDB namespace
  `dispatch-desk`, key 1, holds all six slots and both counters. The last
  ticket number equals the two counters plus active orders. A missing key
  starts an empty board. Invalid records and failed reads stop editing.
  The UI re-reads the committed record after a successful write.
  Separate reads and writes cannot prevent concurrent tabs from overwriting
  one another. The [policy](app/policy.json) grants UI, session state and
  storage only. Same-origin code can read these records.
