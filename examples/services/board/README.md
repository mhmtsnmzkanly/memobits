# Relay delivery board

A local collaborative task board. Open the page in two browser sessions and advance a task. Both sessions receive committed snapshots over Server-Sent Events. A reconnect receives the current database state, including changes made while disconnected.

## Run

From the repository root, use a private scratch directory and a fresh output path.

```bash
work=$(mktemp -d)
chmod 700 "$work"
MEMOBITS_MB="$PWD/target/debug/mb" python3 examples/libraries/mb-http/build.py examples/services/board "$work/site.wasm"
python3 examples/services/board/policy.py --database "$work/board.sqlite" --port 18083 --output "$work/policy.json"
chmod 600 "$work/policy.json"
target/debug/mb-runtime platform "$work/site.wasm" --policy "$work/policy.json"
```

Visit `http://127.0.0.1:18083/`. Stop the process with Ctrl-C for manual use. The verification harness also exercises the protected shutdown route. Keep the scratch directory to retain the database. A newly generated policy rotates the CSRF token, so reload existing pages after a restart with a new policy.

## Design and limits

The Memobits guest owns routing, validation, task transitions, HTML and CSS, SQL requests, and streaming coordination. The policy defines parameterized SQLite statements and a random session token. The browser script handles EventSource, form transport and safe DOM rendering using textContent. There is no remote service or deployment step.

Each stream sends four full snapshots of up to 50 tasks, scheduling each
subsequent snapshot 500 ms after the previous write is acknowledged. A failed
operation stops the sequence. EventSource reconnects automatically using the
browser's retry behavior. This bounded snapshot feed may skip intermediate
revisions. The native host does not expose Last-Event-ID. A disconnect during
the delay can leave one timer and one subsequent SQL request before the failed
write releases the stream. Eight streams may be open at once. A ninth receives
500 while its request remains available for a response.

The native request envelope is limited to 65,536 serialized bytes. Exceeding
that limit closes the connection before the guest receives it. Delivered
envelopes over the adapter's 16 KiB copy limit receive 413. The application's
form body policy separately limits bodies to 2 KiB.

The listener binds to numeric loopback only. Mutations require a token obtained from the same-origin session endpoint. The policy and database must remain private. This demonstration has no user authentication, per-user authorization, TLS, or production deployment hardening. Any local client that can reach the listener can obtain the token and modify tasks. The guest uses a fixed set of three seeded tasks and advances them through Todo, Doing and Done.

## Verify

```bash
python3 examples/services/board/verify.py --wasm "$work/site.wasm"
```

For the Chromium test, install Playwright and its Chromium browser in your test environment and make Playwright available on NODE_PATH, then run

```bash
python3 examples/services/board/verify.py --wasm "$work/site.wasm" --browser
```

The harness uses a temporary database and an ephemeral loopback port. It checks concurrent streams, updates without refresh, reconnect recovery, invalid tokens and IDs, database persistence and controlled shutdown. The Chromium test opens two isolated browser contexts and takes one offline before reconnecting.
