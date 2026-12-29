# Fieldnotes event catalog

A local, server-rendered event calendar written in Memobits. Browse and filter
the calendar, open an event, and edit its title, category, date and description.
The CSS is served as a separate asset from `src/theme.mb`. There is no client
JavaScript in the application.

## Build and run

From the repository root, use matching `mb` and `mb-runtime` binaries. The
following commands use the debug binaries and a fresh private working directory.

```sh
work=$(mktemp -d)
chmod 700 "$work"
export MEMOBITS_MB="$PWD/target/debug/mb"
python3 examples/libraries/mb-http/build.py examples/services/catalog "$work/catalog.wasm"
python3 examples/services/catalog/policy.py --database "$work/catalog.sqlite" \
  --port 18081 --output "$work/policy.json"
target/debug/mb-runtime platform "$work/catalog.wasm" --policy "$work/policy.json"
```

Open [the local calendar](http://127.0.0.1:18081/). The policy generator prints
a shutdown key. Stop gracefully from another terminal using the printed key.

```sh
curl --data-urlencode "key=THE_PRINTED_KEY" http://127.0.0.1:18081/shutdown
```

Keep the policy and database in a private directory. The policy contains the
shutdown secret and approved SQL. Keep the database to retain edits across
restarts. The initial schema and seed records are applied before opening the
listener; existing records are preserved. Use a fresh database to reset the
sample. A separate derived token protects edit forms against cross-origin
submissions. The server binds only to IPv4 loopback. This example has no user
authentication or TLS and is intended for a trusted local environment.

## Behavior and limits

Search matches title and description using SQLite's built-in case folding.
Category is restricted to Market, Music or Workshop. The calendar displays the
first 10 matching events in date order, with descriptions previewed to 120
characters. Open an event for its full description. Edits validate field
lengths in UTF-8 bytes and validate calendar dates. Missing events return 404.
Unrecognized methods such as HEAD and OPTIONS return 400, and recognized
methods on a matching path without that method return 405. Invalid fields
return 400 and oversized application bodies return 413.
Native envelope overflow may be rejected before dispatch or close the connection. Event
IDs must be positive decimal integers without leading zeros, up to 2147483647.
Out-of-range IDs return 404. A successful shutdown sends the response and
closes the listener without admitting further requests. SQL
failures return 500 without exposing database details. The trusted policy
contains fixed parameterized statements and each statement runs in its own
transaction. The adapter serves one connection at a time.

## Verification

The regression needs Python 3, Node, Playwright and its Chromium installation.
It creates a temporary SQLite database and uses a dynamically chosen loopback
port. The browser checks desktop and mobile layout, CSS, filtering, editing,
and escaped markup. HTTP checks cover denial, invalid requests, rollback,
persistence after restart and graceful shutdown.

```sh
python3 examples/services/catalog/test.py --wasm "$work/catalog.wasm"
```

Use `--http-only` to run the native checks without Chromium. On shared build
machines, serialize browser runs with the machine's heavy-work lock. Supply
`--screenshot /absolute/path.png` to capture the desktop calendar.

The staged host modules import the native custom transport, so
`build.py examples/services/catalog --test` requires an embedding that grants that
capability. The end-to-end command above exercises the compiled application
against the real runtime instead.

Initialization failure returns guest value 98. The documented `--exit-code`
option propagates the guest result to the process exit status.
