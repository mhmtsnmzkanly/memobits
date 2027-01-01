# Stock and work orders

A loopback REST service written in Memobits. The application imports the
shared [HTTP library](../../libraries/mb-http/README.md). The Python client
only transports requests. Inventory rules and typed JSON validation live in
Memobits, and the operator's policy supplies the parameterized SQL.

## Build and run

From the repository root, with the current `mb` and `mb-runtime` built, use
a fresh private directory. The commands use the workspace debug binaries.

```sh
work=$(mktemp -d)
export MEMOBITS_MB="$PWD/target/debug/mb"
python3 examples/libraries/mb-http/build.py examples/services/stock-service "$work/stock.wasm"
python3 examples/services/stock-service/policy.py --database "$work/stock.sqlite" \
  --port 18082 --output "$work/policy.json"
target/debug/mb-runtime platform "$work/stock.wasm" --policy "$work/policy.json"
```

In another terminal from the repository root:

```sh
python3 examples/services/stock-service/client.py products --query copper
python3 examples/services/stock-service/client.py order job-123 1 7
python3 examples/services/stock-service/client.py adjust delivery-123 1 10
python3 examples/services/stock-service/client.py orders --product 1 --limit 10
python3 examples/services/stock-service/client.py export 1 > stock.bin
python3 examples/services/stock-service/client.py shutdown
```

The policy grants only loopback HTTP listening, storage and timers. Keep the
policy and database in a private operator-controlled directory. The JSON confirmation prevents simple form submissions and provides no authentication. The service
has no authentication or TLS and the shutdown route is intentionally available
for this local demonstration. Use a trusted authenticated proxy and remove or
protect administrative routes before considering a broader deployment.

## Contract

| Method and path | Behavior |
| --- | --- |
| `GET /products?q=copper&limit=20&offset=0` | Search names, ordered by product ID |
| `GET /orders?product=1&limit=20&offset=0` | Recent orders, optional product filter |
| `POST /orders` | Reserve stock by recording a negative movement |
| `POST /adjustments` | Record a signed stock change |
| `GET /export/1` | Eight bytes containing unsigned big-endian product ID and stock |
| `POST /shutdown` | Close the listener after receiving the exact JSON body `{"confirm":"shutdown"}` and responding |

POST movements require `Content-Type: application/json` and an object such as
`{"reference":"job-123","product":1,"amount":7}`. References are unique,
1–48 ASCII letters, digits, underscores or hyphens, excluding the reserved
`opening-` prefix. Amounts are nonzero integers of magnitude at most 10,000.
Orders require positive amounts. Stock must remain between 0 and 1,000,000.
List responses are JSON objects containing `columns` and `rows` in column order.
The maximum page size is 50 and offset is at most 1,000,000. An omitted
product filter or `product=0` lists orders for all products. The application
accepts at most 2,048 body bytes. Invalid input and unrecognized methods
such as HEAD and OPTIONS return 400. A recognized method on a matching path
that does not support it returns 405. Missing routes or export products return
404, conflicts 409, excess application body 413,
and storage failures 500. Product IDs are positive decimal integers up to
2147483647 without leading zeros. Out-of-range IDs return 400. A successful
shutdown sends the response and closes the listener without admitting further
requests. Initialization failure returns guest value 98. Use `--exit-code`
to propagate the guest value to the process exit status. Native envelope
overflow can be rejected before dispatch or cause the connection to close.

The ledger is the source of stock. A single guarded INSERT checks the product,
unique reference and resulting stock inside one SQLite transaction. A rejected
insert changes no rows. SQLite serializes competing writers. Initialization
creates tables and seeds opening balances in separate idempotent transactions.
The native HTTP adapter handles one connection at a time and uses bounded
polling. This application uses complete responses. The [board](../board/README.md)
uses bounded streaming. The adapter provides no TLS or arbitrary response headers.

## Verification

```sh
python3 examples/services/stock-service/test_model.py
python3 examples/services/stock-service/verify.py --wasm "$work/stock.wasm"
```

The pure model tests run in a temporary project without host callbacks.
The integration test starts the actual runtime on a dynamically chosen
loopback port with a temporary SQLite database. It checks pagination,
filtering, validation, oversize bodies, cancellation by disconnect, duplicate
and insufficient-stock rejection, concurrent requests, binary export, restart
persistence, failed SQL initialization, reads and writes, and graceful shutdown
with rejection of subsequent requests. It also prints
a small sequential request timing. The port reservation is released before
the listener starts, so another process could occasionally claim it.

The [application checks](../../../benchmarks/development/application-checks/README.md)
also exercise an abrupt process kill after an acknowledged movement, replay
after restart, write recovery with corrected SQL and SQLite integrity checks.
Pass `--soak 600` to `verify.py` for ten extra minutes of verified reads.
