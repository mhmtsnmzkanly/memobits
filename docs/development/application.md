# Stock by aisle

[Stock v1](../../crates/memobits-runner/platform/inventory/src/stock.mb)
encodes two little-endian unsigned 16-bit counts. Each count can be 0 through
65,534. The value 65,535 means unknown and cannot enter the saved snapshot.
The four fixture bytes `0c 00 1e 00` therefore represent 12 and 30, totaling
42. Pending turns return zero. The portable guest reports an empty warehouse
with 131069, the first code above the maximum v1 total, so native
`stopOnResult` cannot finish on the startup turn. The UI displays zero.
The endpoint and IndexedDB namespace carry the format version independently
of the Wasm metadata.

```text
portable app.wasm     timer → fetch → validate → store → load → total
browser UI app.wasm   restore → display → refresh → validate → store → load → display
                                            ↓
                                  native loopback fixture
```

The [portable guest](../../crates/memobits-runner/platform/inventory/src/main.mb)
runs unchanged under Wasmi, Wasmtime and Chromium page and Worker sessions.
The [UI guest](../../crates/memobits-runner/platform/stock-ui/src/main.mb)
uses the same decoder in a separate artifact. The
[UI builder](../../crates/memobits-runner/platform/stock-ui/build.py)
copies that source into temporary staging before invoking the standard Web
builder. The [server](../../crates/memobits-runner/platform/backend/src/main.mb)
also serves the original text dashboard on /stock. The binary /stock/v1 route
serves a fixed fixture. Each server process handles one request.

## Run locally

Follow the [platform prerequisites](../../crates/memobits-runner/platform/README.md)
and run from the repository root. The browser must be able to use IndexedDB
and service workers on loopback. Use a disposable profile.

```sh
platform=crates/memobits-runner/platform
python3 "$platform/typed-check.py"
python3 "$platform/stock-ui/check.py"
python3 "$platform/verify.py"
```

The [focused check](../../crates/memobits-runner/platform/stock-ui/check.py)
runs the pure decoder test, builds the UI and server separately and starts a
loopback test with ephemeral ports. The [browser checks](../../crates/memobits-runner/platform/stock-ui/check.cjs)
compare UI digests across both execution modes. The wider suite runs the
portable module and [CSV stream](../../crates/memobits-runner/platform/csv/src/main.mb).
CSV has one outstanding pull, so only the previous chunk's completion can
trigger the next one. Its parser state and row count can yield the same ID
across two chunks. This requires a broker that settles each request once.
Chunk boundaries may differ across hosts.

For manual use, keep both terminals in the repository root. In the first
terminal, save the printed temporary directory for the second terminal.

```sh
platform=crates/memobits-runner/platform
work=$(mktemp -d)
echo "$work"
python3 "$platform/build.py" "$platform/backend" "$work/server.wasm"
python3 "$platform/stock-ui/build.py" "$work/site"
python3 -m http.server --bind 127.0.0.1 --directory "$work/site" 8140
```

In the second terminal, set `work` to that directory and run the server.

```sh
policy="$PWD/crates/memobits-runner/platform/backend/policy.json"
runtime="$PWD/target/debug/mb-runtime"
(cd "$work" && "$runtime" platform server.wasm --policy "$policy")
```

Open [Stock by aisle](http://127.0.0.1:8140/). Press Enter on **Refresh
stock** to save the two counts. Refresh again after the server exits. The
last displayed total stays visible with an outage warning. Reload after
service worker installation to restore the saved count offline. Restart
the server to permit another refresh.

## Boundaries and recovery

The [browser policy](../../crates/memobits-runner/platform/stock-ui/policy.json)
permits one GET endpoint. The page broker omits credentials, rejects
redirects and applies CORS. The [private server policy](../../crates/memobits-runner/platform/backend/policy.json)
names the exact UI origin. Serve only the generated site. Its offline cache
contains the public shell, never the live endpoint or private policy.

A disabled button prevents refresh during initial restore. The broker locks
the button before queuing a click. It remains locked until the request
fails or the committed snapshot has been read back. The broker checks the
pending task object's identity before publishing a reply. A delayed
completion after timeout cannot settle a later request reusing the same
ID. The guest assumes one writer per browser profile. Multiple tabs do
not have a shared application lock.

Only a valid four-byte event reaches the single-key IndexedDB write.
Missing data, denied storage and a reported limit have separate messages.
An unclassified browser write failure reports “Save failed”. Closing a
session discards pending UI work and releases surfaces. Committed storage
survives closure. The text gives both counts and the total even without
graphics. The Canvas split and optional WebGL2 triangle apex show aisle A's
share. Context loss replaces the WebGL surface and the next successful
refresh redraws it. The test reports when context loss cannot be simulated.

## Cost of the complete validation path

Compare the raw R9 inventory with the current guest using one release
compiler and the current SDK. Run the following at the repository root.

```sh
platform=crates/memobits-runner/platform
work=$(mktemp -d)
mkdir -p "$work/raw/src"
git show "69c04d41:$platform/inventory/src/main.mb" > "$work/raw/src/main.mb"
export MEMOBITS_MB="$PWD/target/release/mb"
python3 "$platform/build.py" "$work/raw" "$work/raw.wasm"
python3 "$platform/build.py" "$platform/inventory" "$work/current.wasm"
node benchmarks/development/verify/turns.cjs "$work/raw.wasm" "$work/current.wasm"
```

Linux x86-64, Node 20.20.2, three warmups and 31 alternating samples of
5,000 five-turn replays. The raw and typed guests emitted identical command
arguments, forwarded four bytes and ended at 42 on success or -1 on denial.
The current guest reads eight bytes across both events instead of four,
validating before the write and again after loading. The complete change
grew the module from 6,657 to 13,585 bytes. Median per-turn time rose
from 50 to 138 ns (p95 56 to 160 ns). These figures include validation and
the shared decoder. They do not isolate wrapper overhead or measure network,
rendering or disk time. The typed API remains optional.
