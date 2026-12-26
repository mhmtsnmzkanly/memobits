# Browser frame prototype

From the workspace root, build the [pulse guest](pulse/src/main.mb) and
serve just the generated directory on loopback.

```sh
sh crates/memobits-runner/web/build.sh
python3 -m http.server --bind 127.0.0.1 --directory target/web 8000
```

Check the generated Core modules and their descriptor hashes with
`node crates/memobits-runner/web/build-check.cjs`. The build explicitly
selects Core because the descriptor builder accepts standalone Core modules.

Open [the probe](http://127.0.0.1:8000/) and expect three frames, each
printing `Host i32: 42` and returning 42. Stop the server with Ctrl+C.
For automation, install Playwright 1.65.1 and its Chromium, Firefox and
WebKit browsers in the test environment. With `playwright` on Node's
module path, run `node crates/memobits-runner/web/smoke.cjs` after the
build. It serves only the fixture files through intercepted requests.

For a same-artifact comparison using the installed Playwright Chromium,
run `node crates/memobits-runner/web/parity.cjs`. It compares CLI and browser
results for the same pulse bytes across grant combinations and checks the
SHA-256 digest before and after execution.

For trusted bounded, capability-free applications returning a plain i32,
build once with `mb build --core` and create the descriptor using
`target/debug/examples/web_descriptor`. Pass the same artifact and descriptor
to the CLI and Chromium comparison. For example, after building the parser
into a temporary directory:

```sh
artifact_dir=$(mktemp -d)
target/debug/mb build --core --project examples/apps/reading-parser/project.toml --output "$artifact_dir/parser.wasm"
target/debug/examples/web_descriptor "$artifact_dir/parser.wasm" > "$artifact_dir/parser.web.json"
node crates/memobits-runner/web/verify-core.cjs "$artifact_dir/parser.wasm" "$artifact_dir/parser.web.json" 42
```

The comparison checks the digest and repeats the call 100 times on the same
browser instance. It uses the existing adapter and requires Playwright
Chromium. Fixed-memory workloads that allocate internally must release
their temporary storage to keep succeeding across calls.

## Shared semantics

The [descriptor builder](../examples/web_descriptor.rs) uses the native
loader to verify the application header and any locator. It projects the
startup requests and Wasm digest into a separate trusted build file.
The page supplies grants. The [adapter](host.mjs) snapshots the intersection
and checks the bytes before instantiation. Only use files from a trusted
build. A digest cannot authenticate a descriptor controlled by a guest.

Run `target/debug/mb run target/web/pulse.wasm --allow monotonic` and
add grants in order. Compare the native result to the browser test.

| Grants | Result |
| --- | --- |
| Missing monotonic | Startup fails |
| monotonic | 1 |
| Add wall | 2 |
| Add random | 4 |
| Add console with a text sink | 42 |

The DOM sink accepts scalar and integer writes, synchronous flush and
nonterminal queries. Elapsed time starts at launch. Converting the browser
clock to nanoseconds preserves the unit, with no guarantee of nanosecond
precision. Unsupported imports fail before instantiation.

## Browser limits

Use trusted, bounded, dependency-free core Wasm applications with a
zero-argument `main::main` returning a plain i32. This experiment reuses
the CLI profile. It introduces no web target or general artifact portability
guarantee. The JS adapter assumes the compiler's scalar signatures. It
does not implement native fuel limits, component lifting or blocking stdin.

The host keeps one instance. Each [animation frame](https://developer.mozilla.org/en-US/docs/Web/API/Window/requestAnimationFrame)
calls a synchronous step. Return false from the receiver or call the
returned cancellation function to stop scheduling. A thrown exception
ends the loop. Background tabs may suspend frames. A long guest call
blocks the UI and cannot be cancelled mid-step. Use a secure context
for the digest and permit [Wasm compilation](https://developer.mozilla.org/en-US/docs/WebAssembly/Reference/JavaScript_interface/instantiate_static)
in the page policy.

## Five notes

Use the same build and server, then open [Five notes](http://127.0.0.1:8000/keys.html).
Press A, S, D, F or G, or hold a pad. The [guest](keys/src/main.mb)
maps one active key to a pitch. The [page](keys.mjs) samples the latest
key each frame, paints only changes and reuses one oscillator and gain
node. The most recent press wins. Releasing an earlier key leaves the
new note playing. Losing focus silences the instrument immediately,
even if the browser suspends frames.

The page creates audio on the first user gesture. A press shorter than
one frame may be missed. A sequencer would need timestamped input events
and scheduled audio. Keep these policies in the embedding application
until multiple consumers need the same interface. The three scalar
callbacks suffice for this instrument. The page supplies all three at
startup or declines the optional custom service. A partial grant fails
before the first frame.

Run `target/debug/mb test --project crates/memobits-runner/web/keys/project.toml`
to check the pitch boundaries. Without callbacks,
`target/debug/mb run target/web/keys.wasm` returns 0. The browser smoke
test exercises keyboard overlap, pointer capture, focus loss, canvas
pixels, denial and incomplete registration. A device-free Web Audio
render checks both peak volume and the fade to silence. Physical speaker
output and device latency require separate manual checks.
