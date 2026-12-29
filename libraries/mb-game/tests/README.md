# Playhouse browser checks

Run from the repository root with the default tool package (including Wasmtime), its matching SDK, Node, Playwright
and its Chromium installation available. The output directory must be fresh.

```sh
libraries/mb-game/tests/build-browser.sh /path/to/sdk /tmp/playhouse-check
```

For an existing build, run
`node libraries/mb-game/tests/browser.cjs BUILD_ROOT SDK/mb-runtime OUTPUT_JSON`.
Each project directory must contain `site/` and `replay.wasm`.

The suite uses ephemeral loopback servers. It runs the same import-free replay
bytes in Chromium's page and a dedicated Worker and in CLI Wasmi and Wasmtime.
It checks desktop and mobile emulation, movement, pause, save and restore.
The technical range runs both Canvas and WebGL with matching grants. It tests
touch, resize, restart, denied storage writes, invalid guest saves, sound opt-in,
incompatible grants and actual WebGL context loss. The GL variant changes only
the test server's trusted configuration and uses seed 42 for the perspective
camera. The game simulations remain unchanged.

The JSON records frame and Worker-turn latency percentiles, approximate sampled
JS heap, SDK pages and transfer/handle counters. Each interaction sample
contains at least 60 animation-frame intervals. These samples do not establish
a sustained frame-rate guarantee. Chromium uses requested SwiftShader software
graphics here. Mobile emulation does not represent a physical mobile device.
Browser heap readings are coarse and exclude GPU and Worker memory. No physical
GPU or hardware performance claim is made. The application-specific tests cover
full victory routes separately.

Print the measurement table and replay hashes with

```sh
python3 libraries/mb-game/tests/summarize.py /tmp/playhouse-check/browser.json
```

The transfer counter is the cumulative frame payload received by the shell,
including frames preceding the sample. The test injects a position observer
into the served shell to verify actual keyboard and touch movement. The
observer is absent from production builds.
