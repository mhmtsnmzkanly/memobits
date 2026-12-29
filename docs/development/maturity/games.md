# Game replay and browser measurements

The [test harness](../../../examples/libraries/mb-game/tests/README.md) built
four executable replays and four separate state libraries. For each
project the source, plain and optimized Core in both engines and the
Wasmtime Component returned 42. The page and Worker executed the same
unoptimized Core replay as the two native engines. These replays check
the guest route and its assertions. Interactive sites load libraries with
eight session exports. The direct SDK [reopen tests](../../../examples/libraries/mb-game/tests/reopen.mjs)
compare restored frames and subsequent actions and cover 14 invalid saves.

## Executables

Linux x86-64, default release package from `97c63bca`. The simulation
and renderer include the changes in `3988bf80` and `b9947cc4`. Sizes are
bytes. Seed 41 is used for Market and the isometric test scene, 42 for
Orchard and the WebGL test scene and 43 for the default Colony.

| Project | Core | Optimized | Component | State | Replay SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| game-lab | 75576 | 75134 | 75633 | 103875 | `4d9c5a23de8c2b2f024f3fa0d9562ff9f75c2e316af99a7cc62774555972e6e8` |
| mini-market | 43714 | 43434 | 43771 | 115806 | `d183a98a81eca3cd00fdef10172764a156f7d4bb50395f34cf76440add54f44a` |
| garden | 43546 | 43262 | 43603 | 108374 | `daa0c7f95ea8d52796dfb50d88c90685353bedb05d85e0f301c41565faf217a8` |
| colony | 32728 | 32494 | 32785 | 58700 | `9b465b8b550611ca6249474a0c051362908c31e09960b818e142704441b94a83` |

## Interactive samples

Headless Chromium 161.0.8219.4 on Linux with SwiftShader requested.
Each row covers at least 60 animation frame intervals. Values are p50 / p95
in milliseconds. The turn column samples elapsed time for a guest update
and query seen by the page. Timing includes scheduling. The shell advances
up to four 60 Hz ticks per turn. A slow renderer can slow game time.
See the [raw observations](games.json) for durations, heap estimates,
changed-frame intervals and counters. Worker pages are 64 KiB each.

| Project | Mode | Frame ms | Turn ms | Pages | Handles | Draws / counted calls | Cumulative frame bytes |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| game-lab | desktop | 16.7 / 183.3 | 1.7 / 10.2 | 17 | 1 | 31 / 15758 | 67688 |
| mini-market | desktop | 16.7 / 66.7 | 0.8 / 4.5 | 17 | 1 | 29 / 16093 | 106776 |
| garden | desktop | 116.6 / 216.7 | 1.2 / 4 | 17 | 71 | 51 / 753 | 91488 |
| game-lab | mobile emulation | 16.7 / 16.8 | 0.7 / 5.7 | 17 | 1 | 33 / 16733 | 70312 |
| mini-market | mobile emulation | 16.7 / 50.1 | 0.9 / 6.1 | 17 | 1 | 28 / 15601 | 107176 |
| garden | mobile emulation | 16.7 / 133.4 | 1.3 / 5 | 17 | 71 | 33 / 498 | 56672 |
| game-lab | iso | 16.7 / 100 | 1.5 / 6.2 | 17 | 1 | 29 / 14795 | 63480 |
| game-lab | gl | 16.8 / 416.6 | 2.1 / 8.6 | 17 | 71 | 35 / 280 | 56904 |

Canvas counts include path fills and sprites, excluding background and
decorative rectangles. WebGL counts draw commands. The resource counts
are host-tracked handles. The renderer checks release to zero and recovery
after context loss. These counters do not measure GPU memory or completion
time. Frame bytes are the cumulative projection traffic at the sampling
point. JS heap readings may be coarsely rounded and exclude the Worker.

The software WebGL run has pronounced frame-time variance. A fast Worker
turn does not guarantee a smooth frame. Test with the intended GPU and
display before selecting detail or frame budgets. No sustained frame-rate
or physical mobile hardware claim follows from these samples.

The dedicated keyboard checks also played through Market and Orchard
victory, restart and restore. Colony reached twelve cottages and exercised
12, 36 and 72 crews. The common browser suite uses Colony for replay
only. The technical scene covers opt-in audio, failure and recovery paths.
Use the [site instructions](../../../examples/libraries/mb-game/web/README.md) to run each build locally.
