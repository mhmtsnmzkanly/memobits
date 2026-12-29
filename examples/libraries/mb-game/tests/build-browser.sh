#!/usr/bin/env bash
set -euo pipefail
# Run from the repository root with a matching SDK and an empty output directory.
sdk=${1:?Usage: build-browser.sh SDK_DIRECTORY OUTPUT_DIRECTORY}
out=${2:?Usage: build-browser.sh SDK_DIRECTORY OUTPUT_DIRECTORY}
mkdir -p "$out"
for id in game-lab mini-market garden colony; do
  mkdir -p "$out/$id"
  "$sdk/mb" build --core --project "examples/games/$id/project.toml" --output "$out/$id/replay.wasm"
  python3 examples/libraries/mb-game/tools/build.py --bin "$sdk" "examples/games/$id" "$out/$id/site"
done
node examples/libraries/mb-game/tests/browser.cjs "$out" "$sdk/mb-runtime" "$out/browser.json"
