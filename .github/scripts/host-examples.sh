#!/usr/bin/env bash
# Run from the repository root with a matching default SDK.
set -euo pipefail
sdk=$(cd "${1:?expected default SDK directory}" && pwd -P)
export MEMOBITS_MB="$sdk/mb"
export PYTHONDONTWRITEBYTECODE=1
unset MEMOBITS_SDK PYTHONOPTIMIZE
runtime="$sdk/mb-runtime"
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT

bash .github/scripts/host-cli.sh "$sdk"
python3 examples/data/import-stream/verify.py --rows 1000 --browser --loopback

for service in stock-service board catalog; do
  python3 examples/libraries/mb-http/build.py "examples/services/$service" "$work/$service.wasm"
done
python3 examples/services/stock-service/verify.py --runtime "$runtime" --wasm "$work/stock-service.wasm"
python3 examples/services/board/verify.py --runtime "$runtime" --wasm "$work/board.wasm" --browser
python3 examples/services/catalog/test.py --runtime "$runtime" --wasm "$work/catalog.wasm"

bash examples/libraries/mb-game/tests/build-browser.sh "$sdk" "$work/games"
node examples/libraries/mb-game/tests/reopen.mjs "$work/games"
