#!/usr/bin/env bash
# Check local source package consumers without starting a server or browser.
set -euo pipefail
sdk=$(cd "${1:?expected SDK directory}" && pwd -P)
export MEMOBITS_MB="$sdk/mb"
unset MEMOBITS_SDK

for project in libraries/mb-http libraries/mb-game games/{game-lab,mini-market,garden,colony}; do
  "$MEMOBITS_MB" test --project "examples/$project/project.toml"
done
"$MEMOBITS_MB" test --project examples/data/import-stream/project.toml --allow console
python3 -B examples/services/stock-service/test_model.py
for service in stock-service board catalog; do
  python3 -B examples/libraries/mb-http/build.py "examples/services/$service" --check
done
