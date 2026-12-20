#!/usr/bin/env bash
set -euo pipefail

profile=${1:?expected debug or release}
mode=${2:?expected default or light}
case "$profile" in debug|release) ;; *) exit 2 ;; esac
case "$mode" in default|light) ;; *) exit 2 ;; esac

target=${CARGO_TARGET_DIR:-target}
if [[ "${RUNNER_OS:-}" == Windows ]]; then
  mb="$target/$profile/mb.exe"
else
  mb="$target/$profile/mb"
fi
runtime="$target/$profile/mb-runtime${mb##*mb}"
project=examples/guide/project.toml
artifact="$target/ci-guide-$profile-$mode.wasm"

"$mb" --help
"$mb" project --project "$project"
"$mb" check --project "$project"
"$mb" build --core --project "$project" --output "$artifact"
"$mb" run --project "$project"
"$mb" run "$artifact"
"$runtime" run "$artifact"
"$mb" test --project "$project"
"$mb" fmt --check --project "$project"

if [[ "$mode" == default ]]; then
  "$mb" exec "$artifact"
  "$runtime" exec "$artifact"
else
  if output=$("$mb" exec "$artifact" 2>&1); then
    echo "exec unexpectedly succeeded without the wasmtime feature" >&2
    exit 1
  fi
  grep -F "exec is unavailable" <<< "$output"
fi
