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

component="$target/ci-guide-$profile-$mode.component.wasm"
"$mb" build --project "$project" --output "$component"
for runner in "$mb" "$runtime"; do
  if [[ "$mode" == default ]]; then
    "$runner" run "$artifact" --engine wasmtime
    "$runner" run "$component"
  else
    if output=$("$runner" run "$component" 2>&1); then
      echo "Component unexpectedly succeeded without Wasmtime" >&2
      exit 1
    fi
    grep -F "built without the wasmtime feature" <<< "$output"
  fi
done
