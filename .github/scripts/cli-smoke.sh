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
scratch=$(mktemp -d "$target/ci-guide-$profile-$mode.XXXXXXXX")
trap 'rm -r -- "$scratch"' EXIT
artifact="$scratch/guide.wasm"

check_guide() {
  local output
  output=$("$@")
  if [[ "$output" != "Result: Ok(i32(42))" ]]; then
    printf 'Unexpected guide output from %s\n%s\n' "$*" "$output" >&2
    exit 1
  fi
}

"$mb" --help
"$mb" project --project "$project"
"$mb" check --project "$project"
"$mb" build --core --project "$project" --output "$artifact"
test -s "$scratch/guide.json"
test ! -e "$scratch/guide.wit"
check_guide "$mb" run --project "$project"
check_guide "$mb" run "$artifact"
check_guide "$runtime" run "$artifact"
"$mb" test --project "$project"
"$mb" fmt --check --project "$project"

component="$scratch/default.wasm"
"$mb" build --project "$project" --output "$component"
test -s "$scratch/default.json"
test -s "$scratch/default.wit"
grep -F "export main:" "$scratch/default.wit"
for runner in "$mb" "$runtime"; do
  if [[ "$mode" == default ]]; then
    check_guide "$runner" run "$artifact" --engine wasmtime
    check_guide "$runner" run "$component"
  else
    if output=$("$runner" run "$component" 2>&1); then
      echo "Component unexpectedly succeeded without Wasmtime" >&2
      exit 1
    fi
    grep -F "built without the wasmtime feature" <<< "$output"
  fi
done
