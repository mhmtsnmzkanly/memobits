#!/usr/bin/env bash
# Run the ownership examples with the default tool pair and Chromium.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mb=${MBBIN:-target/debug/mb}
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/src"
manifest="$scratch/project.toml"
cat >"$manifest" <<'TOML'
[package]
name = "dispatch"
[host.cli]
entry = "main::main"
allocator = "fixed"
fixed_heap_pages = 1
TOML

check() {
    local result
    result=$("$mb" run "$@")
    if [[ $result != 'Result: i32(42)' ]]; then
        printf 'Unexpected output from mb run %s\n%s\n' "$*" "$result" >&2
        return 1
    fi
}

for source in crates/memobits-cli/tests/fixtures/owner_composition/*.mb; do
    name=$(basename "$source" .mb)
    printf '%s\n' "$name"
    cp "$source" "$scratch/src/main.mb"
    check --project "$manifest"
    core="$scratch/$name.wasm"
    "$mb" build --project "$manifest" --core --output "$core"
    "$mb" web-descriptor "$core" >"$scratch/web.json"
    "$mb" build --project "$manifest" --output "$scratch/$name.component.wasm"
    rm -- "$scratch/src/main.mb"
    check "$core"
    check --engine wasmtime "$core"
    check "$scratch/$name.component.wasm"
    node crates/memobits-runner/web/verify-browser.cjs "$core" 42 "$scratch/web.json"
done
