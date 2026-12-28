#!/usr/bin/env bash
# Use a single file per workload across Wasmi, Wasmtime, Chromium and its Worker.
set -euo pipefail
cd "$(dirname "$0")/../../.."
mb=${MBBIN:-target/debug/mb}
scratch=$(mktemp -d)
trap 'rm -r -- "$scratch"' EXIT
check() {
    local actual
    actual=$("$mb" run "$@")
    if [[ $actual != 'Result: i32(42)' ]]; then
        printf 'Unexpected result from mb run %s\n%s\n' "$*" "$actual" >&2
        return 1
    fi
}
cases=(cargo-index stream-report v3-cases json_pressure codec_pressure projection ring-reserve record-defaults)
mkdir -p "$scratch/crates/memobits-core"
cp -R crates/memobits-core/{unicode,portable} "$scratch/crates/memobits-core/"
for name in "${cases[@]}"; do
    app="$scratch/examples/apps/$name"
    mkdir -p "$app/src"
    case $name in
        cargo-index|stream-report)
            template=$name
            cp -R "examples/apps/$name/src" "$app/" ;;
        projection|ring-reserve|record-defaults)
            cp -R "benchmarks/development/$name/src" "$app/"
            cp "benchmarks/development/$name/project.toml" "$app/" ;;
        v3-cases)
            template=cargo-index
            cp docs/compiler/tools/v3-cases.mb "$app/src/main.mb" ;;
        json_pressure|codec_pressure)
            template=stream-report
            if [[ $name == codec_pressure ]]; then template=cargo-index; fi
            cp "crates/memobits-cli/tests/fixtures/portable/$name.mb" "$app/src/main.mb" ;;
    esac
    if [[ ! -f "$app/project.toml" ]]; then cp "examples/apps/$template/project.toml" "$app/"; fi
    manifest="$app/project.toml"
    printf '%s\n' "$name"
    check --project "$manifest"
    core="$scratch/$name.wasm"
    "$mb" build --project "$manifest" --core --output "$core"
    "$mb" web-descriptor "$core" >"$scratch/$name.web.json"
    "$mb" build --project "$manifest" --output "$scratch/$name.component.wasm"
done
rm -r -- "$scratch/examples" "$scratch/crates"
for name in "${cases[@]}"; do
    core="$scratch/$name.wasm"
    check "$core"
    check --engine wasmtime "$core"
    check "$scratch/$name.component.wasm"
    node crates/memobits-runner/web/verify-browser.cjs "$core" 42 "$scratch/$name.web.json"
done
