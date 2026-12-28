#!/usr/bin/env bash
# Usage: ./host-matrix.sh SOURCE_ROOT BIN_DIR NEW_ABSOLUTE_OUTPUT_DIR
set -euo pipefail
umask 077
[[ $# == 3 && $3 == /* ]] || { echo 'Expected source, bin and new absolute output directory' >&2; exit 2; }
src=$(realpath "$1")
bin=$(realpath "$2")
out=$(realpath -m "$3")
web=$src/crates/memobits-runner/web
platform=$web/platform
export MB_BIN_DIR="$bin" MEMOBITS_MB="$bin/mb" MEMOBITS_DESCRIPTOR="$bin/examples/web_descriptor"
export PYTHONDONTWRITEBYTECODE=1 NO_PROXY='localhost,127.0.0.1,::1' no_proxy='localhost,127.0.0.1,::1'
unset PYTHONOPTIMIZE MEMOBITS_LARGE_STREAM
for exe in "$MEMOBITS_MB" "$MEMOBITS_DESCRIPTOR" "$bin/mb-runtime"; do
    [[ -x $exe ]] || { echo "Missing $exe" >&2; exit 2; }
done
mkdir -m 700 "$out"
cd "$out"
mkdir -p tmp logs target/web target/debug
export TMPDIR="$out/tmp"
ln -s "$src/crates" crates
ln -s "$MEMOBITS_MB" target/debug/mb
run() {
    local name=$1 code=0
    shift
    echo "Running $name" >&2
    printf '%q ' "$@" >> commands.log
    printf '\n' >> commands.log
    timeout --kill-after=15s 600s "$@" >"logs/$name.stdout" 2>"logs/$name.stderr" || code=$?
    printf '%s\t%d\n' "$name" "$code" >> status.tsv
    if ((code)); then
        echo "Failure $name ($code)" >&2
        tail -n 25 "logs/$name.stderr" >&2
    fi
    return 0
}
run environment node -e 'const p=require("playwright"); console.log(process.version,require("playwright/package.json").version,p.chromium.executablePath())'
sha256sum "$MEMOBITS_MB" "$bin/mb-runtime" "$MEMOBITS_DESCRIPTOR" > tools.sha256
run portable python3 "$src/crates/memobits-runner/platform/verify.py"
run embedded python3 "$src/docs/compiler/tools/embedded_hosts.py" --save "$out/embedded"
run isolated-fixtures node "$web/isolated-test.cjs"
run isolated node "$web/isolated-test.cjs" "$out/embedded/embedded-image.wasm" "$out/embedded/embedded-image.web.json" 4282
run contract node "$web/contract-test.cjs"
for guest in pulse keys app parser; do
    project=$web/$guest
    if [[ $guest == parser ]]; then project=$src/examples/apps/reading-parser; fi
    run "$guest-build" "$MEMOBITS_MB" build --core --project "$project/project.toml" --output "$out/target/web/$guest.wasm"
    run "$guest-descriptor" "$MEMOBITS_DESCRIPTOR" "$out/target/web/$guest.wasm"
    cp "logs/$guest-descriptor.stdout" "target/web/$guest.web.json"
done
cp "$web"/*.mjs "$web"/*.html "$web/app-data.txt" target/web/
run build-check node "$web/build-check.cjs"
run smoke node "$web/smoke.cjs" chromium
run parity node "$web/parity.cjs"
run core node "$web/verify-core.cjs" target/web/parser.wasm target/web/parser.web.json 42
run browser node "$web/verify-browser.cjs" target/web/parser.wasm 42 target/web/parser.web.json
run services node "$web/verify-web-services.cjs" target/web/app.wasm target/web/app.web.json
for pair in state:list record:state port:port; do
    guest=${pair%:*}
    suite=${pair#*:}
    project=$src/benchmarks/$guest-session/project.toml
    flags=()
    if [[ $guest == port ]]; then flags=(--session); fi
    run "$guest-test" "$MEMOBITS_MB" test --project "$project"
    run "$guest-library" "$MEMOBITS_MB" build --project "$project" --lib --core --strip "${flags[@]}" --output "$out/$guest.wasm"
    run "$suite-session" node "$web/$suite-session-test.mjs" "$out/$guest.wasm"
done
run worker-lifecycle node "$web/worker-lifecycle.cjs" "$out/record.wasm" "$web"
rows="$src/benchmarks/row-transfer/project.toml"
run rows-test "$MEMOBITS_MB" test --project "$rows"
run rows-core "$MEMOBITS_MB" build --lib --core --project "$rows" --output "$out/rows.wasm"
run rows-component "$MEMOBITS_MB" build --lib --project "$rows" --output "$out/rows-component.wasm"
run session-list-browser node "$src/benchmarks/state-session.mjs" "$out/state.wasm"
run session-record-browser node "$src/benchmarks/record-session.mjs" "$out/record.wasm" "$out/port.wasm" "$out/rows.wasm"
cp -R "$src/benchmarks/record-session" "$out/fixed-record"
sed -i 's/allocator = "growable"/allocator = "fixed"\nfixed_heap_pages = 2/' "$out/fixed-record/project.toml"
grep -q '^fixed_heap_pages = 2$' "$out/fixed-record/project.toml"
run fixed-record "$MEMOBITS_MB" build --lib --core --strip --project "$out/fixed-record/project.toml" --output "$out/fixed.wasm"
run session-fixed-browser node "$src/benchmarks/record-session.mjs" "$out/fixed.wasm"
run builder python3 "$platform/builder_test.py"
for guest in example probe advanced-example stream-example gpu-example hardware; do
    run "dist-$guest" python3 "$platform/build.py" "$platform/$guest" "$out/$guest"
done
run verify node "$platform/verify.cjs" "$out/example" "$out/probe"
run shell node "$platform/shell.cjs" "$out/example"
run advanced node "$platform/check-advanced.cjs"
run commands node --test "$platform/command-buffer.cjs"
run regression node "$platform/platform-regression.cjs"
run advanced-audit node "$platform/advanced-audit.cjs"
run generated node "$platform/check-generated.cjs" "$out/advanced-example"
run notifications xvfb-run -a node "$platform/notifications.cjs" "$out/example"
run streams-small node "$platform/streams.cjs" "$out/stream-example"
run streams-large env MEMOBITS_LARGE_STREAM=1 node "$platform/streams.cjs" "$out/stream-example"
run gpu node "$platform/gpu.cjs" "$out/gpu-example"
run media node "$platform/media.cjs" "$out/hardware"
run hardware xvfb-run -a node "$platform/hardware/test.cjs" "$out/hardware"
find . -type f \( -name '*.wasm' -o -name '*.web.json' \) -print0 | sort -z | xargs -0 -r sha256sum > artifacts.sha256
awk '$2 != 0 {print; bad++} END {print NR " commands, " bad+0 " failures"; exit bad!=0}' status.tsv
