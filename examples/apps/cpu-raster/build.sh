#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=target/site
mkdir -p "$out"
mb build --lib --core --output "$out/render.wasm"
mb build --lib --core --project ../../data/png-tool/worker/project.toml --output "$out/codec.wasm"
cp index.html view.mjs ../../data/png-tool/worker/{client,codec}.mjs ../../../crates/memobits-runner/web/list-session.mjs "$out/"
mb build --lib --core --project regatta/project.toml --output "$out/regatta.wasm"
cp regatta/regatta.{html,mjs} "$out/"
