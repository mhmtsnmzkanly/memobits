#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
out=target/site
mkdir -p "$out"
mb build --lib --core --output "$out/compiler.wasm"
cp ../../../crates/memobits-runner/web/list-session.mjs web/{index.html,*.mjs,*.css} "$out/"
