#!/bin/sh
# Run from the workspace root. Keep the native locator beside the Wasm.
set -eu
web=crates/memobits-runner/web
out=target/web
mkdir -p "$out"
cargo build --locked --no-default-features -p memobits-cli --bin mb -p memobits-runner --example web_descriptor
target/debug/mb build --project "$web/pulse/project.toml" --output "$out/pulse.wasm"
target/debug/examples/web_descriptor "$out/pulse.wasm" > "$out/pulse.web.json"
cp "$web/host.mjs" "$web/index.html" "$out/"
