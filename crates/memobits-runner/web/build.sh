#!/bin/sh
# Run from the workspace root. Keep the native locator beside the Wasm.
set -eu
web=crates/memobits-runner/web
out=target/web
mkdir -p "$out"
cargo build --locked --no-default-features -p memobits-cli --bin mb -p memobits-runner --example web_descriptor
for guest in pulse keys app; do
    target/debug/mb build --core --project "$web/$guest/project.toml" --output "$out/$guest.wasm"
    target/debug/examples/web_descriptor "$out/$guest.wasm" > "$out/$guest.web.json"
done
cp "$web"/isolated*.mjs "$web/host.mjs" "$web/list-session.mjs" "$web/worker-session.mjs" "$web/state-worker.mjs" "$web/index.html" "$web/keys.html" "$web/keys.mjs" "$out/"

cp "$web"/web-services*.mjs "$web/app.html" "$web/app-data.txt" "$out/"
