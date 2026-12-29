#!/usr/bin/env bash
# Exercise both Cargo output layouts without installing an SDK in the target.
set -euo pipefail
cd "$(dirname "$0")/../../.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
unset CARGO_BUILD_BUILD_DIR MEMOBITS_DESCRIPTOR MEMOBITS_MB
export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0
for version in 1.99.0 1.101.0; do
    cargo "+$version" --version
    target="$work/$version/build/custom target"
    bin="$target/debug"
    for mode in default light; do
        flags=()
        if [[ $mode == light ]]; then flags=(--no-default-features); fi
        cargo "+$version" test --locked --target-dir "$target" -p memobits-cli \
            "${flags[@]}" --bin mb --test web_build --test lsp -- web_
        app="$work/$version/$mode"
        "$bin/mb" init --web "$app"
        "$bin/mb" check --project "$app"
        "$bin/mb" test --project "$app"
        "$bin/mb" build --web --project "$app" --output "$app-site"
        MEMOBITS_MB="$bin/mb" python3 -B crates/memobits-runner/web/platform/build.py \
            "$app" "$app-python"
        cmp "$app-site/app.wasm" "$app-python/app.wasm"
    done

    # A copy one directory too deep must not gain access to the checkout.
    cp "$bin/mb" "$bin/build/mb"
    "$bin/build/mb" doctor | grep -F 'Web SDK: unavailable'
    rm -rf -- "$bin/build"
    "$bin/mb" doctor | grep -F 'Web SDK: found at '
    rm -rf -- "$target"
done
