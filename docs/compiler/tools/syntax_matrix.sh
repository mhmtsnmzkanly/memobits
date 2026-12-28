#!/usr/bin/env bash
# Compare cold reference artifacts to a private cross-process cache per project.
# The switch from Core to Component forces a rebuild with matching raw trees.
set -euo pipefail
[[ $# == 2 ]] || { echo "Expected two paths to mb" >&2; exit 2; }
before=$(realpath "$1")
after=$(realpath "$2")
cd "$(dirname "$0")/../../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/reference" "$tmp/rebuild" "$tmp/hit"
for p in examples/guide/project.toml examples/topics/*/project.toml examples/apps/*/project.toml; do
    name=${p%/*}
    name=${name//\//_}
    cache="$tmp/cache/${p%/*}"
    for mode in core component; do
        flags=()
        if [[ $mode == core ]]; then flags+=(--core); fi
        out="$name-$mode.wasm"
        "$before" build "${flags[@]}" --project "$p" --output "$tmp/reference/$out" >/dev/null
        for step in rebuild hit; do
            "$after" build "${flags[@]}" --project "$p" --cache-dir "$cache" \
                --output "$tmp/$step/$out" >/dev/null 2>"$tmp/log" || { cat "$tmp/log" >&2; exit 1; }
            for file in "$out" "$name-$mode.json"; do
                cmp "$tmp/reference/$file" "$tmp/$step/$file"
            done
            if [[ $mode == component ]]; then
                cmp "$tmp/reference/$name-$mode.wit" "$tmp/$step/$name-$mode.wit"
            fi
            if [[ $step == hit ]]; then
                grep -q '^Build cache hit' "$tmp/log"
            elif grep -q '^Build cache hit' "$tmp/log"; then
                echo "Unexpected artifact hit for $p $mode" >&2
                exit 1
            fi
            if [[ $step == hit || $mode == component ]]; then
                grep -Eq '^Syntax reused: .* [1-9][0-9]* module trees' "$tmp/log" || {
                    echo "No module tree hit for $p $mode $step" >&2
                    cat "$tmp/log" >&2
                    exit 1
                }
            fi
            echo "$p $mode $step $(grep '^Syntax reused:' "$tmp/log")"
        done
    done
done
