#!/usr/bin/env bash
# Run from the repository root with a release mb executable as the first argument.
set -euo pipefail
root="$(pwd)"
mb="$(realpath "${1:?pass the path to mb}")"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
for mode in fixed growable; do
  project="$scratch/$mode"
  mkdir -p "$project/src"
  {
    sed 's/^fn main()/pub fn run()/' crates/memobits-cli/tests/fixtures/alloc_layer/map_reuse.mb
    printf '\npub fn echo(value: string) -> string { value }\n'
  } > "$project/src/main.mb"
  {
    printf "[package]\nname='audit-map'\nversion='1.0.0'\n"
    printf "[host.cli]\nallocator='%s'\nstack_size=10240\n" "$mode"
    if [[ "$mode" == fixed ]]; then printf 'fixed_heap_pages=1\n'; fi
    printf "[exports]\nrun='main::run'\necho='main::echo'\n"
  } > "$project/project.toml"
  (cd "$project"; "$mb" build --lib --core --strip --output map.wasm)
  printf '%s ' "$mode"
  node "$root/docs/compiler/refactor/guest-alloc-count.cjs" "$project/map.wasm"
done
