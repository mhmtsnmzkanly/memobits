#!/usr/bin/env bash
# Run from the checkout root against the Linux ZIP produced by package-tools.py.
set -euo pipefail
archive=${1:?expected the default Linux ZIP}
work=$(mktemp -d)
trap 'rm -r -- "$work"' EXIT
unset MEMOBITS_MB MEMOBITS_DESCRIPTOR CHROMIUM_PATH

(cd "$(dirname "$archive")" && sha256sum --check "$(basename "$archive").sha256")
unzip -q "$archive" -d "$work/tools"
(
  cd "$work"
  ./tools/mb init --web notebook
  ./tools/mb build --web --project notebook --output site
)
MEMOBITS_MB="$work/tools/mb" python3 -B crates/memobits-runner/web/platform/preview_test.py
"$work/tools/mb" build --lib --core --session --project benchmarks/async-session/project.toml --output "$work/tasks.wasm"
node benchmarks/async-session/group.cjs "$work/tasks.wasm" "$work/tools/mb" "$work/tools/share/memobits/web"
node .github/scripts/preview-notebook.cjs "$work/tools/mb" "$work/site"
node crates/memobits-runner/web/platform/shell.cjs "$work/site"
python3 -B benchmarks/development/verify/run.py --bin "$work/tools" --mode default --browser --compat
bash .github/scripts/host-examples.sh "$work/tools"
