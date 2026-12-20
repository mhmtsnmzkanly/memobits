#!/usr/bin/env bash
# Measure the test process separately from the build and Cargo.
set -euo pipefail
binary=$(cargo test --locked -p memobits-syntax --lib --no-run --message-format=json | python3 -c '
import json, sys
binary, = [row["executable"] for row in map(json.loads, sys.stdin)
           if row.get("executable") and row["target"]["name"] == "memobits_syntax"]
print(binary)')
"$binary" parser::snapshots
if [[ "${1:-}" == --idle ]]; then
  python3 docs/compiler/tools/idle_runner.py
fi
for mode in cold events local cold-wide fallback cached trees retained; do
  MEMOBITS_SYNTAX_PROBE=$mode /usr/bin/time -f "$mode peak_rss_kib=%M" "$binary" --exact parser::snapshots::measure_snapshot_paths --nocapture
done
