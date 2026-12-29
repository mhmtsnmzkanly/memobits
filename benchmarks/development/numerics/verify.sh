#!/usr/bin/env bash
# Run the independent numeric checks serially, retaining successful reports.
set -euo pipefail
if [[ $# != 1 ]]; then
    echo "Usage: bash verify.sh NEW_REPORT_DIRECTORY" >&2
    exit 2
fi
unset PYTHONOPTIMIZE
dir=$(cd "$(dirname "$0")" && pwd)
out=$(realpath -m "$1")
mkdir -m 700 -- "$out"
cd "$dir/../../.."
export MBBIN=${MBBIN:-"$PWD/target/release/mb"}
python3 -B -m unittest discover -s "$dir"
python3 -B "$dir/trig_constants.py"
for project in "$dir/navigation" "$dir/invoice" crates/memobits-core/portable; do
    "$MBBIN" test --project "$project/project.toml"
done
"$MBBIN" test --project examples/apps/pid-robot/project.toml --allow console
"$MBBIN" test --project examples/apps/xor-mlp/project.toml
"$MBBIN" test --project examples/apps/stream-report/project.toml
for name in matrix regressions operators floating elementary sweep reductions decimal_matrix bigint parse; do
    echo "Checking $name"
    python3 -B "$dir/$name.py" >"$out/$name.json.tmp"
    mv "$out/$name.json.tmp" "$out/$name.json"
done
echo "Checking elementary functions with a growable heap"
python3 -B "$dir/elementary.py" --memory growable >"$out/growable.json.tmp"
mv "$out/growable.json.tmp" "$out/growable.json"
