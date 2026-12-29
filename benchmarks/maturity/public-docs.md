# Public documentation checks

From the repository root, select matching installed tools and the compiled
Core inventory helper. Use the default profile with both Wasmi and Wasmtime
available. The helper is built from
[`core_inventory.rs`](../../crates/memobits-resolve/examples/core_inventory.rs)
with the following command from the repository root.

```sh
cargo build --locked -p memobits-resolve --example core_inventory
python3 benchmarks/maturity/public_docs.py --check \
  --mb /path/to/mb \
  --core-inventory target/debug/examples/core_inventory
```

The check compares the [library signatures](public-api.md) with public
declarations in the two source libraries and the staged HTTP adapters.
It also checks the [Core inventory](../../docs/development/maturity/core-api.md)
using the existing renderer and compares CLI help and version schema against
the [CLI contract](public-cli.json). Build-specific version, revision, target
and profile values are excluded from that comparison.

The selected game README example is copied into a temporary project with a
test and a main function. The check runs the source and the same Core artifact
on Wasmi and Wasmtime, checking the expected result of 26 in all three runs.
It also creates the README Web starter and runs its
check, test and Web build. It does not execute arbitrary shell snippets or
start the preview server.

For an intentional signature or CLI change, run with `--write --mb /path/to/mb`
and review the generated diffs. The Core inventory has its own generator and
contracts. The source scanner covers the declaration forms used in these
libraries. New syntax may require updating the scanner. Host permissions,
runtime behavior, browser interactions and full documentation prose require
their separate tests and review.
