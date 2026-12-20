# diff

Line-oriented Myers O((N + M) * D) and 2D DP Longest Common Subsequence (LCS)
diff tool with unified hunk grouping (`@@ -old,len +new,len @@`), in-place
edit-script patch application, and customizable line equality closures.

[Hunk construction](src/unified.mb) validates each operation with an indexed
loop. The first contributing line on each side sets its one-based start
with `??=`. Later operations update the counts without recomputing the start.
A pure insertion leaves the old side empty, so its start defaults to zero.

Features exercised: `loop let` while reversing the edit script, `List<T>` dynamic 2D/flattened-trace indexing, `List::insert`
and `List::remove`, `Box<DpTable>`, payload-free and optional fields (`u32?`),
`is_some`/`is_none`/`is_ok`/`is_err`, `T ?! DiffError`, `const` char arrays,
`char as u32`, numeric suffixes (`0u32`, `1u32`), `borrow fn(...)` closures, and
`write_str`.

## Modules
- `src/model.mb`: `OpKind`, `DiffOp`, `Hunk`, `DiffStats`, `DiffError`, `OP_PREFIXES`, stats, and `first_change_index`.
- `src/lines.mb`: UTF-8 line splitting (`split_lines`), exact and whitespace-trimmed equality helpers.
- `src/lcs.mb`: 2D suffix DP table (`Box<DpTable>`) and LCS backtracking diff.
- `src/myers.mb`: Myers shortest-edit-script algorithm with flattened `V` step trace.
- `src/unified.mb`: Hunk merging (`build_hunks`), unified diff formatting (`format_unified`), and in-place patch application (`apply_patch`).
- `src/main.mb`: End-to-end unified diff and patch round-trip demonstration.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/diff/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/diff/project.toml
cargo run -p memobits-cli -- run examples/apps/diff/target/cli/diff.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/diff/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 15 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
--- a/service.cfg
+++ b/service.cfg
@@ -1,6 +1,7 @@
-host = localhost
+host = 0.0.0.0
 port = 8080
-workers = 2
+workers = 4
+tls = true
 log_level = info
 timeout = 30s
-metrics = off
+metrics = prometheus
summary: lcs=3 inserted=4 deleted=3 myers_dist=7 lcs_dist=7 first_op=0 patch_ok=true
Result: Ok(i32(0))
```
