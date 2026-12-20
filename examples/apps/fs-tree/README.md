# fs-tree

In-memory POSIX-style directory tree with `du` (disk usage) and `find` (glob, type, size, depth, and boolean predicate queries).

Features exercised: `List::insert` (sorted directory children) and `List::remove`, `Box` recursive `Expr` AST (`And`/`Or`/`Not`), `borrow fn` closure predicates (`find_with`), `T ?! FsError` (`resolve_opt`), `is_some`/`is_none`/`is_err`, `char as u32` in glob matching, `const` unit divisor table, `u64` block rounding, `write_str` with string interpolation.

Run from the repository root.

```sh
cargo run -p memobits-cli -- run --project examples/apps/fs-tree/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/fs-tree/project.toml
cargo run -p memobits-cli -- run examples/apps/fs-tree/target/cli/fs-tree.wasm --allow console
```

## Tests

`test fn` items check this project. `mb test` runs each one in a fresh instance; `mb build` and `mb run` leave them out of the artifact.

```sh
cargo run -p memobits-cli -- test --project examples/apps/fs-tree/project.toml --allow console
```

The report ends with this summary line (checked by `crates/memobits-cli/tests/examples_documented.rs`):

```text
test result: ok. 21 passed; 0 failed; 0 filtered out
```

## Expected output

Source and standalone Wasm runs print exactly the following on stdout, with empty stderr (this is checked by `crates/memobits-cli/tests/examples_documented.rs`).

```text
=== du -h --max-depth=1 / ===
    8.0K  (   8192 B, 2 entries)  /etc
    4.0K  (   4096 B, 2 entries)  /home
    256K  ( 262144 B, 2 entries)  /usr
     36K  (  36864 B, 3 entries)  /var
    304K  ( 311296 B, 9 entries)  /
=== du -s -b / ===
    286K  ( 293163 B, 9 entries)  /
=== find / -type f ( *.conf || *.log ) ===
  [   file]    1280 B  /etc/nginx/nginx.conf
  [   file]   18432 B  /var/log/nginx/access.log
  [   file]     512 B  /var/log/nginx/error.log
=== find / -size +4096 ===
  [   file]  262144 B  /usr/bin/mb
  [   file]   18432 B  /var/log/nginx/access.log
  [   file]    9000 B  /var/log/syslog
=== find / -type l ===
  [symlink]      11 B  /usr/bin/mb-fmt
=== after rm -r /var/log/nginx (removed 3 entries): du -s /var ===
     12K  (  12288 B, 1 entries)  /var
Result: Ok(i32(0))
```
