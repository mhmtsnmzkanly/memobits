# Interactive ASCII flowchart renderer

An experimental terminal tool for the `[host.cli]` host. Each line
you type is a small Mermaid-like statement. The program keeps every node and
edge it has seen and redraws the whole diagram as ASCII boxes and arrows.

Accepted lines (ids are printable ASCII without spaces or brackets):

- `A[Start]` defines a node with id `A` and label `Start`.
- `A[Start] --> B[Process]` defines both nodes and an edge from `A` to `B`.
- `exit` ends the session. End of input (EOF) also ends it.

Anything else prints a short parse error and the diagram is left unchanged.

- [src/flow.mb](src/flow.mb): the `FlowGraph` state (`List<Node>` and
  `List<Edge>`, all text stored as `List<u32>` Unicode scalars), the line
  parser `parse_mermaid_line`, the renderer `render_ascii_box`, and the
  `test fn` checks.
- [src/main.mb](src/main.mb): the terminal loop. It reads scalars with
  `read_scalar`, writes diagrams with `write_scalar` and prompts with `write_str`, and returns `0` on `exit` or
  EOF.

Behavior notes:

- Every edge draws its source box, a downward arrow centred under that box,
  and its target box, followed by a blank line. A node that takes part in
  several edges is drawn once per edge. This keeps the renderer a simple
  per-edge layout rather than a graph layout.
- Node ids are compared exactly. Repeated definitions of a node keep the first
  label.
- The parser reads one line at a time and rejects extra text after the target
  node before adding either endpoint.

Run from the repository root. Input comes from standard input, so pipe a file
of statements, one per line:

```sh
printf 'A[Start] --> B[Process]\nB[Process] --> C[Done]\nexit\n' | cargo run -p memobits-cli -- run --project examples/apps/ascii-flow/project.toml --allow console
cargo run -p memobits-cli -- build --core --project examples/apps/ascii-flow/project.toml
cargo run -p memobits-cli -- run examples/apps/ascii-flow/target/cli/ascii-flow.wasm --allow console < statements.txt
```

Run the standalone Wasm artifact with `--allow console` to grant console access.

## Tests

`test fn` items in `src/flow.mb` cover parsing a standalone node (id and label)
and rendering one edge between two nodes, checking the exact ASCII layout.

```sh
cargo run -p memobits-cli -- test --project examples/apps/ascii-flow/project.toml --allow console
```

The report ends with:

```text
test result: ok. 3 passed; 0 failed; 0 filtered out
```

## Expected output

With no input (standard input at EOF), the session shows the prompt once and
stops cleanly:

```text
flow> 
Input ended.
Result: i32(0)
```
