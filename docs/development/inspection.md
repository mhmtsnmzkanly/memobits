# Inspect a source program

Use a default or light installation. From a checkout, put
`target/debug` on PATH after building the CLI.

```sh
printf 'stats\nstep\nclear\ncontinue\n' | mb debug --project examples/topics/numeric/project.toml --break main:4
mb profile --project examples/topics/numeric/project.toml
mb coverage --project examples/apps/event-replay/project.toml
mb deps --why portable --project examples/apps/reading-parser/project.toml
```

## Stepping

`mb debug` pauses at the first source line. With `--break MODULE:LINE`,
execution starts immediately and stops on entry to the selected executable
line. Use the module name shown in the JSON profile and a one-based line.
For a nested module, keep the double colons in its name. A missing executable
location is an error. A breakpoint on an untaken path may never be hit.

| Command | Effect |
| --- | --- |
| `step` or `s` | Advance until the source module or line changes, including entry to another function. |
| `continue` or `c` | Resume this instance until the next breakpoint or completion. |
| `break math:2` | Replace the current breakpoint. |
| `clear` | Remove the breakpoint. |
| `stats` | Show the probe count and current linear memory size. |
| `quit`, `q` or end of input | Close the session and discard the instance. |

The debugger prints a bounded source excerpt. Consecutive probes on the
same line, including a single-line loop, do not repeatedly pause. A trap
reports the last visited probe, which can differ from the precise failing
instruction. Use ordinary `mb run` for the program's decoded return value.
No local variable inspector, stack navigation, expression evaluation,
remote debug protocol or attachment to an existing browser is provided.

## Measurements and coverage

The two reporting commands print JSON. Each entry in `runs` includes fuel,
initial and final linear bytes and a nullable error. A trapping test makes
the exit status unsuccessful. Subsequent tests run in fresh instances while
budget remains. Failed or interrupted measurements have `complete: false`.
An empty test set is rejected.

- `mb profile` runs the entry once. Linux reports thread CPU nanoseconds
  between probes and for the entire invocation. Other targets use JSON
  null for CPU. Probe transitions have overhead, including calls from Wasmi.
  Setup and the first interval can be unattributed. Interpret costs as
  instrumented observations. `growth_bytes` attributes changes in linear
  memory size to the preceding line. A fixed pool may allocate and free
  many values with zero growth. Host RSS and live objects are unmeasured.
- `mb coverage` builds the project in test mode. Its denominator is the
  unique module and line pairs with probes in code reachable from test
  exports. Entirely unreachable functions and uninstantiated generics are
  absent. A line is covered if any of its probes ran. Hits count probes,
  including compiler-generated operations, rather than source statement
  executions. Inspect missing branches on separate lines. This is not
  branch coverage.
- For optimization training use the separate revision-bound
  [profile workflow](../compiler/profile-guided-optimization.md).
  The inspection JSON cannot be used as training data.
- For packages, [dependency explanations](../language/package-dependencies.md)
  show the paths that bring a name or alias into a project. The editor's
  [outline and rename preparation](../language/lsp.md) work with unsaved
  source documents.

## Boundaries

The CLI checks the source graph and its lock. Use an import-free entry or
set of tests with internal source dependencies. Required grants, reachable
host imports, binary dependencies, isolated packages and prebuilt modules
are outside the inspection path. An empty grant set is enforced. The private
module can call only the probe hook. No trace imports or inspection memory
exports enter normal builds, packages or the disk cache.

For a manifest-free Web application, `mb coverage --project DIRECTORY`
accepts unit tests whose reachable code uses no browser imports. The
generated Web manifest describes the rest of the application. Its grants
are never installed in Wasmi. Exercise event handlers separately in a
browser as in [Dispatch Desk](../../benchmarks/development/dispatch-desk/README.md).

The Wasmi store limits linear memory to 64 MiB. Each invocation allows
100 million fuel by default, reducible with `--fuel N`. The compiler caps
static sites at one million. The command caps dynamic visits at two million
across all invocations. Instrumentation consumes fuel. Limits can stop a
workload that succeeds under ordinary execution. See the [CLI
regressions](../../crates/memobits-cli/tests/inspect.rs) and [backend
tests](../../crates/memobits-wasm/tests/backend.rs).
