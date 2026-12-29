# Memobits Developer Masterclass

Build a terminal task list, test it without typing, then run the same Wasm
file in two engines. Along the way you will decide who owns each string,
where mutation is legal and how a host grants console access.

1. [Trace a working program](#1-trace-a-working-program)
2. [Decode a packet and detect duplicates](#2-decode-a-packet-and-detect-duplicates)
3. [Build the task list](#3-build-the-task-list)
4. [Verify the host boundary](#4-verify-the-host-boundary)
5. [Diagnose failures](#5-diagnose-failures)
6. [Trace a compiler change](#6-trace-a-compiler-change)

For a release installation, follow the [platform guide](../compatibility.md#supported-targets-and-installation).
Use binaries from the same build and check the numeric example before
running the tutorial. The light build supports interpreter steps only.

## 1. Trace a working program

Start in the repository root with Rust and Cargo installed. Use the same
shell throughout so the locally built CLI stays on your path.

```sh
cargo build -p memobits-cli
export PATH="$PWD/target/debug:$PATH"
mb run --project examples/guide/project.toml
mb test --project examples/guide/project.toml
```

Open [main.mb](../../examples/guide/src/main.mb). Predict the result before
reading the last line. The entry returns `i32 ! Error`, so success and
failure are both visible to the caller.

| Expression | Result | Why |
| --- | --- | --- |
| `total(row.borrow())` | 30 | The function reads three array elements without taking the array. |
| `byte_length(label.borrow())` | 6 | The UTF-8 bytes of `aé€` occupy 1 + 2 + 3 bytes. |
| `words.get(0)` | `Some(6)` | [make_words](../../examples/guide/src/collections.mb) pushes its argument once. |
| `Ok(readings + label_bytes as i32 + first as i32)` | `Ok(42)` | The casts bring the unsigned counts into the result type. |

**Exercise.** Predict what changes if the index becomes 1. The
`try … else` handler returns `Err(Error { code: 1 })` before the sum.
Use `??` when a missing value has a meaningful fallback. Use `match`
when both branches need work. See [outcomes](../../examples/guide/src/enums_outcomes.mb)
for payload binding and [numbers](../../examples/guide/src/numbers.mb) for casts.

### Choosing an extension

Start with the caller. In [structs](../../examples/topics/structs/src/main.mb),
`Size(3, 4)` calls an explicit `fn construct(width: i32, height: i32) -> Self`.
The method supplies the scale and uses field shorthand for both dimensions.
When only padding changes, `Panel { padding: 1, ..base }` consumes the base.
A call can supply the base too. See `record_update_expressions` in
[aggregates](../../examples/guide/src/aggregates.mb).

Choose the receiver by asking what the caller can do after the call.

| Call | Receiver | Effect |
| --- | --- | --- |
| `s.area()` | `borrow self` | Read the same size again, even through a borrowed array. |
| `s.grow(2)` | `share self` | Observe the updated dimensions through the original mutable binding. |
| `job = job.advance();` | `self` | Consume the previous state and bind the returned state. |

In [enums](../../examples/topics/enums/src/main.mb), `Job` owns the transition.
The free function `run_batch` owns the queue and budget. Try reducing the
budget from eight turns to seven for two jobs. The last job stays queued.

Across modules, [trace.mb](../../examples/apps/cache-sim/src/trace.mb) uses
`use cache;` to activate `pub extend Cache`. Export the methods too.
For an interface, group the implementation in `extend Cart of Subtotal`
or qualify members inside `extend Cart`. The [generics guide](../../examples/guide/src/generics.mb)
implements `fn Subtotal::total(borrow self) -> i32` and `fn WithFee::total(borrow self) -> i32`.
Compare `cart.Subtotal::total()` with `cart.WithFee::total()` to see which
implementation adds the fee. The same guide selects a conversion with
`amount.Convert<i32>::convert()` and reads a constant with `GuideScore::Bounded::Step`.

### Read a membership check in evaluation order

[Hangman](../../examples/apps/mini-games/src/games/hangman/rules.mb) checks
`letter in game.tried`. With these simple operands it answers the same
question as `game.tried.contains(letter)`. Use `letter not in game.tried`
for a new guess. If either operand has effects, the order matters.
`next_id() in inventory()` captures the ID first. The method call
`inventory().contains(next_id())` evaluates the inventory first.

An empty collection has no members. Range membership supports both
spellings too. For a key set or map, keep `.contains(key)` and the key's
identity contract. For a substring, use `text.find(needle)` to get a byte
offset. An empty needle matches at zero.

### Group related constants

The [boids grid](../../examples/apps/boids/src/boids.mb) exports its dimensions
as `pub const { WIDTH: i32 = 40, HEIGHT: i32 = 16 };`. This replaces
`pub const WIDTH: i32 = 40;` and `pub const HEIGHT: i32 = 16;`. Import either
name independently. Keep tuning parameters in a private `const { ... };`
group. A later member can supply a value to an earlier one, as in the
[numbers guide](../../examples/guide/src/numbers.mb).

### Share a size calculation

The [numbers guide](../../examples/guide/src/numbers.mb) defines
`pub const fn sample_bytes(count: u32) -> u32 { count * 2 }`.
With `const SAMPLE_BYTES: u32 = sample_bytes(21);`, the compiler computes
42 before laying out an `array<u8, SAMPLE_BYTES>`. Call `sample_bytes(count)`
with input from a packet to run the same formula at runtime.

Run `mb test --project examples/guide/project.toml constant_functions_share_checked_arithmetic`.
The test also shows how `group != 0 && count % group == 0` avoids a zero
divisor. Keep the guard inside the function so it short-circuits during
both constant evaluation and normal execution.

## 2. Decode a packet and detect duplicates

Run just the [packet test](../../examples/guide/src/core_collections.mb).

```sh
mb test --project examples/guide/project.toml core_packet_keys_need_no_imports
```

```memobits
type PacketId { id: u32 }

extend PacketId of KeyIdentity {
    fn key_id(borrow self) -> u32 { self.id }
}

test fn core_packet_keys_need_no_imports() {
    let bytes: array<u8, 2> = [0, 42];
    let view: ByteView<2> = ByteView::all();
    var cursor: ByteCursor<2> = view.cursor();
    let id := cursor.read_u16_be(bytes.borrow()) ?? 0;
    var seen: KeySet<PacketId> = KeySet::new();
    assert(seen.insert(PacketId { id: id as u32 }));
    assert(!seen.insert(PacketId { id: 42 }));
    assert(cursor.remaining() == 0);
}
```

The view describes the range. The cursor tracks the position. Each read
borrows the actual bytes. Reading `[0, 42]` in big-endian order produces 42
and exhausts the cursor. The second insertion returns false because
`key_id` defines identity, even for a separately constructed record.

**Change one assumption.** Little-endian decoding would give 10752.
The second insertion would succeed. A short read would give `None` and
leave the cursor in place. The test's fallback of zero would then hide a
truncated packet if zero were a valid ID. In a decoder, handle that failure
before inserting anything. Compare the adjacent
[queue and cursor test](../../examples/guide/src/core_collections.mb).

Choose [KeyEquality](../../crates/memobits-core/collections.md) when two
different keys can have the same numeric ID. A hash collision must never
merge two records accidentally. These Core types need no imports or package
dependencies. See [byte I/O](../../crates/memobits-core/byte-io.md) for range
checks and [fixed-list](../../examples/topics/fixed-list/README.md) for
allocation refusal.

### Choose how to handle a missing value

| Intent | Form | Example |
| --- | --- | --- |
| Skip optional work | `if let Some(k) := lookup() { ... }` | [Cron](../../examples/apps/cron/src/parse.mb) tries a named month before parsing digits. |
| Stop scanning on absence | `loop let Some(b) := next() { ... }` | [Log analyzer](../../examples/apps/log-analyzer/src/log.mb) reads status bytes until the input ends or a separator appears. |
| Exit the current path | `let Some(i) := found else { return; };` | [INI editor](../../examples/apps/ini-config/src/validator.mb) creates a missing section and returns before indexing. |
| Keep the first value | `first ??= line_number(index);` | [Diff](../../examples/apps/diff/src/unified.mb) computes a hunk start only on the first contributing line. |

Use `var` in place of `let` when the extracted binding must change.
The [guide](../../examples/guide/src/enums_outcomes.mb) tests both forms.
A diverging `else` must leave the current path so the binding exists on
every path that reaches the next statement.

## 3. Build the task list

Create an empty project outside the checkout. Put the next three blocks
in the named files. The program stores tasks for one session. The command
`done` completes the oldest unfinished task. Repeating it after all tasks
are complete leaves the list unchanged.

```sh
work=$(mktemp -d)
cd "$work"
mkdir src
```

The manifest selects the CLI entry and declares a required capability.
The root module owns the host declarations. The child imports the two
public wrappers so its tests can exercise task logic without reading stdin.

### `project.toml`

```toml
[package]
name = "task-list"

[host.cli]
entry = "main::main"
allocator = "growable"
permissions.required = ["console"]
```

### `src/main.mb`

```memobits
use host::cli::io;
pub fn input_line() -> string? { io::read_line() }

pub fn say(text: borrow string) {
    io::write_str(text);
}

use todo;

fn main() -> i32 ! Error {
    todo::run()
}
```

### `src/todo.mb`

```memobits
use main::{input_line, say};

type Task { title: string, done: bool }

extend Task {
    fn construct(title: string) -> Self {
        Self { title, done: false }
    }

    fn print(borrow self) {
        if self.done { say("[x] "); } else { say("[ ] "); }
        say(self.title.borrow());
        say("\n");
    }
}

fn add(tasks: share List<Task>, title: string) {
    tasks.push(Task(title));
}

fn next_pending(tasks: borrow List<Task>) -> u32? {
    loop index, task in tasks {
        if !task.done { return Some(index); }
    }
    None
}

fn complete_next(tasks: share List<Task>) -> bool {
    let Some(index) := next_pending(tasks.borrow()) else { return false; };
    tasks[index].done = true;
    true
}

fn print_tasks(tasks: borrow List<Task>) {
    loop task in tasks { task.print(); }
}

pub fn run() -> i32 ! Error {
    var tasks: List<Task> = [];
    say("Commands: add <title>, done, list, quit\n");
    loop {
        say("> ");
        let Some(line) := input_line() else {
            say("\n");
            break;
        };

        if line.starts_with("add ") {
            let title := try line.slice(4, line.len()) else {
                say("Title is not on a UTF-8 boundary.\n");
                continue;
            };
            add(tasks.share(), title);
            say("Added.\n");
        } else if line.len() == 4 && line.starts_with("done") {
            if complete_next(tasks.share()) {
                say("Task completed.\n");
            } else {
                say("No pending tasks.\n");
            }
        } else if line.len() == 4 && line.starts_with("list") {
            print_tasks(tasks.borrow());
        } else if line.len() == 4 && line.starts_with("quit") {
            break;
        } else {
            say("Unknown command.\n");
        }
    }
    Ok(0)
}

test fn task_list_stores_and_completes() {
    var tasks: List<Task> = [];
    add(tasks.share(), "write tests");
    assert(tasks.len() == 1);
    assert(!tasks[0].done);
    assert(complete_next(tasks.share()));
    assert(tasks[0].done);
    assert(tasks[0].title.len() == 11);
}

test fn completion_skips_finished_tasks() {
    var tasks: List<Task> = [];
    add(tasks.share(), "first");
    add(tasks.share(), "second");
    assert(complete_next(tasks.share()));
    assert(tasks[0].done);
    assert(!tasks[1].done);
    assert(complete_next(tasks.share()));
    assert(tasks[1].done);
    assert(!complete_next(tasks.share()));
}

test fn completion_on_empty_list_is_safe() {
    var tasks: List<Task> = [];
    assert(!complete_next(tasks.share()));
    assert(tasks.len() == 0);
}
```

### Follow a title through the program

| Operation | Ownership decision |
| --- | --- |
| Read a line | `Some(line)` hands the string to the loop. `None` ends the session at EOF. |
| Strip `add ` | The ASCII prefix ends at byte 4. `slice` copies the title so it can outlive the line. |
| Add | `tasks.share()` lends exclusive access. The title moves into the record and the record into the List. |
| Complete | Search through a borrow. Return the index by value so the loan ends before the flag changes. |
| Print | `tasks.borrow()` gives read access. Borrowing the title avoids moving it out of the List. |

`let` fixes a binding. `var` permits mutation. In both cases the owner
can transfer a value. When choosing a parameter, ask whether the callee
must keep the value, modify it during the call, or only inspect it.
Compare the [ownership examples](../../examples/guide/src/ownership.mb).

### Why return an index?

The indexed loop borrows each task. Returning a `u32` gives the caller a
position it can use after the read ends. The list stays in the same order
between lookup and update. Inserting or removing tasks here could invalidate
that position. The `else` branch exits before indexing when the search fails.

Use `loop_counter` when you need the number of previous body entries.
For `loop n in 3..=9 step 3 reversed`, the values are 9, 6, 3 and the
ordinals are 0, 1, 2. A skipped entry still counts. Read it alongside
a shared argument without borrowing either the element or the collection.
See the [tested example](../../examples/guide/src/numbers.mb).

**Exercise after section 4.** Add an `undo` command that reopens the most
recently completed task. Decide how to represent completion order if users
can eventually choose a task by name. Test the empty history first.

## 4. Verify the host boundary

Run these commands in the temporary project before changing the exercise.
Formatting updates the source files if needed. All three tests should pass.

```sh
mb fmt
mb fmt --check
mb check
mb test --allow console
mb build --core --output task-list.wasm
mb build --output task-list.component.wasm
```

### Replay the task list

Save these lines as `session.txt`, including the newline after `quit`.

```stdin
add café
add tea
list
done
list
done
done
quit
```

```sh
mb run --allow console < session.txt
mb run task-list.wasm --allow console < session.txt
mb run --engine wasmtime task-list.wasm --allow console < session.txt
mb run task-list.component.wasm --allow console < session.txt
```

Compare each run with this transcript. The second listing shows that
completing the first task leaves the second pending. The last `done`
has no task left to change.

```text
Commands: add <title>, done, list, quit
> Added.
> Added.
> [ ] café
[ ] tea
> Task completed.
> [x] café
[ ] tea
> Task completed.
> No pending tasks.
> Result: Ok(i32(0))
```

The first command compiles source. The second runs the saved module with
Wasmi. The third selects Wasmtime for that same Core file. The fourth
reads the Component encoding and selects Wasmtime automatically.
A source test gets a fresh
instance. The application build excludes the test functions.

When reading a remote report, let the embedding application assign a
destination ID. With [HTTP access](../language/builtins-and-stdlib.md#scoped-http),
start the request and check for a nonzero handle. Poll between other work.
A 404 is a completed response with a possible body. A timeout has no body.
Close the handle in both paths. Use the
[scripted adapter](../../crates/memobits-cli/tests/http_host.rs) to test
completion and denial without depending on a live endpoint.

For application-owned reporting, declare `record` in
`[host.cli.custom]` and request optional `custom`. In the
[batch example](../../examples/topics/optional-console/src/main.mb),
`custom::record(count)` lets an embedded host collect the result.
Without a registration the same program uses console access if granted.
Run the [Rust SDK example](../../crates/memobits-runner/README.md) to
exercise the registered path. Create a registry for each trust boundary.
Eligible linked libraries share its callbacks.

Use `time::unix_ms()` to timestamp a report. Measure work by subtracting
two `time::elapsed_ns()` samples from the same execution. Avoid
assertions that require time to advance or random samples to differ.
For exact expected values, inject [scripted samples](../../crates/memobits-host/README.md#scripted-samples).
The [guide](../../examples/guide/src/host_services.mb) checks each grant separately.

For a file distributed with the program, use a manifest-relative
[embedded resource](../language/static-resources.md). The
[configuration reader](../../examples/apps/embedded-config/README.md) checks
fields after compile-time UTF-8 validation. The [PNG reader](../../examples/apps/embedded-image/README.md)
uses `byte_at` on the binary handle. Neither needs permission to read files
at runtime. For [shared Core execution](../compiler/embedded-hosts.md), build
with `--core` and give each host the same artifact.

For file conversion, import `use host::cli::fs;`. Bind `source` and `report` separately with
[runner grants](../../crates/memobits-cli/README.md#file-grants).
Handle a missing `fs::read("source")` before processing the text.
If `fs::create("report", text.borrow())` returns 0, report the
failure. A second run needs a fresh output path. Never assume the file
is complete after a failed write.

To accept configuration, request `args` and `env` under `[host.cli]`.
With required access, `args::get(0) ?? "demo"` defaults only when the
first argument is absent. An explicit empty string stays empty.
Pass `--allow args --allow-env MODE -- demo` to expose one argument and
the selected variable. Use `env::get("MODE")` to read it. A native host
can also provide `--allow-cwd WORKDIR`. Read that snapshot through
`env::get("WORKDIR")`. The name alone grants no file operations.
For optional access, handle denial before choosing a default for a
missing value. See the [executable checks](../../examples/guide/src/host_services.mb).

For a script, run `mb run task-list.wasm --allow console --exit-code < session.txt`.
The last prompt remains, the result line disappears and `Ok(0)` gives
status 0. Keep diagnostics on `io::write_error` so stdout can feed
another program. Check `io::is_terminal(1) == 1` before showing an
interactive prompt. The tutorial always prints prompts for replay.

**Negative check.** Run `mb run task-list.wasm` without the grant.
Expect `PE004` before the prompt. The [artifact header](../language/artifact-header.md)
records requirements. The host fixes grants at startup. For optional
permissions, follow [optional-console](../../examples/topics/optional-console/README.md).
For a different host boundary, use the [Component example](../../examples/topics/component/README.md)
and check the [supported ABI shapes](../language/component-model-contract.md).

Build the [console example](../../examples/topics/host-capability/README.md)
as a component. Its integer write and flush share one
`memobits:host/console@1.0.0` import. Compare the output with the core run,
then omit the console grant and check that execution stops before output.
Check the [host table](../language/component-model-contract.md#host-imports-v1)
when porting another program. Both formats support argument counts
and text through `use host::cli::args;`. The declared capability is
`args`. A runner flag after `--` becomes guest data.

Inspect `task-list.component.wit`. Its `main` export describes the result
and its console import describes the reachable operations. Try deleting
the generated WIT in the temporary project and replaying the Component.
The executable carries the interface. Keep the JSON locator with the Wasm
file. A rebuild restores the WIT file.

For browser experiments, use the [frame probe](../../crates/memobits-runner/web/README.md).
Keep each call short and return control to the page after one step. Compare
startup failures and optional grants against the same core Wasm on the CLI.
For an interactive consumer, [Five notes](../../crates/memobits-runner/web/README.md#five-notes)
keeps the pitch table in the guest and device lifetimes in the page.

When changing toolchains, follow the [upgrade procedure](../compatibility.md#upgrade-procedure).
Keep the task list transcript as a fixture and compare it with the new
source and artifact runs. Preserve the original Wasm and locator together.

### Choose memory per dependency

Use the [codec exercise](../../examples/apps/binary-package/README.md) to
separate two questions. Does the package have its own memory? Does it
need its own file?

1. Build the binary codec and app as shown in the exercise. In `app.json`,
   find `"codec": "isolated"` under `dependency_memory`. The codec's path
   in `dependencies` is null. Both modules ship together.
2. In a temporary copy, change the dependency to source and select
   `memory = "internal"`. Refresh the lock and rebuild. The app still
   returns 42. This time the codec shares the app's memory.
3. For a Component, keep this codec internal. Its `prefix` function
   returns a view into the caller's string. Isolated Component calls
   support [owned transfers](../language/component-model-contract.md#linking-local-packages)
   but cannot return that borrowed view.

For new projects, start with the [automatic choice](../language/package-dependencies.md#dependency-memory).
Choose isolation explicitly when a bundled source library needs its own heap.

## 5. Diagnose failures

Start at the first failing stage. Keep the smallest input that reproduces
the failure and add a test that distinguishes the repair from the old behavior.

| Symptom | First check | Repair |
| --- | --- | --- |
| A name disappears across modules | Compare the declaration and the importing module. | Export the item and import it where used. Check [package exports](../language/package-dependencies.md) across projects. |
| BE001 after `add` | The function consumed the title. | Inspect it before transfer or borrow it from its new owner. |
| TE022 on extraction | A field or index still belongs to its container. | Borrow for inspection or use a supported removal operation. |
| BE005 during traversal | A reader is live while the same owner is being mutated. | Collect the decision during the read and mutate after the loan ends. |
| A packet stores UTF-8 in a byte array | Use `packet.bytes.view_str(0, end)` for a scoped view, or `try packet.bytes.to_utf8_string(length)` for independent storage. | Compute the bounds before the call. The borrow covers argument evaluation. See [byte methods](../../examples/guide/src/text.mb). |
| A string slice fails | Check byte offsets at both ends. | Use UTF-8 boundaries. For scalar traversal see [text](../../examples/guide/src/text.mb). |
| Only the saved module fails | Compare the build, host and grants. | Rebuild from the tested manifest and replay identical input. |

Consult the [quick reference](../language/quick-reference.md),
[known limits](../language/known-limits.md), [built-ins](../language/builtins-and-stdlib.md)
and [CLI reference](../../crates/memobits-cli/README.md) for exact contracts.

## 6. Trace a compiler change

Return to the repository root. Start with the
[in-memory client](../../crates/memobits-compiler/tests/snapshot.rs).
Imagine an editor checking an unsaved change to `todo.mb`.

1. The client supplies the project graph, target and source overrides to
   [Request](../../crates/memobits-compiler/src/lib.rs). Missing overrides
   fall back to the source loader. Check path identity first if a saved
   version appears in diagnostics.
2. Resolution finds the imports. Analysis selects calls and lowers the
   program to [typed IR](../compiler/typed-ir.md). Ownership checking
   verifies moves and loans. An editor can request recovery diagnostics
   on broken input. Discard results for obsolete revisions.
3. For a build, follow [lower and emit](../../crates/memobits-compiler/README.md).
   The backend checks ownership before emission. The client handles final
   packaging and execution. If checking succeeds but a title disappears
   at runtime, inspect [heap cleanup](../compiler/architecture.md#owner-cleanup)
   around the transfer and the next read.

For an export mismatch, inspect the [shared ABI](../compiler/architecture.md#shared-export-abi).
Both packaging paths first emit a Core module. A `u8` and an `i32` both
occupy one i32 slot there. The Component wrapper needs their original types
to publish distinct WIT signatures. For an owned string, also check the
memory exports and cleanup after the host reads the result.

For a regression, test the narrowest failing layer first. Add a neighboring
success case and check the diagnostic location for invalid input. For an
ownership change, exercise early return, allocation refusal and repeated
use of the same instance. Fresh test instances can hide leaks.

For a feature, compare [rules](../language/rules.md) with
[implementation evidence](../language/feature-inventory.md). A rule change
requires an owner decision. Add one assertion per fact to the matching
[guide module](../../examples/guide/src/), keep the entry at `Ok(42)` and
verify the [documented runs and count](../../examples/guide/README.md).
Follow [AGENTS.md](../../AGENTS.md) and the
[verification contract](../compiler/verification.md)
for the change. The [roadmap](../roadmap.md#work-list) separates production
work from experiments.


## 7. Build against a source library

Start with the [library quickstarts](../../examples/libraries/README.md). A source
dependency is selected in the consumer manifest using a path relative to
that manifest. Keep the matching SDK beside the compiler. The HTTP builder
stages native adapters and requires a private operator policy for execution.
The game builder creates a fresh site with a typed session and trusted browser
shell. The [application index](../../examples/README.md#host-examples) links the
consumer-specific controls, error cases and verification commands.

Use the [host matrix](../development/maturity/host-matrix.md) before changing
an export shape. Private Core support does not automatically imply Component
or browser projection support. Verify host denial and cleanup as well as the
successful path.
