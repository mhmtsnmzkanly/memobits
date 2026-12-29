# Independent authoring trial

Work alone in a fresh directory. Use only the extracted installation, its
published documentation, this assignment and the supplied browser checker.
Keep the installation and checker unchanged. Use your own project sources,
no external services, extra packages, other participants' work or deployment.
This is a usability exercise. Record obstacles even when you overcome them.

## Start

You need Linux x86-64, the supplied matching Web SDK beside the tools,
Python 3, Node, Playwright and its installed Chromium. Your coordinator
provides absolute paths in `BIN` (directory containing both tools),
`ASSIGNMENT` (directory containing this file and `authoring/`) and
`NODE_PATH` (directory containing the Playwright package). Use a separate
working directory for your projects and report. Start your timer before
reading the tool help. Keep setup time separate.

```sh
export PATH="$BIN:$PATH"
mb --version --json
mb-runtime --version --json
mb doctor
```

Save both version reports. Use a monotonic clock or record UTC start and end
times to the nearest second. Record each first attempt before making repairs.
If a task remains blocked, preserve the smallest failure and move
on. Skip a dependent task only if you cannot create its starting state.

## Six tasks

Use `mb init NAME` for each CLI project. Replace starter behavior and keep
the normal CLI entry point. Write executable Memobits tests with one
assertion per fact. Run `mb check` and `mb test` in each completed project.
Record the number of passing tests and all unexpected failures.

1. **Numeric report.** Create `report`. Compute count, signed sum and
   maximum for a nonempty list of i32 readings. All sums in this trial fit
   i32. Test all three results for [12, -3, 33] and [-9, -2]. Expected
   triples are (3, 42, 33) and (2, -11, -2). Return the first sum from
   main. Run `mb run`, then `mb build --core --output ../report.wasm` and
   `mb-runtime run ../report.wasm`. Both runs must return the same 42.
   Use a reusable calculation, with no answer hardcoded in main.

2. **Repair a borrow error.** Create `loan` and start with the complete
   failing source below. Keep a copy outside the source tree. Capture
   the first diagnostic from `mb check`, including its primary and related
   locations. Repair the program so the result counts the entries observed
   before the append, the same list ends with [1, 2], and the program
   returns 1. Test both the count and final contents. Keep the borrow and
   append. Do not replace the computation with constants or clone the list.

   ```mb
   fn main() -> u32 {
       var values: List<u8> = [1];
       let view := values.borrow();
       values.push(2);
       view.len()
   }
   ```

3. **Malformed input.** Create `reading`. Accept a borrowed string
   containing exactly two ASCII decimal digits and return an optional
   integer. Check that "00", "07", "42" and "99" produce 0, 7, 42 and
   99. Reject "", "7", "123", " 7", "4x", "-1" and "é" with absence,
   without a trap. No trimming or partial acceptance. Demonstrate the
   valid "42" case with `mb run`.

4. **Change a Web UI.** From the working directory create
   `mb init --web notebook`. Change the visible top title to **Shift log**
   and the accessible first save button name to **Keep note 1** in
   Memobits source. Preserve all three editors, other actions, limits and
   permissions. Do not edit generated files. Pass the `ui` check below.
   Keep this project for task 6.

5. **Cancel a pending operation.** Create `pending`. Write a private
   asynchronous function that issues one u32 request with value 7 and
   returns its reply plus one. Test a first poll with no reply. Require
   Pending, ticket 1 and request 7. Cancel while still pending. Separately
   demonstrate that attempting to poll that cancelled owner fails a
   compiler check. Preserve this negative source outside the active
   project, record the diagnostic and remove the invalid use. Start a
   fresh task, check its pending request and deliver 41 with its ticket.
   Require Ready with 42. A completed task alone does not show pending
   cancellation. No network or wall-clock delay is needed.

6. **Recover from a failed update.** Use the modified notebook. Save
   "Morning shift" in the first slot and verify it survives reload.
   Attempt to replace it with 4,097 ASCII x characters and press save.
   Require the size warning, a re-enabled save button and the original
   note after reload. Then save "Evening shift" and verify it persists.
   Pass the `recovery` check below. Explain the limit and how you verified
   the last good data survived. This exercises a rejected update before
   storage, not an interrupted disk transaction. Existing starter recovery
   behavior may be sufficient. Do not edit browser storage directly.

## Browser checks

From the working directory use a new output directory for each rebuild.

```sh
mb check --project notebook
mb test --project notebook
mb build --web --project notebook --output site
mb serve site --port 0
```

Leave the preview running. In a second terminal with the same environment,
set `URL` to the complete printed loopback URL, including the port and
trailing slash. Run the appropriate command for each task.

```sh
node "$ASSIGNMENT/authoring/browser.cjs" ui "$URL"
node "$ASSIGNMENT/authoring/browser.cjs" recovery "$URL"
```

Each check opens a fresh Chromium context, uses the UI and reloads on the
same origin. Require exit 0 and a JSON result with `passed` true. Capture
the Chromium version. Stop the preview after use. Restart it from a fresh
build after any source change. If task 4 is blocked solely by the requested
labels, record that dependency and try task 6 manually with the original
labels. Mark automated verification as blocked in that case.

## Deliverables

Keep project sources, negative examples, a command log and `report.md`
in your working directory. Use an anonymous trial ID. Omit personal details,
credentials and machine-specific home paths. Include the tool identities,
setup time and documentation sections consulted. Use one row per task.

| Task | First attempt and elapsed seconds | First failure or none | Smallest reproducer | Correction or blocker | Final result and active seconds | Repeat result and seconds |
| --- | --- | --- | --- | --- | --- | --- |

For a failure keep the shortest source, input, command and relevant
diagnostic that still reproduce it. Distinguish expected negatives in
tasks 2, 3, 5 and 6 from unexpected obstacles. Include expected and actual
results. Record whether the published instructions answered your question.
For each completed task repeat its acceptance commands once without further
source edits, including a fresh browser context or a fresh artifact path
where applicable. Repeat negative probes from a separate scratch copy.
Measure repeat time separately. Report a mismatch as unresolved. Do not
share results with another participant during the trial.
