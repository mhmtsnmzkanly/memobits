# Resuming a task across browser turns

Run from the repository root with Playwright and Chromium available.

```sh
mb build --lib --core --session --project benchmarks/async-session/project.toml --output target/async.wasm
node benchmarks/async-session/browser.cjs target/async.wasm
```

The trusted session keeps an owned label alive between calls. Its single
request uses ticket one. The test starts a 128-iteration loop and
resumes each yield on a fresh browser timer turn. It tries a stale reply,
waits on a real timer and delivers 38. The guest adds the label length and
returns 42, then reports closure. The page and Worker instantiate identical
bytes, check for growth and close their sessions independently. The timer
is host policy. The adapter reports 1 on yield and 2 while waiting. This adapter's numeric convention is specific to the example.

The [standalone case](../async-task/src/main.mb) exercises two requests,
cancellation and owned results on one fixed heap page.

Run `node benchmarks/async-session/deadline.cjs target/async.wasm mb`
with Playwright Chromium installed. The [worker client](../../crates/memobits-runner/web/state-session.md#deadline-for-synchronous-guest-calls)
finishes the regular session. A temporary variant loops synchronously in
advance. Separate instances exercise deadline, signal and termination.

The same browser command also runs [two task protocols](src/jobs.mb)
through a [timer adapter](jobs.mjs). It checks dispatch, rejection of late
replies, cancellation, fixed-heap exhaustion and a reference transcript.
See [owned tasks and event handlers](../../docs/development/tasks.md)
for protocol values, measurements and the interactive application boundary.

For concurrent roots, run
`node benchmarks/async-session/group.cjs target/async.wasm "$(command -v mb)"`.
The [task group](../../crates/memobits-runner/web/task-group.md) schedules the
[example](group.mjs) on the current thread or in a dedicated Worker per root.
