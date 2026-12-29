# Build a browser application

The example is a three-slot notebook written in Memobits. It creates its UI
through the SDK, saves each note in IndexedDB and restores it on reload.
Each slot accepts up to 4096 UTF-8 bytes. Delete removes the saved note.
The host supplies the HTML shell, styling and Worker bridge.

## Installed tools

Keep the installed `share/memobits/web` tree beside the `mb` executable.
The builder uses only the Python standard library. Install Python 3.8 or
newer on an absolute PATH entry as `python3` on Linux and macOS or
`python.exe` on Windows. Start in an empty working directory.

```sh
mb init --web notebook
cd notebook
mb check
mb test
mb build --web --output ../site
mb serve ../site
```

The starter tests the 4,096-byte limit. The CLI runs unit tests only if
the compiled test module contains no imports. A test that calls a browser
function requires an actual browser harness. Use the installed tools to
build from the parent directory with
`mb build --web --project notebook --output site`.
The output directory is required. The command selects the current compiler
for both the Core build and `mb web-descriptor`. Neither a project-local
Python module nor `MEMOBITS_MB` or `MEMOBITS_DESCRIPTOR` overrides are
used by the CLI. Keep the SDK and compiler from the same distribution.

## Source checkout

The CLI prefers `share/memobits/web/platform` beside the executable, even
if that installation is incomplete. Without it, the CLI trusts only the
canonical profile directory inferred from the build script's output path.
It recognizes both the joined and split package and fingerprint layouts.
It does not search the current project or its parents. A custom target
directory works when Cargo keeps its intermediate files and binary under
the same profile directory. Keep that directory trusted. This check
identifies a location and cannot verify who placed an executable there.

Use the matching installed SDK when copying the executable, configuring
a separate Cargo build directory or using an unrecognized layout. Check
the `Web SDK` line of `mb doctor`. The command can exit successfully when
the SDK is missing. See the [discovery checks](../../../../docs/compiler/verification.md#web-sdk-discovery).

From the repository root, with `target/debug/mb` built, run

```sh
python3 crates/memobits-runner/web/platform/build.py \
  crates/memobits-runner/web/platform/example /tmp/notebook-site
target/debug/mb serve /tmp/notebook-site
```

Open [the local app](http://127.0.0.1:8000/). The output directory must be absent
or empty. The builder never removes a populated output directory. It stages
sources in a temporary directory and leaves project inputs untouched.
When running the Python script directly, set `MEMOBITS_MB` to override
the compiler path. It invokes `mb web-descriptor` by default. Supply
`MEMOBITS_DESCRIPTOR` to use the standalone descriptor tool instead.
Serialize builds externally when sharing a constrained build machine.

## Local preview

`mb serve DIRECTORY [--port N]` prints a loopback URL on startup. Open
that exact address, including the port. The default is 8000. Use port 0
to request a free port. Changing ports changes the browser storage origin.
Use distinct origins for different apps, especially with service workers.
Stop the preview with Ctrl+C. Rebuild into a fresh directory and restart
the preview to pick up changes.

The preview reads the generated `.mb-preview.json` inventory and checks
the SHA-256 of each listed file. It accepts at most 4,096 site files
totaling 128 MiB and a 1 MiB inventory. It keeps this snapshot in memory.
The server handles GET and HEAD on 127.0.0.1 for exact generated routes.
It exposes no directory listing, inventory, or files added after the build.
Preview requires a trusted, completed build with regular files. Hashes cannot
authenticate the party that generated the site and its inventory. Keep the
preview local and use a dedicated static host for deployment.

## Project layout

A project contains `src/main.mb`, optional additional `src/*.mb` modules,
and `policy.json`. Open this folder directly in the editor. The CLI and
language server resolve SDK modules and imports from the same installation.
The CLI builder stages the flat source files and policy in a temporary
directory. The compiler resolves the SDK and supplies the implicit manifest.
The standalone script's compatibility mode with `MEMOBITS_DESCRIPTOR`
instead copies the SDK and writes a temporary manifest for older compilers.
A physical `project.toml` in the source project would select a different
project in the editor and is rejected by the builder. Files outside the staged
inputs are unavailable to compile-time embedding. Use `public/` for site assets.

From outside a manifest-free app, use `mb check --project DIRECTORY`,
`mb test --project DIRECTORY` and `mb coverage --project DIRECTORY`.
The last command measures pure tests and rejects reachable browser imports.
Run the UI in a browser. See [Dispatch Desk](../../../../benchmarks/development/dispatch-desk/README.md)
for a complete offline example and separate browser test.

Module names must be unique. Optional `public/` files may be PNG, JPEG, WebP,
text, JSON, MP3, WAV, Ogg, MP4 or WebM assets with URL-safe names. Nested
directories, symlinks, executable scripts and duplicate output names are
rejected. The output is a flat directory containing the Wasm artifact,
descriptor, policy, host modules and page shell.

The policy lists grants such as `ui`, `storage` and `state`. Storage requires
an explicit namespace and numeric keys. See [services](services.md) and
[UI](ui.md) for the service contracts. Grant only the capabilities the app
needs. The app runs in a persistent Worker. The host checks the artifact
against its descriptor before execution. All accepted policy fields become
public. The builder rejects known native settings including storage paths
and SQL statements, but cannot recognize secrets in other fields.

## Optional workers and host routes

The [advanced example](advanced-example) declares a `jobs` map whose
positive numeric IDs select a single input file under `jobs/`. There can
be at most 16 entries. Each source compiles separately with its own
descriptor. A job reads its input with `wire`, returns an i32 and cannot
dispatch host commands. Grant `advanced.jobs` for the parent to submit
work. The generated pool runs two workers concurrently and queues eight
requests, with a two-second deadline per active job.

The [advanced policy](advanced.md) describes same-origin host routes.
Deploy only public files in the site directory. Configure authorization,
challenge issuance and verification, notification subscriptions and peer
signalling on a trusted server. Never publish a native policy containing
filesystem paths, fixed programs, database configuration or credentials.

For PWA builds the builder embeds only explicitly granted background
and push routes in the service worker. Use the [bulletin example](../../platform/bulletin)
for a local refresh and the [test driver](../../platform/verify.cjs) for
delivery without an external push provider.

## Streaming and graphics projects

The same builder accepts the [stream](stream-example), [GPU](gpu-example)
and [hardware](hardware) projects. Copy the project directory before editing.
The generated policy is public. Keep credentials out of it. Package reviewed
shader definitions with the GPU application and use the IDs described in
the [GPU contract](gpu.md). Grant access to each remote service separately.
A static site does not implement an upload server. See the
[service protocol](services.md) for the server responsibilities.

## Offline installation

Set `"pwa": true` in the policy to generate a manifest, icons and a service
worker. Optional `title` sets the application name. Service workers require
a secure context, including loopback for local testing. The worker precaches
only the exact files produced by the build, with a content version and
scope-specific cache name. It removes older caches for its own scope on
activation. Updates follow the browser service worker lifecycle and may
wait until existing app tabs close. Browser storage can be evicted by the
user agent. Offline support does not grant network access or cache requests
to external services.

## Verification

From the repository root with the compiler built in `target/debug`, run
`python3 crates/memobits-runner/web/platform/builder_test.py`.
The integration tests require Node.js for the generated service worker syntax
check. They build into temporary directories and check CLI tool selection,
descriptor integrity, compiler diagnostics, cache version changes, PWA opt-out,
invalid inputs and output preservation.
Run `python3 crates/memobits-runner/web/platform/preview_test.py` for
loopback startup, route restrictions, snapshot integrity and shutdown.

## Hosting boundaries

The generated page limits images and media to its origin and blob URLs
through a Content Security Policy. It disables object embedding and form
navigation. The restrictive script policy allows the local SDK and Wasm
compilation. The broker separately checks configured network endpoints.
If embedding the SDK in your own shell, preserve these restrictions,
especially for media redirects. A permitted link is a navigation and its
server controls subsequent redirects. Only grant trusted destinations.

A cached shell can outlive the files on the server. To retire an offline
installation, unregister the service worker for this scope and clear its
caches in the browser. Disabling PWA generation only affects the new build.
The notebook uses IndexedDB for its records independently of the shell cache.
