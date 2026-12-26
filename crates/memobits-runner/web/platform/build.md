# Build a browser application

The example is a three-slot notebook written in Memobits. It creates its UI
through the SDK, saves each note in IndexedDB and restores it on reload.
Each slot accepts up to 4096 UTF-8 bytes. Delete removes the saved note.
The host supplies the HTML shell, styling and Worker bridge.

From the repository root, with the CLI and descriptor executable built, run

```sh
python3 crates/memobits-runner/web/platform/build.py \
  crates/memobits-runner/web/platform/example /tmp/notebook-site
python3 -m http.server 8000 --bind 127.0.0.1 --directory /tmp/notebook-site
```

Open [the local app](http://127.0.0.1:8000/). The output directory must be absent
or empty. The builder never removes a populated output directory. It stages
sources in a temporary directory and leaves project inputs untouched.
Set `MEMOBITS_MB` and `MEMOBITS_DESCRIPTOR` to override executable paths.
Serialize builds externally when sharing a constrained build machine.

## Project layout

A project contains `src/main.mb`, optional additional `src/*.mb` modules,
and `policy.json`. The SDK modules are copied into the staged project.
Module names must be unique. Optional `public/` files may be PNG, JPEG, WebP,
text, JSON, MP3, WAV, Ogg, MP4 or WebM assets with URL-safe names. Nested
directories, symlinks, executable scripts and duplicate output names are
rejected. The output is a flat directory containing the Wasm artifact,
descriptor, policy, host modules and page shell.

The policy lists grants such as `ui`, `storage` and `state`. Storage requires
an explicit namespace and numeric keys. See [services](services.md) and
[UI](ui.md) for the service contracts. Grant only the capabilities the app
needs. The app runs in a persistent Worker. The host checks the artifact
against its descriptor before execution.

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

With the same prebuilt tools, run `python3 crates/memobits-runner/web/platform/builder_test.py`.
The integration tests require Node.js for the generated service worker syntax
check. They build into temporary directories and check cache version changes,
PWA opt-out, invalid inputs and output preservation.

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
