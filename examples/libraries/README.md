# Source libraries

The libraries are local source packages. Keep the repository's source tree
available when using them with an installed tool bundle. The bundle supplies
`mb`, `mb-runtime` and the matching Web SDK; these application libraries,
builders and original game assets come from the repository.

| Library | Use | Public API |
| --- | --- | --- |
| [png](png/README.md) | Bounded RGBA8 and zlib with a shared checksum dependency | [Source API](png/src/codec.mb), [CLI and Worker](../data/png-tool/README.md) |
| [mb-http](mb-http/README.md) | Portable HTTP routing and validation with a separate native event adapter | [Exports](mb-http/project.toml), [adapter](mb-http/adapter/) |
| [mb-game](mb-game/README.md) | Portable simulation and presentation data with a trusted Web shell | [Exports](mb-game/project.toml), [Web host](mb-game/web/README.md) |

## HTTP quickstart

Extract the matching complete tool bundle, add its directory to PATH and
run from the repository root. The builder locates the SDK beside `mb`.
Python 3.11 or later is required by the builder. Use a fresh scratch directory.

```sh
work=$(mktemp -d)
chmod 700 "$work"
export MEMOBITS_MB="$(command -v mb)"
mb test --project examples/libraries/mb-http/project.toml
python3 examples/libraries/mb-http/build.py examples/services/stock-service "$work/stock.wasm"
python3 examples/services/stock-service/policy.py --database "$work/stock.sqlite" \
  --port 18082 --output "$work/policy.json"
mb-runtime platform "$work/stock.wasm" --policy "$work/policy.json"
```

The [stock service](../services/stock-service/README.md) shows client
requests and shutdown. The [board](../services/board/README.md) adds
HTML views and bounded event streams. The adapter requires a dedicated
session and a private operator policy. It does not provide TLS, authentication
or arbitrary response headers. See the library README for sizes and errors.

## Game quickstart

Use a fresh destination outside the project and shared library.

```sh
work=$(mktemp -d)
python3 examples/libraries/mb-game/tools/build.py --bin "$(dirname "$(command -v mb)")" \
  examples/games/mini-market "$work/site"
python3 -m http.server 8080 --bind 127.0.0.1 --directory "$work/site"
```

Open http://127.0.0.1:8080/ while the local server is running.

The [market](../games/mini-market/README.md) and
[orchard](../games/garden/README.md) show two camera modes and
deterministic replays. The guest owns simulation state; the trusted host
schedules ticks, renders and persists saves. See the library README for
snapshot validation, entity limits and rendering contracts.

## Consume a source package

Declare a dependency in the consumer's `project.toml`. Paths are relative to
that manifest. For example, a game under `examples/games/my-game/` can use

```toml
[dependencies.game]
type = "source"
path = "../../libraries/mb-game"
import = []
memory = "internal"
```

Use `use game;` in the source and call exported functions through `game::`.
For HTTP use the same declaration with alias `http` and path
`../../libraries/mb-http`. The native HTTP adapters are staged by the HTTP
builder, and are not portable package exports. Copy a consumer from
[applications](../README.md#host-examples) to migrate application-local
routing or simulation into the library. Adjust dependency paths and preserve
the host policy or game configuration. Run the package tests, consumer tests
and host verification before replacing the previous artifact set.

These are local source dependencies. If relocating `mb-http`, preserve its
relative dependency on the Core portable package or update that manifest
path. The builders require their accompanying repository files and do not
install packages from a registry.
