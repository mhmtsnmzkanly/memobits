# Application examples

These applications use the source libraries in [libraries](../libraries/README.md).
Run commands from the repository root with a matching `mb`, `mb-runtime` and
Web SDK. Use fresh output paths and a private scratch directory for policies
and databases. The examples are local demonstrations and have no production
deployment configuration.

## HTTP consumers

| Application | Start here |
| --- | --- |
| [Stock service](stock-service/README.md) | REST inventory, validation, SQL transactions and binary export |
| [Relay board](board/README.md) | HTML/CSS task board, bounded server-sent events and reconnect |
| [Fieldnotes event catalog](catalog/README.md) | Server-rendered calendar with filtering, editing and protected forms |

All three require SQLite and a trusted native policy granting loopback
network access, storage and timers. Their examples create a private policy
and database. Authentication and TLS are outside these demonstrations.

## Streaming data

[Streaming import](import-stream/README.md) reads bounded CSV, JSON or binary
input and checks a portable parser across native and browser hosts. Its optional
transport submits only an aggregate to an explicitly selected loopback service.

## Web game consumers

| Application | Start here |
| --- | --- |
| [Marigold Market](mini-market/README.md) | Isometric delivery game |
| [Sunpear Orchard](garden/README.md) | Perspective scene with jumping |
| [Colony](colony/README.md) | Advanced game and victory replay |
| [Playhouse Test Range](game-lab/README.md) | Small technical fixture |

Build a fresh site with the matching SDK using the game builder. Serve the
generated directory on loopback and use the application README for controls
and browser tests. Browser storage is scoped to the origin and may be cleared
by the browser. WebGL availability depends on the browser and graphics setup.
