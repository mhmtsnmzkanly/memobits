# Repository guidance

Write code, diagnostics, comments, and documentation in English.

When adding or changing a supported language feature, update the runnable
guide in `examples/guide/` in the same change: put the check in the matching
topic module under `examples/guide/src/` as a `test fn` that uses `assert`
(one `assert` per fact). `main` in `examples/guide/src/main.mb` stays a small
program that returns `Ok(42)`; do not route checks through it.
Show executable behavior with a small example checked by `test fn` and
`assert`. For features that require multiple modules or CLI setup, point to an
existing runnable example and explain the setup and current limits in the
guide's comments.
Verify the guide with `mb test --project examples/guide/project.toml`, update
the expected test count in `examples/guide/README.md`, and verify the
documented source and standalone Wasm runs. Check any changed documentation
links and commands.

For compiler changes, start with the [roadmap](docs/roadmap.md#work-list)
and [verification contract](docs/compiler/verification.md). Follow the [language rules](docs/language/rules.md)
and the package-specific acceptance and CI gates; do not treat proposals as
shipped. A change to a language rule needs an owner decision and is recorded
by editing the relevant topic in the rules, not by appending a dated section.

Use `extend` for operations that belong to one type. Prefer `borrow self`
for queries, `share self` for updates and `self` for consuming transitions.
Keep orchestration and independent algorithms as free functions. See the
[worked examples](docs/agents/MEMOBITS_DEVELOPER_MASTERCLASS.md#choosing-an-extension).

Before writing Memobits code, read in this order:
[quick reference](docs/language/quick-reference.md) (syntax),
[known limits](docs/language/known-limits.md) (rules that cause diagnostics
and their workarounds), the runnable [guide](examples/guide/README.md) and its
`src/*.mb` files, [built-ins](docs/language/builtins-and-stdlib.md), and the
[CLI reference](crates/memobits-cli/README.md) for host profiles and console
I/O. The [developer masterclass](docs/agents/MEMOBITS_DEVELOPER_MASTERCLASS.md)
covers the language, tools and verification workflow in one place. The
ordered work list is in the [roadmap](docs/roadmap.md#work-list).
