# Experimental findings inventory — 2026-12-06

Status: review draft, not an accepted language decision or a new implementation plan.
Compared against main at `eff87dc7c73e7f46ed9961c83a3128ae699698b1` on 2026-12-07.
Source: owner-supplied experimental findings report (Turkish/English), dated
2026-12-06. This is a normalized transcription, not a verbatim archive; it
preserves one row per supplied finding, diagnostic, location and workaround
summary. Original full diagnostics, paths and prose remain in the supplied
report outside this repository. Do not use draft line numbers as current
source locations. No reproduction or compiler execution was performed here.

The supplied catalog enumerates **22 projects and 86 findings**;
all per-project counts reconcile. The [modernization plan](../compiler/architecture-modernization/README.md)
mentions 23 projects; the missing or differently counted project is not
identifiable from the supplied report. Do not invent it. The zero-finding
projects are blackjack and neuro-arena. Tetris records normal formatting,
not a compiler failure. A workaround is not evidence that the original
failure was fixed.

## Authority and use

[Decisions](../language/decisions.md) govern language semantics;
[feature inventory](../language/feature-inventory.md) records support;
[work packages](../compiler/architecture-modernization/work-packages.md)
govern execution and dependencies. [Implementation details](../compiler/implementation-details.md)
include historical limits, not necessarily current behavior. Group IDs here
are local traceability labels, not new LANG/OWN/TOOL IDs. No new rule,
implementation priority or merge authorization is implied.

## Project coverage

| Project | Location | Reported | Indexed |
| --- | --- | ---: | ---: |
| xor-mlp | [apps/xor-mlp](../../examples/apps/xor-mlp/README.md) | 5 | 5 |
| ascii-flow | [apps/ascii-flow](../../examples/apps/ascii-flow/README.md) | 5 | 5 |
| battleship | [games/battleship](../../examples/games/battleship/README.md) | 3 | 3 |
| blackjack | [games/blackjack](../../examples/games/blackjack/README.md) | 0 | 0 |
| boids | [apps/boids](../../examples/apps/boids/README.md) | 1 | 1 |
| btree-tx | [apps/btree-tx](../../examples/apps/btree-tx/README.md) | 8 | 8 |
| connect4 | [games/connect4](../../examples/games/connect4/README.md) | 6 | 6 |
| game2048 | [games/game2048](../../examples/games/game2048/README.md) | 3 | 3 |
| genetic-vm | [apps/genetic-vm](../../examples/apps/genetic-vm/README.md) | 1 | 1 |
| hangman | [games/hangman](../../examples/games/hangman/README.md) | 4 | 4 |
| http11-parser | [apps/http11-parser](../../examples/apps/http11-parser/README.md) | 8 | 8 |
| mastermind | [games/mastermind](../../examples/games/mastermind/README.md) | 4 | 4 |
| minesweeper | [games/minesweeper](../../examples/games/minesweeper/README.md) | 3 | 3 |
| neuro-arena | [apps/neuro-arena](../../examples/apps/neuro-arena/README.md) | 0 | 0 |
| regex-dfa | [apps/regex-dfa](../../examples/apps/regex-dfa/README.md) | 4 | 4 |
| repl | [apps/repl](../../examples/apps/repl/README.md) | 6 | 6 |
| rl-tool-agent | [apps/rl-tool-agent](../../examples/apps/rl-tool-agent/README.md) | 2 | 2 |
| snake | [games/snake](../../examples/games/snake/README.md) | 7 | 7 |
| sokoban | [games/sokoban](../../examples/games/sokoban/README.md) | 5 | 5 |
| sudoku | [games/sudoku](../../examples/games/sudoku/README.md) | 1 | 1 |
| tetris | [games/tetris](../../examples/games/tetris/README.md) | 1 | 1 |
| wordle | [games/wordle](../../examples/games/wordle/README.md) | 9 | 9 |
| Total | | 86 | 86 |

## Resolution matrix (deduplicated)

Status describes the documentation baseline, not fresh verification.
"Planned" means a named package exists; "gap" means no explicit acceptance
case was identified, not proof that the compiler currently fails.
Some reports map to multiple groups, so the counts are not additive.
F41 is a related planned follow-up, not a new original finding.

| Group | Status | Existing contract / package | Findings mapped | Scope and next evidence |
| --- | --- | --- | ---: | --- |
| F01 | Planned | LANG-11 / FW-03 | 1 | Receiverless associated functions in extend; verify resolution, visibility, and generic forms. |
| F02 | Existing rule | IFACE-04 | 1 | Selective symbol imports do not activate extensions; explicit module and operator-interface imports are intentional. Document, not change. |
| F03 | Deferred / decision needed | OWN-02, COL-02 | 5 | Non-primitive aggregate copy is gated; implicit partial moves are explicitly excluded. Assess explicit copy for primitive-only records separately; do not silently enable automatic copy. |
| F04 | Unscheduled candidate | OWN-01, IFACE-03 | 1 | Temporary aggregate receiver/projection restriction. Reproduce on current main; decide which nonescaping temporary receivers should be admitted and test exact cleanup. |
| F05 | Existing rule | AGG-01 | 1 | Public type does not make fields public; document independent visibility. |
| F06 | Existing rule / planned diagnostics | LANG-01 / FW-01 | 3 | Nominal enum syntax and trailing semicolon; add reference examples. No syntax change assumed. |
| F07 | Existing rule / planned diagnostics | OUT-02 / FW-01 | 3 | Error side requires Error-derived type; retain policy, improve root-cause diagnostics. |
| F08 | Planned, variants need explicit coverage | OWN-08 / FW-04a,b | 6 | Forwarded share and repeated calls: test same-function forwarding, borrow loop then share, match/pop loop, multiple disjoint share arguments, outcome-returning call with try and match. Verify no overlapping loan is accepted. |
| F09 | Planned | OWN-08 / FW-04a,b | 4 | Whole borrow/share of List-containing records, including all-List and mixed scalar shapes. Correct misleading String diagnostic. |
| F10 | Existing restriction / candidate | OWN-03, OWN-04 | 2 | Borrowing array and enum temporaries requires a named owner; LANG-12 applies to string literals only. No broader rule approved. |
| F11 | Planned | LANG-10 / FW-03 | 8 | Unit enum equality and copying, including literal operands, field/index reads and repeated value arguments. Payload enums unchanged; explicit copy method compatibility must be checked. |
| F12 | Planned / evidence distinction | TOOL-06 / FW-06 | 3 | Formatter fixed point. The report demonstrates normalization, not necessarily non-idempotence. Reproduce fmt then fmt --check; ordinary reformatting is expected. |
| F13 | Planned | LANG-13 / FW-02 | 5 | Numeric suffixes in ranges and initializers; typed range default remains i32 without context. |
| F14 | Existing rule / planned reference | LANG-03 / FW-01 | 8 | Parameter mode follows colon; improve SE002 hint and document self exception. |
| F15 | Planned | LANG-12 / FW-03 | 7 | Static string literals passed directly to borrow string; explicit literal .borrow() and arbitrary temporaries are distinct cases, not assumed accepted. |
| F16 | Existing rule | STR-05 / NUM-04 | 2 | byte_at returns u8?; inspect Some/None before numeric cast. |
| F17 | Planned | LANG-13 / FW-02 | 4 | char/u32 conversion, invalid Unicode scalar tests. |
| F18 | Existing rule / planned reference | COL-03 / FW-01 | 1 | List requires explicit alloc import and enabled allocation. |
| F19 | Existing rule / documentation | HOST-01 / FW-01 | 3 | Host-bearing artifacts require manifest; document both run and exec and improve diagnostic if needed. |
| F20 | Existing rule | LANG-02 | 2 | Use inferred := or annotated : T =; no mixed declaration syntax. |
| F21 | Planned | LANG-14 / FW-05 | 1 | Postfix outcome propagation and early return cleanup. |
| F22 | Existing rule | LANG-04, PAT-01 | 1 | Assignment is a statement, so match arm uses a block. |
| F23 | Existing rule | OWN-01, OWN-03 | 3 | Owned values move; use borrow for repeated reads. Explicit reborrowing where required; no automatic cloning. |
| F24 | Planned | LANG-15 / FW-02 | 1 | Module const arrays. |
| F25 | Gap: reproduce and triage | PAT-01, OWN-01 | 1 | Borrowed match on recursive enum with List<Box<Expr>> payload: TE018 assignment type mismatch. Related nonrecursive List payload field issue recorded in implementation-details (F3), exact recursive case not explicitly in Phase F. |
| F26 | Gap: reproduce and triage | PAT-01, OWN-05 | 1 | Consuming match on recursive enum with List payload: TE018 join scope mismatch and heap String move message; test discarded and bound payload, exact-once cleanup. |
| F27 | Existing rule / dependent friction | COL-06, Box | 1 | List iteration lends elements; unbox requires owner. The consuming-match failure F26 blocked pop-based alternative; consuming iteration itself is not approved. |
| F28 | Existing rule | NUM-01 | 1 | Checked integer overflow traps; checked operations or wider arithmetic for recoverable errors. |
| F29 | Planned diagnostics | TOOL-05 / FW-01 | 2 | Misordered TE017 and TE007; wrong secondary diagnostics for borrow argument; prioritize root cause without relaxing rules. |
| F30 | Existing rule | PKG-02 | 1 | Selective imports only introduce listed names. |
| F31 | Gap: reproduce and triage | AGG-03, OWN-01 | 1 | Mixed List and plain nested struct field layout rejection (LE900). Distinct from forwarding in F09. Test composition, mutation, move and cleanup. |
| F32 | Planned | COL-08 / FW-04 | 1 | Dynamic indices into same List for swap; equal indices no-op; preserve general overlapping-loan rejection. |
| F33 | Existing rule / documentation | HOST-01 | 1 | write_i32 emits labeled line; write_str TOOL-04 addresses text output, not a change to write_i32 contract. |
| F34 | Gap: clarify / reproduce | TYPE-06, TYPE-02 | 1 | Anonymous enum alias variant qualified lookup ME006; determine whether intended declaration-site identity rule, diagnostic gap, or resolver defect. No change assumed. |
| F35 | Existing rule / documentation | TOOL-01 | 1 | Normal Wasm build omits tests; use build --tests then test artifact. Zero tests not proof of test coverage. |
| F36 | Existing rule | OWN-03, COL-03 | 1 | Mutating pop needs mutable place; transfer into var local (not copy) or use permitted mutable parameter. |
| F37 | Planned | LANG-16, TOOL-05 / FW-01, FW-02 | 1 | Missing Option predicate and misleading TE024. |
| F38 | Gap: investigation | TOOL-05, compiler phase gates | 1 | Independent type error hides later ownership diagnostic. Investigate safe diagnostic recovery; never analyze invalid IR as valid or remove validation. |
| F39 | Gap: reproduce and triage | TYPE-05, OWN-01 | 1 | Direct destructuring of heap-owning tuple returned via try requires staging named owner; test direct calls separately and preserve cleanup. |
| F40 | Gap: reproduce and triage | LANG-04, PAT-01, NUM-04 | 1 | Expected type not reaching literal match arm; distinguish inference rule from bug, test annotated binding vs return context. Numeric suffixes mitigate but do not resolve. |
| F41 | Planned follow-up | COL-08 / FW-02 | 1 | List remove/insert reduce rebuild work; inferred from snake workaround, not an independent original entry. |

## Per-finding index

IDs follow the order inside each project in the source report. Source
locations are historical, relative to the project's src directory unless
marked scratch or target. Error codes may be secondary diagnostics.

| Finding | Group(s) | Historical location | Diagnostic | Observation and workaround |
| --- | --- | --- | --- | --- |
| xor-mlp-01 | F01 | `vec.mb:34` | SE002, ME006 | Receiverless splat in extend; moved to module-level functions. |
| xor-mlp-02 | F02 | `mlp.mb:71` | TE007, TE024 | Selective vec imports did not activate extensions or core ops; added module and interface imports. |
| xor-mlp-03 | F03 | `mlp.mb:97` | TE022 | Primitive-only Vec2/Vec3 still move-only; borrow inputs and explicit dup methods. |
| xor-mlp-04 | F04 | `mlp.mb:71` | TE017 | Temporary operator result receiver (a*b).sum(); staged named local. |
| xor-mlp-05 | F05 | `main.mb:12` | TE025 | Sample fields private across modules; marked fields pub. |
| ascii-flow-01 | F06 | `flow.mb:27` | SE002 | pub enum not declaration syntax; used pub type Name [variants]. |
| ascii-flow-02 | F07 | `flow.mb:124` | TE002, TE030 | Bare enum as error rejected; Error-derived struct wrapper. |
| ascii-flow-03 | F08 | `flow.mb:193` | BE005 | Forwarding graph share to helper rejected; inlined field operations. |
| ascii-flow-04 | F09 | `flow.mb:181` | LE900 | Whole borrow/share of struct with Lists rejected; pass fields. |
| ascii-flow-05 | F10 | `scratch main.mb:25` | TE017 | Temporary array literal cannot borrow; bind owner first. |
| battleship-01 | F11 | `ai.mb:65` | TE007 | Unit enum comparison rejected; match helper. |
| battleship-02 | F11 | `ai.mb:65` | TE017 | Indexed enum and variant temporary operands rejected; match indexed element. |
| battleship-03 | F12 | `ai.mb:105` | fmt | Match block comma normalization; fmt then check passed. |
| boids-01 | F09 | `boids.mb:158` | LE900 | Flock List plus scalar fields cannot be forwarded whole; pass List and constants. |
| btree-tx-01 | F09,F08 | `btree.mb:274` | LE900, BE005 | All-List struct forwarding fails; fields or single arena. |
| btree-tx-02 | F08 | `btree.mb:295` | BE005 | Borrow loop followed by share call fails; descent extracted to helper. |
| btree-tx-03 | F08 | `tx.mb:104` | BE005 | Share in match/pop loop fails; index borrowed log then clear. |
| btree-tx-04 | F08 | `btree.mb:303` | BE005 | Multiple disjoint share parameters in loop fail; single arena. |
| btree-tx-05 | F36 | `scratch bt1 main.mb:26` | TE017 | pop on immutable owned parameter; use mutable local. |
| btree-tx-06 | F37 | `scratch bt1 main.mb:22` | TE024 | is_none treated as field; match option. |
| btree-tx-07 | F38 | `scratch fn be / fn te` | TE002 then BE005 | Independent type error hides ownership error until corrected. |
| btree-tx-08 | F13 | `scratch bt1 main.mb:10` | SE002 | Suffixed initializer not parsed; unsuffixed and explicit cast. |
| connect4-01 | F06 | `board.mb:6` | SE002 | Trailing semicolon after enum; removed. |
| connect4-02 | F13 | `board.mb:51` | SE002 | Suffixed range literal not parsed; typed const bound. |
| connect4-03 | F13 | `board.mb:23` | TE002 | Untyped literal range inferred i32; typed bounds. |
| connect4-04 | F11 | `board.mb:24` | TE007, TE017 | Enum equality and temporary place rejected; match. |
| connect4-05 | F11 | `board.mb:101` | BE001 | Unit enum moved repeatedly; numeric player codes. |
| connect4-06 | F11,F03 | `main.mb:35` | TE022 | Indexed enum passed by value; inspect borrowed board. |
| game2048-01 | F14 | `logic.mb:17` | SE002, ME006 | Mode before name rejected; name: share T. |
| game2048-02 | F15 | `main.mb:54` | TE017 | String literal to borrow parameter rejected; owned parameter. |
| game2048-03 | F16 | `main.mb:37` | TE007 | Cast u8? directly rejected; match Some/None. |
| genetic-vm-01 | F09 | `evolver.mb:158` | LE900 | Population with List and scalar cannot borrow whole; pass field. |
| hangman-01 | F17 | `hangman.mb:20` | TE007 | char as u32 rejected; integer code points. |
| hangman-02 | F14 | `hangman.mb:40` | SE002 | Borrow before parameter name; after colon. |
| hangman-03 | F18 | `hangman.mb:16` | NE003 | Missing alloc import; added imports. |
| hangman-04 | F19 | `main.mb:6` | RE002 | exec host artifact without manifest; --project. |
| http11-parser-01 | F20 | `parser.mb:147` | SE002 | Annotated var with :=; inferred declaration instead. |
| http11-parser-02 | F21 | `parser.mb:217` | SE002 | Postfix ? rejected; try else return Err. |
| http11-parser-03 | F22 | `parser.mb:251` | SE002 | Assignment as match arm rejected; block. |
| http11-parser-04 | F07 | `types.mb:15` | TE002, SE002 | Enum error and derived enum rejected; derived struct plus enum. |
| http11-parser-05 | F11,F03 | `main.mb:93` | TE017 | copy on unit enum field rejected; borrow. |
| http11-parser-06 | F11,F03 | `main.mb:93` | TE022 | Enum field moved by value; borrow. |
| http11-parser-07 | F15,F10 | `parser.mb:118` | TE017 | Borrow on string literal and enum temporary rejected; owned wrapper and numeric comparison. |
| http11-parser-08 | F23 | `parser.mb:104` | BE001 | Owned string moved each iteration; borrow. |
| mastermind-01 | F14 | `game.mb:23` | SE002, ME006 | Borrow before parameter name; corrected. |
| mastermind-02 | F14 | `main.mb:25` | SE002, NE001 | Share before parameter name; corrected. |
| mastermind-03 | F17 | `main.mb:13` | TE007 | char cast rejected; ASCII byte loop. |
| mastermind-04 | F15 | `main.mb:48` | TE017 | Literal to borrow string rejected; owned parameter. |
| minesweeper-01 | F14 | `board.mb:68` | SE002, ME006 | Share before parameter name; corrected. |
| minesweeper-02 | F24 | `board.mb:20` | TE017 | Const arrays rejected; local arrays. |
| minesweeper-03 | F19 | `main.mb:14` | RE002 | Host artifact without --project; supplied manifest. |
| regex-dfa-01 | F20 | `dfa.mb:191` | SE002, NE001 | Plain var name = value rejected; typed declaration. |
| regex-dfa-02 | F39 | `dfa.mb:331` | TE017 | Direct destructure of List tuple via try rejected; stage local. |
| regex-dfa-03 | F08 | `regex.mb:96` | BE005 | Share through outcome call then loop fails; tuple returns instead. |
| regex-dfa-04 | F40 | `regex.mb:211` | TE013 | Literal match arm inferred i32 beside u32; typed helper return. |
| repl-01 | F07 | `parser.mb:41` | TE002 | Custom error not derived; used built-in Error. |
| repl-02 | F25 | `eval.mb:69` | TE018 | Borrowed recursive enum List payload binding fails IR; Box<List> workaround. |
| repl-03 | F26 | `eval.mb:72` | TE018 | Owned recursive match fails scope join or heap String validation; borrowed evaluator. |
| repl-04 | F27 | `eval.mb:19` | TE007 | unbox on borrowed List element fails; borrowed recursion. |
| repl-05 | F23 | `eval.mb:66` | TE017 | Bound borrowed payload needs explicit reborrow; args.borrow(). |
| repl-06 | F28 | `eval.mb:43` | RE007 | i32 overflow traps; i64 fold with range checks. |
| rl-tool-agent-01 | F29,F11 | `env.mb:117` | TE017, TE007 | Temporary error precedes equality error; integer code helper. |
| rl-tool-agent-02 | F30 | `main.mb:105` | NE003 | Tile type not explicitly imported; add symbol. |
| snake-01 | F14 | `snake.mb:110` | SE002, ME006 | Share before parameter name; corrected. |
| snake-02 | F17 | `main.mb:12` | TE007 | char as u32 rejected; ASCII byte loop. |
| snake-03 | F16 | `main.mb:14` | TE007 | byte_at Option cast rejected; match. |
| snake-04 | F03 | `main.mb:21` | TE022 | List Point element move rejected; read coordinates separately. |
| snake-05 | F15 | `main.mb:38` | TE017 | String literal to borrow string rejected; owned parameter. |
| snake-06 | F31 | `snake.mb:17` | LE900 | List plus nested Point field layout rejected; flatten Point. |
| snake-07 | F32,F41 | `snake.mb:145` | BE005 | Dynamic swap rejected; rebuild via pop/push. |
| sokoban-01 | F14 | `sokoban.mb:52` | SE002 | Mode before parameter name; corrected. |
| sokoban-02 | F17 | `main.mb:16` | TE007 | char cast rejected; numeric code points. |
| sokoban-03 | F15 | `main.mb:69` | TE017 | Literal borrow and explicit conversion rejected; owned parameter. |
| sokoban-04 | F23,F29 | `main.mb:67` | TE017 | Borrow arg needs explicit conversion; misleading whole-aggregate diagnostic. |
| sokoban-05 | F33 | `main.mb:93` | output | write_i32 labeled line; custom number printing. |
| sudoku-01 | F13 | `sudoku.mb:55` | TE002 | Literal range i32 passed to byte_at u32; typed bound. |
| tetris-01 | F12 | `main.mb:4` | fmt | Single-line import expanded; normal formatter behavior. |
| wordle-01 | F14 | `wordle.mb:9` | SE002 | Parameter mode before name; corrected. |
| wordle-02 | F06 | `wordle.mb:4` | SE002 | Enum trailing semicolon; removed. |
| wordle-03 | F34 | `wordle.mb:4` | ME006 | Anonymous enum alias qualified variants unresolved; nominal enum. |
| wordle-04 | F15 | `main.mb:50` | TE017 | Literal .borrow() rejected; owned string. |
| wordle-05 | F15 | `main.mb:14` | TE017 | Literal to borrow string rejected; owned string. |
| wordle-06 | F13 | `wordle.mb:22` | TE002 | Untyped range i32 passed to u32; parameter changed. |
| wordle-07 | F19 | `target/memobits/app.wasm` | RE002 | Host artifact requires project manifest; supplied. |
| wordle-08 | F35 | `target/memobits/app.wasm` | 0 tests | Normal build artifact excludes tests; use source tests. |
| wordle-09 | F12 | `wordle.mb:9` | fmt | Long signature reformatted; fmt then check passed. |

## Proposed review order (not authorization)

1. Reproduce F25 and F26 independently, along with F31, on the actual
   implementation baseline. Internal IR rejection and heap layout restrictions
   must not be treated as harmless syntax errors. Record whether each is
   supported, intentionally gated, already fixed, or an actual defect.
2. For FW-04a, explicitly cover every F08 variant, F09's field shapes and
   F32 dynamic swap. Verify true overlap, use after move and invalid aliasing
   remain rejected. If F25/F26/F31 require different root causes, propose
   separate child packages rather than silently broadening FW-04b.
3. Investigate F39, F40, F04 and F34; obtain a language decision if the
   intended behavior is not already specified. F38 needs a safe recovery
   design; never bypass type/IR/ownership validation.
4. Keep F03 separate from the accepted unit-enum Copy decision. Explicit
   aggregate copying and implicit copies are different policy questions.
5. Use the [reference notes](known-limits-draft.md) as input to FW-01, not as
   a competing normative language reference. Distinguish expected formatting
   changes from an actual formatter fixed-point failure.

## Closure criteria

For each group record exact SHA, minimal reproducer or accepted rule, expected
and observed output, assigned WP (if any), positive/negative test path,
execution mode, CI evidence, and resolution. Preserve the original finding
IDs when updating a group's status. The green Full CI at the comparison
baseline does not reproduce these discarded first-draft programs. Do not
mark a finding fixed simply because the example's workaround passes.

No production code, guide count, decisions, roadmap, or package gates changed.
