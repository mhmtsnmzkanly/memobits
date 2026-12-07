# Known limits — FW-01 reference input (draft)

Status: historical non-normative review input. For the maintained user reference, see [known limits](../language/known-limits.md).
Originally based on the [experimental findings inventory](experimental-findings-inventory.md)
and the accepted [language decisions](../language/decisions.md).
Current support must be checked against the [feature inventory](../language/feature-inventory.md)
and runnable [guide](../../examples/guide/README.md). Examples below show
documented spelling or conceptual fragments, not freshly executed fixtures.

| Topic | Current rule / workaround | Related findings |
| --- | --- | --- |
| Bindings | Inferred `var x := 1;` or annotated `var x: i32 = 1;`; do not mix operators. | F20 |
| Parameter modes | `fn read(x: borrow T)`, `fn update(x: share T)`; receiver spelling is separate. | F14 |
| Enums | `type State [Ready, Done]` with no trailing semicolon; use qualified nominal variants. | F06, F34 |
| Errors | `T ! E` requires Error or an Error-derived type; a plain enum is not enough. | F07 |
| Imports | Direct module imports activate public extensions; selective symbol imports alone do not. Import interfaces and any types used in signatures explicitly. | F02, F30 |
| Allocation | List requires `use alloc::List;` and an allocation-enabled build. | F18 |
| Ownership | Non-primitive values move; use borrow/share or supported explicit replacement rather than partial moves. Aggregate copy remains gated; payload-free enum copy is planned. | F03, F11, F23 |
| Borrowing | Named owners and explicit conversions where required; arbitrary temporary borrowing not supported. Static string literal argument support is planned, not a general relaxation. | F10, F15 |
| Mutation | Mutating List methods need a mutable place. List iteration lends elements; unbox requires ownership. | F27, F36 |
| Numeric types | Untyped integer range defaults to i32 when not otherwise inferred; use typed bounds. Unwrap optional bytes before casting. Plain integer overflow traps. | F13, F16, F28 |
| Match | Assignment statements need a block as an arm; use match or try for supported outcome handling. | F21, F22, F37 |
| Text | char is distinct from u32. Do not print UTF-8 bytes as Unicode scalars except for known ASCII data. Character conversions and write_str are planned. | F17, F33 |
| Artifact execution | Host imports require --project with the matching manifest. Normal build omits tests; build --tests makes a test artifact. | F19, F35 |
| Formatting | fmt --check reports noncanonical source; fmt followed by fmt --check should be a fixed point. A first-pass diff alone is not a defect. | F12 |

## Explicitly unresolved or reported defects

F08/F09/F32 are covered at a high level by FW-04, but the individual
reproduction variants must be recorded. F25/F26 (recursive enum match IR
errors), F31 (mixed aggregate layout), F39 (tuple destructuring), F40
(match inference), F04 (temporary receiver), F34 (alias variants) and F38
(diagnostic recovery) need triage; do not advertise support or prescribe a
semantic change without current evidence.

## Accepted but not yet shipped at the comparison baseline

LANG-09–16, COL-08, OWN-08 and TOOL-04–07 are listed in the accepted
2026-12-07 review and Phase F; LANG-06 remains accepted but deferred.
See the [work packages](../compiler/architecture-modernization/work-packages.md)
for dependencies and acceptance. This draft does not complete FW-01,
which also requires compiler diagnostic changes, negative tests, guide
verification where applicable, and links from docs/README.md.
