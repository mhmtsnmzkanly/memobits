# Language consistency review

## Borrowed nested boxes

A reference expression used as a match scrutinee can contain nested boxes.
The type checker already admits this form and peels the boxes for pattern
checking. Lowering previously passed the expression to the projection-place
helper, which only accepts paths, fields and indices. A direct
`match x.borrow()` with `x: Box<Box<SomeType>>` therefore panicked during
compilation. Binding the reference first avoided the panic.

Lowering now evaluates reference-producing expressions once and addresses the
boxed contents from the resulting reference. Existing place expressions keep
their projection handling. The match remains read-only and the source loan
must still prevent overlapping replacement.

The regression cases in `borrow_match.rs` cover borrowed and shared reference
expressions, a bound reference, and replacement during a live payload loan.
The guide includes an executable example. Owned matches through multiple
boxes remain subject to the existing explicit-unbox rule.

## Scope

The review examined the documented boundaries for temporary owners, tuple
ownership, loans, inference, matches and closures. The existing restrictions
on moving projected owners, returning loans and consuming nested boxes were
preserved. Further differential probes and runtime tests remain useful for
other combinations of these features. No new language rule is proposed.

## Runtime probes

The following programs were run with the baseline and rebuilt CLI using
`mb run --project` on a temporary application manifest. Each expression
below is in a `fn main() -> u32` body unless otherwise stated. Successful
runs returned `u32(42)`. The enum declaration is
`type E [A(u32), B]` and the record declaration is
`type P { n: u32 }`.

| Topic | Probe | Baseline | Candidate |
| --- | --- | --- | --- |
| Temporary owner | `read(make().borrow())`, where `read(p: borrow P)` reads `p.n` and `make()` constructs `P { n: 42 }` | 42 | 42 |
| Nested owned box | `let x := Box(Box(E::A(42))); match x { E::A(n) => n, _ => 0 }` | TE017 | TE017 |
| Nested borrowed box | `let x := Box(Box(E::A(42))); match x.borrow() { E::A(n) => n, _ => 0 }` | panic | 42 |
| Boxed tuple | `let x := Box(Box((42u32, 1u32))); match x.borrow() { (a, b) => a }` | panic | 42 |
| Borrowed field expression | `let h := H { e: Box(Box(E::A(42))) }; match h.e.borrow() { E::A(n) => n, _ => 0 }`, with `type H { e: Box<Box<E>> }` | panic | 42 |
| Tuple ownership | `let t := (Box(Box(P { n: 42 })), 1u32); let (p, _) := t; unbox(unbox(p)).n` | 42 | 42 |
| Generic inference | `let n := match false { true => 0, false => id(42u32) }; n`, with `fn id<T>(x: T) -> T { x }` | 42 | 42 |
| Guarded match | `match E::A(42) { E::A(n) if n > 0 => n, E::A(_) => 1, E::B => 0 }` | 42 | 42 |
| Closure | `let n := 40u32; let f := fn() -> u32 { id(n) + 2 }; f()`, with generic `id` above | 42 | 42 |
| Borrowed block result | `let x := Box(Box(E::A(42))); match { x.borrow() } { E::A(n) => n, _ => 0 }` | TE017 | TE017 |

The block-result rejection remains an existing boundary. The analysis
regressions also check that replacing a box while its aggregate payload is
borrowed produces BE005. The guide test suite passed 403 tests. Source and
standalone Core Wasm guide runs both returned `Ok(i32(42))`.
