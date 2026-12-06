# Language candidates — non-normative discussion notes

Every syntax sketch in this file is hypothetical unless stated otherwise.
Consult the [feature inventory](../language/feature-inventory.md) for existing
status and the [accepted decisions](../language/decisions.md) for binding rules.
See [design questions](design-questions.md) for shared decision gates.

## Decision status (2026-12-07)

| Decision | IDs |
| --- | --- |
| Accepted | L06 guard part (`loop if`, LANG-09); L14 postfix `?` only as `try ... else` sugar (LANG-14); L22 `remove`/`insert` (COL-08) |
| Not adopted (see [alternatives](rejected-alternatives.md)) | L04, L05, L07, L10, L11, L12 |
| Deferred, no decision | L01, L02, L03 implementation, L06 `after`, L08, L09, L15, L17, L18, L20, L21 (after LANG-10), rest of L22, L23 to L26 |
| Not selected | L13 type unions |

The sections below keep the original discussion for context.

## 1. Functions and declarations

| ID | Status / provenance | Candidate and motivation |
| --- | --- | --- |
| IDEA-NOTE-L01 | Existing open item, LANG-08 | Named parameters/arguments: make multi-argument calls easier to read. |
| IDEA-NOTE-L02 | Existing open item, LANG-08 | Default parameters: omit arguments with a defined default. |
| IDEA-NOTE-L03 | Accepted, unshipped, LANG-06 | Function-result `defaults`: use a fallback only for ordinary valueless completion or bare return. |
| IDEA-NOTE-L04 | Existing open item, IDEA-04 | Grouped bindings/constant declarations: reduce repetitive syntax. |
| IDEA-NOTE-L05 | Conversation candidate, assistant suggestion | Multiple assignment / destructuring assignment: concise exchanges and updates. |

Illustrative, not accepted syntax:

```memobits
fn configure(width: u32, height: u32 = 480) {
    // ...
}
configure(width: 640, height: 360);

let a := 1, b := 2;
a, b = b, a;
```

Named/default arguments need label matching, positional mixing, duplicate
handling, visibility of earlier parameters, evaluation order and ownership
transfer rules. Consider written-order argument evaluation and whether defaults
are evaluated in the caller or callee; no choice is made here. Distinguish
parameter defaults from LANG-06's already accepted lazy result fallback.
Grouped bindings need rules for initializer order, per-binding mutability,
scope and errors. Multi-assignment must not silently copy an owner, must
define whether all RHS values precede writes, and must reject unsafe aliasing
or overlapping places. Existing `swap` and `replace` should be considered
before adding assignment sugar.

## 2. Control flow and ranges

| ID | Status | Candidate |
| --- | --- | --- |
| IDEA-NOTE-L06 | Existing open item, IDEA-08 | Guarded loop: **accepted 2026-12-07 as `loop if cond { ... }` (LANG-09)**. The one-time `after` block (`loop when ... do ...` spelling) stays open |
| IDEA-NOTE-L07 | Conversation candidate, assistant suggestion | `loop until`, complementary guard syntax. **Not adopted 2026-12-07**: duplicates L06 (`loop if !done`) |
| IDEA-NOTE-L08 | Conversation candidate, assistant suggestion | Labelled loops and targeted break/continue |
| IDEA-NOTE-L09 | Existing open area, LANG-05 / NUM-06 | Stepped/reversed loops and first-class range values |
| IDEA-NOTE-L10 | Conversation candidate, assistant suggestion | Scope-exit `defer` blocks |

```memobits
outer: loop {
    loop {
        break outer;
    }
}

// Accepted 2026-12-07 (LANG-09, not yet implemented); `loop until` was not adopted:
loop if !finished {
    // ...
}

defer {
    resource.close();
}
```

Questions: guard evaluation time, once-only range bounds, zero/negative steps,
integer overflow at endpoints, termination of inclusive maximum ranges,
label scope, and which exit classes execute after/defer. Distinguish natural
completion, break, continue, return, trap and divergence. Existing traps
discard an instance; neither defer nor after is implicitly trap unwinding.
Specify cleanup order with owned locals and nested scopes, conflicts with
outstanding loans, and error reporting. There is no `while` keyword;
conditional loops use `loop if` (LANG-09).

## 3. Types, properties and initialization

### IDEA-NOTE-L11 — Refinement types (conversation candidate, assistant suggestion)

```memobits
type Health = u32 where 0..=100;
```

Motivation: express invariants in a type rather than repeating runtime checks.
The existing where syntax specifies generic/interface bounds, not arbitrary
value predicates. Alternatives: a nominal wrapper with a validated
constructor, or a fallible conversion. Decide static proof vs checked
construction, predicate purity, assignment and conversion behavior, failure
as Option/Result/trap, arithmetic result types, generic substitution,
serialization/ABI and mutation through share. Do not silently clamp a value
or introduce a new implicit conversion. Test both valid and invalid boundary
values and attempts to bypass invariants.

### IDEA-NOTE-L12 — Property/accessor system (existing open item, IDEA-06)

Historical Get/Set validation, constructor helpers, field defaults, raw
access and multiple stored values remain proposals. An automatic clamp is
one example, not the semantics of an ordinary field. Evaluate explicit
methods and validated wrappers before implicit getters/setters. Specify
privacy, initialization order, whether a getter runs once, compound
assignment, failure and ownership through projected places. No raw bypass
that breaks an invariant.

### IDEA-NOTE-L13 — Type unions (not selected)

The assistant raised a possible `type Value = i32 | f64 | string` form.
The discussion identified overlap with existing tagged enums; no request
to adopt it was made. See [alternatives](rejected-alternatives.md).
Do not add it as an implementation item.

## 4. Expressions and collection construction

| ID | Status | Candidate |
| --- | --- | --- |
| IDEA-NOTE-L14 | Existing open item, NUM-06 | Optional coalescing `??` and postfix propagation candidates |
| IDEA-NOTE-L15 | Conversation candidate, assistant suggestion | Optional member access `?.` or a comparable form |
| IDEA-NOTE-L16 | Existing open item, NUM-06 | Exponentiation `**`; compare shipped integer pow method |
| IDEA-NOTE-L17 | Conversation candidate, assistant suggestion | Spread in array/collection/aggregate construction |
| IDEA-NOTE-L18 | Conversation candidate, assistant suggestion | Collection comprehension |
| IDEA-NOTE-L19 | Existing open extension, STR-06; related assistant suggestions | Interpolation expressions and template-like literals beyond current placeholders |

```memobits
let squares := [x * x for x in 0..10];
let merged := [...left, ...right];
let value := maybe ?? fallback;
```

Coalescing requires lazy RHS evaluation and explicit ownership rules for
consuming or borrowing an Option. Propagation must specify the enclosing
function's return type and cleanup; it is not trap recovery. Optional member
access needs rules for borrowing an owner and flattening nested options.
Exponentiation needs precedence, association, integer width and overflow,
float behavior and a clear advantage over pow. Spread/comprehension must
define source type, evaluation order, compile-time fixed length versus List
allocation, element move/copy/lend and behavior on early failure. Existing
array/loop syntax is the baseline, not a promise of collection comprehensions.
Interpolation proposals preserve valid UTF-8, exact formatting and existing
non-consumption guarantees.

## 5. Explicit borrowing scopes

### IDEA-NOTE-L20 — Borrow/share blocks (conversation candidate, assistant suggestion)

A scoped spelling might make access mode and its extent clearer:
```memobits
borrow owner as view {
    // read view
}
share owner as editable {
    // mutate editable
}
```

Neither spelling nor new loan behavior is approved. Existing borrow/share
expressions, lexical lifetimes, reborrows and provenance remain authoritative.
Decide whether a block only desugars to a current local loan or changes
lifetime inference. Prevent returned/local dangling views, overlapping
exclusive loans, escaping closures and owner moves while the loan is live.
No general reference-return or borrowed-field support follows from this idea.

## 6. Libraries, collections and tools

These are candidate capabilities rather than grammar commitments.

- IDEA-NOTE-L21 (conversation candidates): Map, Set, Queue; establish key
  equality/hashing, order guarantees, growth, failure and element ownership.
  Prefer safe library implementations after necessary foundations exist.
- IDEA-NOTE-L22 (existing open, COL-04/06): borrowed get, mutable lookup,
  removal, reserve/shrink, slices, consuming iteration and general iteration
  helpers/protocols. Preserve current copied primitive get and growth
  invalidation; do not silently replace its result with a loan.
- IDEA-NOTE-L23 (existing open, COL-07): byte views, cursors, endian-aware
  reads/writes, typed binary views. Not a revival of the removed Bytes type.
- IDEA-NOTE-L24 (existing open, PKG-02): module re-export. Specify identity,
  visibility, activation of extensions and package namespace effects.
- IDEA-NOTE-L25 (conversation candidates): JSON, browser/JavaScript host
  integration, richer file/network/time APIs, remote package distribution.
  These need concrete consumers, host capability and security contracts;
  file access is currently deferred and remote distribution is not approved.
- IDEA-NOTE-L26 (existing open, TOOL-03 and LSP design): rename, formatting,
  references and semantic tokens; preserve multi-root and unsaved-document
  behavior. These are tooling, not new language syntax.
