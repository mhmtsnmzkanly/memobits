# Memobits idea notebook

Collected on 2026-12-06 from the available Memobits design discussions and
reconciled with main at `98e930665075914c446cf4a1e4117ab5c0e54710`.

**Non-normative.** This directory is a place to retain ideas, alternatives,
questions and proposed principles before a language decision is made. Its
presence is not implementation authorization, a roadmap commitment, or proof
that an idea was approved by the project owner. Examples illustrate possible
syntax; they are not runnable language examples unless explicitly identified
as current behavior. Do not compile them as fixtures or implement them
automatically.

## Reading order

| Document | Scope |
| --- | --- |
| [Language candidates](language-candidates.md) | Syntax, functions, loops, types, expressions and collections |
| [Allocation effects](allocation-effects.md) | Proposed function, module and scope policies for allocation |
| [Language philosophy](language-philosophy.md) | Proposed evaluation principles and library/compiler boundary |
| [Architecture and optimization ideas](architecture-optimization.md) | Research directions and trade-offs, distinct from implementation work |
| [Alternatives and objections](rejected-alternatives.md) | Ideas not selected, existing restrictions and reasons to avoid duplication |
| [Open design questions](design-questions.md) | Questions that must be answered before a candidate can be adopted |

## Authority and status

Read the [accepted decisions](../design/decisions.md),
[feature inventory](../design/feature-inventory.md),
[design-only language guide](../design/proposed-language-guide.mb),
[roadmap](../roadmap.md), [remaining work](../remaining-work.md) and
[current architecture](../architecture.md) first. These sources remain
authoritative for accepted rules and current behavior. The separate
[modernization proposal (PR #19)](https://github.com/mhmtsnmzkanly/memobits/pull/19)
contains agent execution work packages. This notebook neither replaces that
plan nor instructs an agent to execute it.

Use these labels:

- **Conversation candidate:** discussed, not adopted. Assistant-originated
  suggestions are explicitly labeled when known.
- **Existing open item:** already present in the feature inventory, retained
  here only to connect additional questions; follow the original ID.
- **Accepted, unshipped:** refer to the existing decision, not a new proposal.
- **Not selected:** an alternative lacked a demonstrated need or was not
  pursued; not necessarily a formal language rejection.
- **Existing restriction:** the authoritative documents exclude the behavior.
  Reopening it requires a new decision.
- **Research proposal:** an architectural or performance hypothesis to verify.

Identifiers beginning with IDEA-NOTE are local notebook references, not the
historical IDEA-* or LANG-* feature IDs. Keep the distinction between the
owner's decisions, assistant suggestions and observations. The source
discussion is not a complete transcript of every past Arman or Memobits
conversation; absence from this notebook is not proof that a topic was never
discussed.

## Promotion workflow

1. Add a candidate with motivation, status, current related behavior, example,
   alternatives, unresolved semantics and required evidence.
2. Compare it with existing features and rejected directions. Avoid new syntax
   if an existing construct already solves the same problem.
3. Research feasibility and costs, including ownership, allocation, traps,
   compilation, binary compatibility and platform behavior.
4. Obtain an explicit design decision before promoting a new language rule.
   Record that decision in the accepted decisions and feature inventory; only
   then create an implementation work package and executable tests.
5. Keep the notebook's historical entry and link the resulting decision. Mark
   abandoned candidates as not selected rather than deleting their rationale.

No production code, runtime, guide test count, language status or CI
configuration is changed by collecting these notes.
