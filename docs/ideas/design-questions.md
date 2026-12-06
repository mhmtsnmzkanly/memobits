# Open design questions

Status: research queue, not an implementation backlog. Resolve each question
with a concrete use case, alternatives, compatibility and test implications,
then request a decision. Do not infer approval from its presence here.

| ID | Question | Related notes |
| --- | --- | --- |
| IDEA-NOTE-Q01 | Does function/module/block no-allocation mean no potential guest allocation, no actual allocation for a particular execution, no memory growth, or also no host allocation? | [Allocation effects](allocation-effects.md) |
| IDEA-NOTE-Q02 | How are effects propagated through generic specialization, interface/indirect calls, recursion, closures and external packages? | Allocation effects / intrinsic contracts |
| IDEA-NOTE-Q03 | Can core use safe source implementations with identical ownership, trap and performance behavior? Which operations must stay intrinsic? | [Architecture ideas](architecture-optimization.md) |
| IDEA-NOTE-Q04 | How are trusted library declarations versioned and loaded without allowing reserved-name or intrinsic spoofing? Is a platform/std facade needed? | [Philosophy](language-philosophy.md) |
| IDEA-NOTE-Q05 | What syntax and evaluation order should named/default arguments use? How does it interact with ownership and function values? | [Language candidates](language-candidates.md), L01–L03 |
| IDEA-NOTE-Q06 | Which loop exits trigger after/defer; what happens with nested labels, cleanup, return and trap? `loop until` was not adopted and the guarded loop is accepted as `loop if` (2026-12-07); `after`, labels and `defer` remain open. | L06–L10 |
| IDEA-NOTE-Q07 | Do ranges become values? Define step/reverse semantics, endpoint overflow and immutable bounds. | L09 |
| IDEA-NOTE-Q08 | Are refinements useful beyond validated nominal wrappers? When and how is a predicate checked? **Closed 2026-12-07: L11 not adopted; use validated wrappers.** | L11 |
| IDEA-NOTE-Q09 | Should property access be explicit method calls or syntax, and how are compound writes validated? **Closed 2026-12-07: L12 not adopted; use explicit methods.** | L12 |
| IDEA-NOTE-Q10 | Does optional coalescing/propagation consume, copy or borrow; how are nested options and cleanup handled? | L14–L15 |
| IDEA-NOTE-Q11 | Do spread/comprehensions produce fixed arrays or heap Lists? How are length, element effects and evaluation order proven? | L17–L18 |
| IDEA-NOTE-Q12 | Are borrow/share blocks syntax sugar or a new lifetime rule? | L20 |
| IDEA-NOTE-Q13 | Which collection/iteration interfaces are required by real examples, and what invalidates references? | L21–L23 |
| IDEA-NOTE-Q14 | Which optimizer transformations preserve checked failure, fuel/stack/heap limits and source diagnostics? Which differences require an explicit policy? | A04–A05 |
| IDEA-NOTE-Q15 | Which ABI shape operations are identical across adapters and engines, and which need distinct policies? | A02 |
| IDEA-NOTE-Q16 | Which host capability does a concrete application require next, and how will it be granted and sandboxed? | L25 / current Stage 5 |
| IDEA-NOTE-Q17 | Which features are genuinely needed for package distribution and LSP tooling? | L24–L26 |
| IDEA-NOTE-Q18 | What is the minimum syntax surface that meets actual user needs without introducing duplicates of enums, if, methods or explicit ownership operations? | [Alternatives](rejected-alternatives.md) |

## Suggested review sequence

Start with semantics and invariants; consider existing constructs, safe library
implementations and syntax sugar before new compiler features. For architecture
questions gather evidence from the modernization audit first. For externally
visible language choices obtain explicit approval, then update the accepted
decisions and inventory. Keep candidates postponed when no motivating
application or sufficient proof exists.

When reviewing an individual question, record: question ID, concrete example,
current behavior, options, trade-offs, chosen policy or deferral, evidence,
affected tests and link to the resulting accepted decision. Leave the status
open when no choice has been made.
