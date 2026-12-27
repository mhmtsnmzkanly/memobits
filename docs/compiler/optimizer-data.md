# Collection and text query reuse

These opt-in typed IR rules target repeated observations in a single
basic block. The baseline is `4ceb8b0e`. They introduce no source feature,
runtime import or ABI change.

| Rule | Eligible consecutive queries | Example expression |
| --- | --- | --- |
| Collections | Same List length or same List capacity through matching shared borrows, plus direct repeated List length | `xs.len() + xs.len()` |
| Buffers | Same byte length, or two identical prefix or suffix scans with matching shared borrows of both Strings | `text.starts_with(key) == text.starts_with(key)` |

Use named owners for these probes. A fresh literal can introduce a new
temporary and cleanup. Direct length reads must use the same IR source.
For borrowed queries each operand must read the corresponding fresh shared
loan and the two groups must borrow the same sources in the same order.
The first read remains in place. The second result keeps its SSA identifier,
type and instruction span and copies the first primitive result. All borrow
instructions remain. Any intervening operation outside the matched groups
breaks the pattern, including mutation, host calls and cleanup.

A repeated scan can avoid traversing the same bytes twice. Descriptor reads
can be cheap already, so compare emitted size and execution before selecting
a rule. No owned buffers are removed or combined. Allocation refusal,
checked indexing, UTF-8 validation, slicing and optional search results
remain outside these rewrites.
