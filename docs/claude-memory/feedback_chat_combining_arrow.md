---
name: feedback-chat-combining-arrow
description: "The combining vector arrow (U+20D7, as in k⃗) renders as a box in the user's VS Code chat panel; write lists as ks, xs instead in chat"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 82584446-806a-4407-a2ac-aca5e14b84dd
  modified: 2026-11-06T00:01:01.163Z
---

In chat replies, never use the combining arrow U+20D7 over a letter (`k⃗`, `x⃗`): the user's chat panel shows it as a box with a question mark. Write lists as plain plurals (`ks`, `qs`, `xs`) or "a list `k₁ … kₙ`". Other symbols (◇, □, ↦, ⊢, ∀, ∃, subscripts) render fine.

**Why:** reported 2026-11-06; the arrow is a separate combining character missing from the panel's font.
**How to apply:** chat text only; the docs files are fine as they are unless the user asks.
