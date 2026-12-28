---
name: project-qml-opt-end-state
description: "QML end state (decided 2026-11-17): uniform formula formers in every system (□, ◇_x, ◇⁰, ⇑, quantifiers, ≡); each axiom adds only the address steps/witness kinds for its arrows; the Opt flag dissolves"
metadata:
  node_type: memory
  type: project
  originSessionId: 82584446-806a-4407-a2ac-aca5e14b84dd
  modified: 2026-11-27T20:42:27.197Z
---

**Decided (user, 2026-11-17), replacing the 2026-11-10 "Opt a semi-independent flag" target:**
the formula formers are the same in every system — `□`, `◇_x`, `◇⁰` (arrow witness view), `⇑`,
the quantifiers, and `≡` (derived from `◇⁰`). Each axiom contributes the address steps and witness
kinds for the arrows its frame law provides, plus its rules: T `.here`/`.at` and the identity kind
`◇⁰ᵀ`; 4 `.keep`; B `.back h` and back witnesses (`⇑`'s back entries); 5 side steps. Relations
(`Here`, `Back`, links, `Ind`) and shapes go. Recorded in docs §12.54.

**Why:** `◇⁰` is K-valid and gives equality of possible objects (≡ at ◇-types), a gap in every
system, not T's; the identity *kind* is what is T's. `⇑` reads the world a view was entered from,
present in every frame; only its back entries need B, and without B it is eliminable (one
elimination theorem covers every B-free system). Step sets already vary by system (§12.39: level
steps = generators of the arrows), so that is the motivated place for variation.

**How to apply:**
* The `Opt` flag disappears in the end state; Opt-off results stand as results about the
  `◇⁰`-free fragment (same frames).
* Every system's finished state includes `◇⁰`: K4/KD4 completeness with `◇⁰` is required, not
  optional.
* `⇑` arrives with B's infrastructure; B-free systems get it via the elimination theorem.
* `[sib]` is `⇑□` (not a former); `⇓` not needed.
* Interpolation is still the goal everywhere; shapes deleted.
* (User, 2026-11-29) Two end states: the historical FIRST end state (whole cube sound+complete
  with relations/predicates, `Opt` off) stays as it is; the TARGET end state has no "`Opt` free"
  cases. So scopes like `ModalSys.NoBO` ("B off, Opt free") are staging only (docs/v12-cleanup.md).

See [[project_qml_current_position]], [[feedback_qml_operators_over_relations]],
[[feedback_qml_principled_over_minimal]].
