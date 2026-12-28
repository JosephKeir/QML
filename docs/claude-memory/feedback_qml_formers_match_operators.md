---
name: feedback_qml_formers_match_operators
description: QML language extensions must pair a modal operator with a type former (variables parallel to formulas); walk-bookkeeping-only formers like ⟲ rejected
metadata:
  node_type: memory
  type: feedback
  originSessionId: 855c7799-e9d7-4d72-8de9-f04e1c554942
  modified: 2026-12-05T17:39:45.085Z
---

Every formula former should be a modal operator belonging to an axiom, with a matching
type/binder former for variables (□φ/□A, ◇_x/◇A, ⇑φ/⇑A). The user's map: B ↔ ⇑, T ↔ ◇⁰ᵀ (objects
via `x.here`, no type needed), 4 expressible (`keep`). "One of the original ideas motivating this
whole system was to treat variables in a context in parallel to formulas."

**Why:** the user rejected ⟲ (2026-12-05): it changes only the walk and has no modal operator of
its own, so it "looks strange". ⇑ on types was the user's own suggestion from the same principle.

**How to apply:** when a proof method needs more expressive power, look first for the missing half
of an operator/type pair; flag formers that only manipulate contexts/walks as out of scheme. Related:
[[project_qml_opt_end_state]], [[feedback_qml_operators_over_relations]],
[[feedback_qml_metatheory_priorities]].

**Update 2026-12-06:** the user reopened this: ⇑ only *erases* a step and is sound in every system, so it is not B's operator; B's is moving back down an edge while keeping the walk, 5's is the direct side route (4's jump is already □). So walk-keeping MOVES are in scheme when each is an axiom's frame move; pure bookkeeping (and named returns to arbitrary worlds) still is not.

**Update 2026-12-06 (later):** the user accepted □ₖ with NO route gate: reading an earlier walk world's successors while remembering the current world is memory, not travel, so it needs no frame edge. The walk is the formula's memory; formers may act at any world on it (□ₖ, ◇⁰ at walk nodes, ⇑ⁱ binders), never at unvisited specific worlds.
