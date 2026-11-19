---
name: feedback_qml_one_context_map
description: contexts stay functions; ONE fixed map to entry lists used wherever a list is needed; no new list-like encodings (marks, parity); nodes store contexts; clean-up phase after main work
metadata:
  type: feedback
---

Contexts keep the function design (`Ctx`: lookup) as the definition.  Where list structure is
needed (provenance: fresh names, enumeration, presentation), use **one fixed map** between
contexts and entry lists (an address, its type, a witness flag), not a new list form that
remembers slightly different information.  Network nodes should store their **context**, not a
list of types (`Ctx` already has `wit`).

**Why:** (user, 2026-11-19) list structure kept being superimposed on the function design
(CtxExpr presentations, flat `List VarType` languages, then position marks for witnesses), getting
"increasingly arcane"; a parity scheme reserving positions for witnesses was judged hacky.

**How to apply:** when a construction seems to need extra per-position data or a new list
encoding, look for the context-level form first (an entry kind is part of the context, not a mark
on a position).  The full clean-up (the map, "every well-formed finite context is presented", B's
network on contexts, no shapes/Ind/primitive relations) is the **clean-up phase after the main
work** (cube soundness+completeness, cut elimination, interpolation): docs/v12-roadmap.md "The
clean-up phase", docs §12.57.  Related: [[feedback_qml_structural_invariants]],
[[feedback_qml_principled_over_minimal]], [[feedback_qml_operators_over_relations]].
