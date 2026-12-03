---
name: feedback_qml_metatheory_priorities
description: "QML priorities — soundness+completeness non-negotiable; cut elimination/interpolation highly desirable but not dealbreakers; ⇑ in the object language, ⇓ allowed if it buys them"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 82584446-806a-4407-a2ac-aca5e14b84dd
  modified: 2026-11-21T19:20:08.635Z
---

User, 2026-11-16: soundness and completeness are not negotiable for any system (the cube already
has them via the Back-relation approach, so a redesign must not lose them). Cut elimination and
Craig interpolation are highly desirable but not dealbreakers if they cannot be had. `⇑` is in the
object language (replacing the planned `⟪back⟫`/`[back]`); `⇓` may be added too if it is what cut
or interpolation needs.

For interpolation the roadmap route is **proof-theoretic, via cut elimination** (`GKN`); semantic
arguments (products, bisimulations, inseparable pairs) are cheap sanity checks of what is
possible, not the plan.

User, 2026-11-21 (after the strong-4 Craig test, docs §12.59): **no world names (nominals, `@`,
`↓`) in the syntax**; worlds belong to the semantics.  So the hybrid repair of Craig is ruled out.
Craig failing is acceptable, above all in the strong forms ("effectively adding axioms, which I
would expect to break something").

User, 2026-12-03 (on the B proposal, stacked-core spec §5.17): no worlds or world names in the syntax
**even in contexts only**.  Acceptable: a tree next to the stack, with positions in it or the moves taken
(up a branch, down, over).

**Why:** completeness is the existing result and the floor; interpolation is a goal of the Opt
programme ([[project_qml_opt_end_state]]) but not at any price.

**How to apply:** never trade completeness for interpolation; when an interpolation route needs a
new operator, propose it rather than ruling it out; see [[feedback_qml_operators_over_relations]].
