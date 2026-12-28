---
name: feedback_qml_cut_elim_principles
description: QML: a proof principle that breaks cut elimination is the wrong principle (naming set aside for this reason, 2026-12-06)
metadata:
  type: feedback
---

A principle added to the QML calculus (e.g. to get Craig) must allow cut elimination; if it does not, it is
the wrong principle, not a cost to accept.  Naming (`◇∃zΦ ⊢ ∃x:◇A(◇_x⊤ ∧ □_x Φ(x.dia))`) was set aside
for this reason: it makes new extents no term describes, so cuts on its principal formula cannot be reduced
(analysed at the child and as singleton+merge; the user disliked the labelled-style merge rule).

**Why:** user, 2026-12-06: "If naming doesn't allow for cut elimination then it also seems like the wrong principle".

**How to apply:** before proposing a new rule/axiom for a metatheorem, check its cut case on paper (principal formula
compound? new extents?); prefer analytic rules over semantic workarounds.  Related: [[feedback_qml_metatheory_priorities]],
[[feedback_qml_no_new_extents]], [[feedback_qml_formers_match_operators]].
