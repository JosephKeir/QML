---
name: feedback-qml-eqh-at-dia
description: "QML: ≡ IS available at ◇-types with Opt on — it is eqH (heterogeneous), not eqRec (one annotation); check eqH before claiming an equality can't be stated"
metadata:
  node_type: memory
  type: feedback
  originSessionId: 855c7799-e9d7-4d72-8de9-f04e1c554942
  modified: 2026-12-02T10:05:05.103Z
---

With `Opt` on, `≡` at `◇A` is `eqH` (`QML_v12m_EqHDef`): heterogeneous, so it relates two possible
objects with different witnesses (present together, `≡` contents, along every arrow).  Leibniz
for it: `EqRelH` / `SubE.EqH` (`QML_v12m_LeibnizHRel`), through `⇑` (`QML_v12m_LeibnizUp`).
`eqRec` is the older one-annotation equality and only compares terms with the same witness.

**Why:** on 2026-12-02 I told the user that edge commitments "cannot be equalities at ◇-types",
having checked only `eqRec`, and redesigned around pull-back maps.  The user corrected me (§12.102).

**How to apply:** before concluding that something can't be equated, check `eqH`/`witEq`
(witnesses: `witEq`), not `eqRec`.  Related: [[project-qml-current-position]].
