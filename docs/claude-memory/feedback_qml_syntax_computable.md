---
name: feedback-qml-syntax-computable
description: Files imported for writing object-language proofs must be computable and free of Classical.choice; classical is fine in metatheory and semantics
metadata:
  node_type: memory
  type: feedback
  originSessionId: 855c7799-e9d7-4d72-8de9-f04e1c554942
  modified: 2026-11-29T17:15:06.585Z
---

The files that are imported for actually writing object-language proofs (contexts, terms, formulas, substitution, the `Proof` rules and the derived/admissible rules people use in derivations) must have no `noncomputable` parts and must not depend on `Classical.choice`. Classical reasoning is permitted in metatheory (completeness, Lindenbaum, canonical models, networks of MCSs) and in semantics (models, satisfaction).

**Why:** user, 2026-11-29, rejecting a classical "junk" check in `WFF.subst` for step 4-0: "I don't like noncomputable stuff in the syntax (it's fine in the semantics)"; then "if it's metatheory, or if it's semantics, then I would permit classical reasoning. If it is used in the files that are imported for actually writing object language proofs, then I would not like it to be there."

**How to apply:** the test is the import closure of the proof-writing modules, not a list of file names. Never make syntactic operations decide undecidable context properties classically; carry such conditions structurally or as arguments. Watch for incidental choice: Mathlib `simp` lemmas (order lemmas), `Exists.choose` on Props, and `cases` on cyclic address equations (acyclicity proof via `simp`; use `injection` first). Related: [[feedback-qml-structural-invariants]], [[feedback-qml-one-context-map]].
