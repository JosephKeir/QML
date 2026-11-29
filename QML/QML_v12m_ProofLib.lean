import QML.QML_v12m_Proof
import QML.QML_v12m_ProofSubst
import QML.QML_v12m_ProofAdmissible
import QML.QML_v12m_UpDerived
import QML.QML_v12m_Eq
import QML.QML_v12m_LeibnizProof
import QML.QML_v12m_RetDerived

/-!
# QML v12m — the proof library

The modules imported for writing object-language proofs: the rules (`Proof`), substitution and
weakening (`ProofSubst`), the admissible and derived rules (`ProofAdmissible`, `UpDerived`, `Eq`,
`LeibnizProof`, `RetDerived`).

Its import closure is **computable and free of `Classical.choice`** (user, 2026-11-29):
`scripts/qbuild.py --strict` checks it (`scripts/choice_check.lean`).  Classical reasoning belongs
to the metatheory (completeness, Lindenbaum, canonical models) and the semantics, which this
module does not import.  Derived-rule families join it once their imports are clean
(`docs/v12-cleanup.md`, "The syntax computable").
-/
