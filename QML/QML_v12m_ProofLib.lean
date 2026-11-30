import QML.QML_v12m_Proof
import QML.QML_v12m_ProofSubst
import QML.QML_v12m_ProofAdmissible
import QML.QML_v12m_UpDerived
import QML.QML_v12m_Eq
import QML.QML_v12m_LeibnizProof
import QML.QML_v12m_RetDerived
import QML.QML_v12m_StrongD
import QML.QML_v12m_AbsRules
import QML.QML_v12m_LoopHat
import QML.QML_v12m_BPack
import QML.QML_v12m_RouteDerived
import QML.QML_v12m_LiftB
import QML.QML_v12m_RetGPack
import QML.QML_v12m_RetLift
import QML.QML_v12m_RetLiftN
import QML.QML_v12m_RetLiftW
import QML.QML_v12m_RetUnlift
import QML.QML_v12m_RetUnliftC

/-!
# QML v12m — the proof library

The modules imported for writing object-language proofs: the rules (`Proof`), substitution and
weakening (`ProofSubst`), the admissible and derived rules (`ProofAdmissible`, `UpDerived`, `Eq`,
`LeibnizProof`, `RetDerived`), strong D's schema (`StrongD`), strong T's realisation rules
(`AbsRules`), U with objects (`LoopHat`), B's bodies and packings (`BAbs`, `BPack`), and strong
B's returning possibility: its K-laws, forgetting a witness and naming the route (`RetK`,
`RetKX`, `RetKD`, `RetKXD`, `RetForget`, `RouteDerived`, over `BRetSyntax`), 4's lifts from 5
(`LiftT`, `LiftB`, over the `G*` view files and `GLoop`), closing a body over the `□` view's
tuple (`RetGPack`), and lifting and unlifting a returning possibility at every shape on S5
(`RetLift`, `RetLiftN`, `RetLiftW`, `RetUnlift`, `RetUnliftC`, over `GFuncTerm`).

Its import closure is **computable and free of `Classical.choice`** (user, 2026-11-29):
`scripts/qbuild.py --strict` checks it (`scripts/choice_check.lean`).  Classical reasoning belongs
to the metatheory (completeness, Lindenbaum, canonical models) and the semantics, which this
module does not import.  Derived-rule families join it once their imports are clean
(`docs/v12-cleanup.md`, "The syntax computable").
-/
