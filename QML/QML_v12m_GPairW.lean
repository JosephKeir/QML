import QML.QML_v12m_GChildWit
import QML.QML_v12m_BFlat

/-!
# QML v12m — the growing tree's `□`-child edge as a pair, with witnesses

`gpair`'s sibling along `eSW` (docs §12.57, step 5, piece 3): a flat language's `□` view and a
`□`-child's language, by the child's map with its witnesses at the witness block (`birthWit`) and
the pull-back with witnesses (`gpullSW`, `sim_gchild_pullW`, step 3 (B)).  For any flags.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

/-- ⭐**The `□`-child edge, as a pair**, with witnesses: the child's map along `eSW`, and its
    pull-back. -/
noncomputable def gpairW (hF : ModalSys.Four = true) (l : List Entry) (X : VarType) :
    Pair σ (ctxOfE l).boxIn (ctxOfE (childE l none X)) where
  ι := eIdxW (ofRen (gchildMap l none)) (birthWit l)
  ι' := gpullIdxW l X
  ι₃ := id
  θ := eSW σ (ctxOfE (childE l none X)) (ofRen (gchildMap l none)) (birthWit l)
  θ' := gpullSW hF σ l X
  θ₃ := Subst.idS σ (ctxOfE l).boxIn
  hθ := ok_eSW (entOk_ofRen (itemOk_gchild hF l (kContent_none _ X))) (witOkE_birth l X)
  hc := coh_eSW (entOk_ofRen (itemOk_gchild hF l (kContent_none _ X))) (witOkE_birth l X)
  hθ' := ok_gpullSW hF l X
  hc' := coh_gpullSW hF l X
  hθ₃ := Subst.ok_idS
  hc₃ := Subst.coh_idS
  sim := sim_gchild_pullW hF l X
  simId := ⟨fun _ _ _ => .refl _, fun _ _ _ _ => .refl _⟩

end GArrow

end V12M
