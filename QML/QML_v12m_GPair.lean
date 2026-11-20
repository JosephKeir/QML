import QML.QML_v12m_GChild
import QML.QML_v12m_BFlat

/-!
# QML v12m — the growing tree's child edge as a pair

`gpair`: the child edge and its pull-back (`sim_gchild_pull`), a `Pair` for the `□` view and for
a `◇_x` view alike, for both canonical models on the growing tree (`GFlat`, `OGFlat`).  Under 4 a
`□` view also shows kept items, which is why B's own pair (`pairBox`, 4 off) does not serve.
-/

namespace V12M

-- `NoArrowWit` is a scope assumption (the growing tree's views carry no arrow witnesses, docs
-- §12.56), asked of every declaration
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## The child edge as a pair -/

/-- ⭐**The child edge, as a pair**: the child's map, and its pull-back. -/
noncomputable def gpair (hF : ModalSys.Four = true) (l : List Entry) (k : Option VarSymb)
    (X : VarType) (hk : KContent (ctxOfE l) k X) :
    Pair σ ((ctxOfE l).kView k) (ctxOfE (childE l k X)) where
  ι := eIdx (ofRen (gchildMap l k))
  ι' := gpullIdx l k X
  ι₃ := id
  θ := eS σ (ctxOfE (childE l k X)) (ofRen (gchildMap l k))
  θ' := gpullS hF σ l k X hk
  θ₃ := Subst.idS σ ((ctxOfE l).kView k)
  hθ := ok_eS_kView (entOk_ofRen (itemOk_gchild hF l hk)) hk.kind
  hc := coh_eS_kView (entOk_ofRen (itemOk_gchild hF l hk)) hk.kind
  hθ' := ok_gpullS hF l k X hk
  hc' := coh_gpullS hF l k X hk
  hθ₃ := Subst.ok_idS
  hc₃ := Subst.coh_idS
  sim := sim_gchild_pull hF l hk
  simId := ⟨fun _ _ _ => .refl _, fun _ _ _ _ => by wit_refl⟩

end GArrow

end V12M
