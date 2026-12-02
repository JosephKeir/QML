import QML.QML_v12m_OBEdge
import QML.QML_v12m_OBNet

/-!
# QML v12m — an edge's translation, with the home kept

D-b′ piece 2 (docs §12.101 3).  OB's edges translate the parent's `□` view into the child's
language by the item map and the witness map (`eSW`); into a flat child that drops every `⇑`
(`OBTransferW` is stated for up-local formulas only).  Into the edge's language
(`Ctx.withHome`, the child with the parent as home) the same substitution keeps the home: its
homes are the identity's, which fit since the committed part of the parent is included in the
parent (⭐`homesFit_eSW_withHome`).  So ⭐`edgeTr` translates **every** formula of the committed
part's `□` view, `⇑`s included, and on up-local formulas it is OB's translation weakened
(⭐`edgeTr_upLocal`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-- ⭐**The edge's homes fit**: the identity of the parent, restricted to the committed part. -/
theorem homesFit_eSW_withHome {Γs Γt H : Ctx} (hle : Γs.Le H) (g : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) : Subst.HomesFit Γs.boxIn (eSW σ (Γt.withHome H) g fw) := fun hU =>
  Subst.homesFitC_id_incl Γs (Ctx.HomeIncl.some_iff.mpr ⟨hle.ty, hle.wit, hle.home hU⟩)

/-- The edge's substitution fits the committed part's view with the whole parent as home. -/
theorem ok_edge {Γs Γt H : Ctx} [Γs.Flat] (hΓt : Γt.home = none) {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk Γs.boxIn Γt g) (hw : WitOkE Γs Γt fw) :
    Subst.Ok (Γs.boxIn.withHome H) (eSW σ (Γt.withHome H) g fw) :=
  have h := ok_eSW (hg.le (Ctx.le_withHome hΓt H)) (witOkE_le hw (Ctx.le_withHome hΓt H))
  ⟨h.ty, h.wit⟩

/-- ⭐**It coheres there, the home kept**: source and target share the parent as home. -/
theorem coh_edge {Γs Γt H : Ctx} [Γs.Flat] (hle : Γs.Le H) (hΓt : Γt.home = none)
    {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (hg : EntOk Γs.boxIn Γt g)
    (hw : WitOkE Γs Γt fw) :
    Subst.Coh (eIdxW g fw) (Γs.boxIn.withHome H) (eSW σ (Γt.withHome H) g fw) :=
  { toCohL := Ctx.cohL_withHome (coh_eSW (hg.le (Ctx.le_withHome hΓt H))
      (witOkE_le hw (Ctx.le_withHome hΓt H)) (homesFit_eSW_withHome hle g fw)).toCohL
    home := Subst.homesFit_id rfl fun _ => HEq.rfl }

/-- ⭐**The edge's translation** (docs §12.101 3): a formula of the committed part's `□` view, with
    the whole parent as home, read at the edge: items by the item map, witnesses by the witness
    map, the home kept. -/
noncomputable def edgeTr {Γs Γt H : Ctx} [Γs.Flat] [Γt.NoSlots] [H.NoSlots] (hle : Γs.Le H)
    (hΓt : Γt.home = none) {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    (hg : EntOk Γs.boxIn Γt g) (hw : WitOkE Γs Γt fw) (χ : WFF σ (Γs.boxIn.withHome H) 0) :
    WFF σ (Γt.withHome H) 0 :=
  WFF.subst (eIdxW g fw) (eSW σ (Γt.withHome H) g fw) (ok_edge hΓt hg hw)
    (coh_edge hle hΓt hg hw) Ctx.NoSlots.slots Ctx.NoSlots.slots χ

/-- ⭐**On up-local formulas the edge's translation is OB's, weakened into the edge.** -/
theorem edgeTr_upLocal {Γs Γt H : Ctx} [Γs.Flat] [Γt.NoSlots] [H.NoSlots] (hle : Γs.Le H)
    (hΓt : Γt.home = none) {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
    (hg : EntOk Γs.boxIn Γt g) (hw : WitOkE Γs Γt fw) (χ : WFF σ Γs.boxIn 0)
    (hχ : χ.upReach = 0) :
    edgeTr hle hΓt hg hw (WFF.mono (Ctx.le_boxIn_withHome hle) χ) =
      WFF.mono (Ctx.le_withHome hΓt H)
        (WFF.subst (eIdxW g fw) (eSW σ Γt g fw) (ok_eSW hg hw)
          (coh_eSW hg hw (Subst.homesFit_of_target_none hΓt)) Ctx.NoSlots.slots
          Ctx.NoSlots.slots χ) := by
  unfold edgeTr
  rw [WFF.subst_mono _ _ _ _ Ctx.NoSlots.slots, WFF.mono_subst]
  exact WFF.subst_congrK _ _ _ _ _ _ _ _ (sim_eSW_mono (Ctx.le_withHome hΓt H) hg).symm 0 χ
    (le_of_eq hχ) fun _ => trivial

end OBArrow

end V12M
