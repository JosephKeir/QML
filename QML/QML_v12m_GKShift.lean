import QML.QML_v12m_GKSubst
import QML.QML_v12m_GViewSubst
import QML.QML_v12m_LiftT
import QML.QML_v12m_ShiftIter
import QML.QML_v12m_ShiftSubstW
import QML.QML_v12m_GK
import QML.QML_v12m_BodyAbs

/-!
# QML v12m — shifting GK derivations (weak 4)

Under 4 a modal rule's premise carries the 4-copies (`cp4`, `kp4`): formulas shifted one view
further in.  The cut reductions at them re-derive a conclusion inside a view, by shifting a whole
derivation (`GK.shiftD`) and applying the rule one level in.  This file has what that needs.

* `Ctx.Leveled Γ L`: every declared address of `Γ` lies `L r` level steps below its root `r`.
  Presented contexts are leveled (`Ctx.Presented.leveled`), which is what makes the shifted
  identity a coherent substitution (`Subst.coh_atShiftL`, `coh_atShift` for any leveling).
* ⭐`GK.shiftD`: a derivation over `Γ₁` shifted to `Γ₂` (`Ctx.Shifts 0 Γ₁ Γ₂`), height kept.
* `WFF.shift_mono`, `WFF.weight_shift` (now in `QML_v12m_ShiftIter`): shifting commutes with
  weakening and keeps the weight.
* `GK.shift_cp4`, `GK.shift_kp4`: shifting the copies gives the copies of the shifted formulas
  (`WFF.shift_shift_same`: two adjacent `keep`s, in either order).
-/

namespace V12M

variable [ModalSys] {σ : Signature}

/-- A presentation is leveled: its depth assignment (`CtxExpr.levelDepth`) at the declared
    addresses. -/
theorem CtxExpr.leveled (e : CtxExpr) (he : e.Fresh)
    (hU : ModalSys.upOn = false := by up_false_scope) : ∃ L, e.denote.Leveled L := by
  obtain ⟨d, hd, -⟩ := e.levelDepth he hU
  exact ⟨d, fun v T hlp hv => hd v T ((Ctx.ref_nonproj _ hlp).trans hv)⟩

/-- A presented context is leveled. -/
theorem Ctx.Presented.leveled (Γ : Ctx) [h : Γ.Presented]
    (hU : ModalSys.upOn = false := by up_false_scope) : ∃ L, Γ.Leveled L :=
  h.denote_eq ▸ h.expr.leveled h.fresh hU

/-! ## The shifted identity -/

namespace Subst

variable {Δ : Ctx}

/-- `coh_atShift` for any leveling: an address `L r` levels below its root is shifted at the
    level step just after the declared part. -/
theorem coh_atShiftL [ModalSys.TOpt] {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {Ψ : Subst σ Δ}
    (hΨ : Ok Γ' Ψ)
    {ι : VarSymb → VarSymb} (hc : Coh ι Γ' Ψ) {L : Root → ℕ} (hlv : Γ.Leveled L) :
    Coh (fun y => ι (y.shift (Step.levels y.path - L y.rt))) Γ (atShift Ψ) := by
  haveI : ModalSys.NoOpt := ⟨ModalSys.TOpt.noOpt C.hF⟩
  refine coh_of (ok_atShift C hΨ) fun v T hlp hv p _ => ?_
  change (Ψ.at (v.shift 0)).idxAlong p = _
  rw [hc _ _ (C v T ((Ctx.ref_nonproj Γ hlp).trans hv)) p
      (by up_free), VarSymb.ext_path, VarSymb.ext_rt,
    Step.levels_append, hlv v T hlp hv,
    show L v.rt + Step.levels p - L v.rt = 0 + Step.levels p by omega, VarSymb.shift_ext]

end Subst

/-! ## Shifting a derivation -/

namespace GK

/-- ⭐**Shifting a derivation** one level in, height kept: the shifted identity is a coherent
    substitution over a leveled context. -/
theorem shiftD [ModalSys.TOpt] {n : ℕ} {Γ₁ Γ₂ : Ctx} [Γ₁.NoSlots] [Γ₂.Presented]
    (C : Ctx.Shifts 0 Γ₁ Γ₂)
    {L : Root → ℕ} (hlv : Γ₁.Leveled L) {Δ Θ : List (WFF σ Γ₁ 0)} (p : GK σ n Γ₁ Δ Θ) :
    GK σ n Γ₂ (Δ.map (WFF.shift C Ctx.NoSlots.slots))
      (Θ.map (WFF.shift C Ctx.NoSlots.slots)) := by
  haveI : ModalSys.NoOpt := ⟨ModalSys.TOpt.noOpt C.hF⟩
  have hθ := Subst.ok_atShift C (Subst.ok_idRen (σ := σ) (Δ := Γ₂))
  have hc := Subst.coh_atShiftL C (Subst.ok_idRen (σ := σ) (Δ := Γ₂)) Subst.coh_idRen hlv
  have key : ∀ φ : WFF σ Γ₁ 0,
      WFF.subst _ _ hθ hc Ctx.NoSlots.slots Ctx.NoSlots.slots φ =
        WFF.shift C Ctx.NoSlots.slots φ := fun φ => by
    rw [← WFF.subst_shift C Ctx.NoSlots.slots Ctx.NoSlots.slots (Subst.idRen Γ₂) Subst.ok_idRen
      Subst.coh_idRen _ hθ hc Ctx.NoSlots.slots (Subst.preShift_atShift _ _) φ,
      WFF.subst_ren (Ctx.Le.refl Γ₂) _ _ _ _ _ (fun v _ _ => Subst.at_idRen v), WFF.mono_refl]
  have q := p.subst (Subst.atShift (Subst.idRen Γ₂)) hθ hc Ctx.NoSlots.slots
  rwa [List.map_congr_left fun φ _ => key φ, List.map_congr_left fun φ _ => key φ] at q

end GK

/-! ## The copies under shifting -/

theorem cp4_append {Γ : Ctx} [Γ.NoSlots] (Δ₁ Δ₂ : List (WFF σ Γ.boxIn 0)) :
    cp4 (Δ₁ ++ Δ₂) = cp4 Δ₁ ++ cp4 Δ₂ := by
  unfold cp4; split
  · exact List.map_append
  · rfl

theorem kp4_append {Γ : Ctx} [Γ.NoSlots] (L₁ L₂ : List (WFF σ Γ 0)) :
    kp4 (L₁ ++ L₂) = kp4 L₁ ++ kp4 L₂ := by
  unfold kp4; split
  · exact List.flatMap_append
  · split
    · exact List.flatMap_append
    · rfl

section Copies

variable {Γ : Ctx} [Γ.Presented] (hF : ModalSys.Four = true)

/-- Shifting a boxed hypothesis' copy is copying the shifted hypothesis. -/
theorem shift_cp4 (Δ₁ : List (WFF σ Γ.boxIn 0)) :
    (cp4 Δ₁).map (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots) =
      cp4 (Δ₁.map (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots)) := by
  unfold cp4
  rw [dif_pos hF, dif_pos hF, List.map_map, List.map_map]
  refine List.map_congr_left fun χ _ => ?_
  exact congrArg WFF.box (WFF.shift_shift_same (Ctx.shifts_boxIn_boxIn hF Γ)
    (Ctx.shifts_boxIn_boxIn hF Γ.boxIn) (Ctx.shifts_boxIn_boxIn hF Γ).boxIn _ _ χ).symm

theorem shift_keepDia (A : WFF σ Γ 0) :
    (WFF.keepDia hF A).map (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots) =
      (WFF.keepDia hF A).flatMap (WFF.keepDia hF) := by
  cases A
  case dia y hy θ =>
    simp only [WFF.keepDia, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact congrArg (fun φ => [φ]) (congrArg (WFF.dia _ _) (WFF.shift_shift_same
      (Ctx.shifts_diaIn_keep hF Γ y) (Ctx.shifts_diaIn_keep hF Γ.boxIn (.step y .keep))
      ((Ctx.shifts_boxIn_boxIn hF Γ).diaIn (.step y .keep)) _ _ θ).symm)
  all_goals rfl

/-- Shifting a conclusion's copy is copying the copy. -/
theorem shift_kp4 (L : List (WFF σ Γ 0)) :
    (kp4 L).map (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots) = kp4 (kp4 L) := by
  unfold kp4
  rw [dif_pos hF, dif_pos hF, List.map_flatMap, List.flatMap_assoc]
  exact List.flatMap_congr fun A _ => shift_keepDia hF A

/-- Shifting into the kept witness' view commutes with moving the `□` view into the `◇` view. -/
theorem shift_mono_diaIn (y : VarSymb) (χ : WFF σ Γ.boxIn 0) :
    WFF.shift (Ctx.shifts_diaIn_keep hF Γ y) Ctx.NoSlots.slots
        (WFF.mono (Ctx.le_boxIn_diaIn Γ y) χ) =
      WFF.mono (Ctx.le_boxIn_diaIn Γ.boxIn (.step y .keep))
        (WFF.shift (Ctx.shifts_boxIn_boxIn hF Γ) Ctx.NoSlots.slots χ) :=
  WFF.shift_mono _ _ _ _ _ _ χ

end Copies

end V12M
