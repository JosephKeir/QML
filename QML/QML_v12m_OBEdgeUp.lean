import QML.QML_v12m_OBEdgeKT

/-!
# QML v12m — an edge's theory reads the parent back: `⇑`-agreement

D-b′ piece 5, second part (docs §12.103).  An edge's theory holds `⇑ψ°` (`WFF.homeUp`) exactly
when the parent holds `ψ`:
* forwards by U2 (`□⇑ψ°` at the parent) and the K transfer, through `homeSrc`, U2's `⇑ψ°` written
  at the edge's source (⭐`mono_homeSrc`: weakened into the parent's view it is U2's formula;
  ⭐`edgeTr_homeSrc`: translated along the edge it is `⇑ψ°` at the edge);
* backwards because `⇑` has one home (`up_K`, `up_bot`), so `⇑ψ°` and `⇑¬ψ°` clash.

⭐`EdgeType.homeUp_iff`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-- A formula and its negation prove `⊥`. -/
def Proof.negPairBot {Γ : Ctx} (a : WFF σ Γ 0) : Proof σ Γ [a, a.neg] .bot :=
  Proof.imp_elim (Proof.lookup (x := a.neg) (List.mem_cons_of_mem _ List.mem_cons_self))
    (Proof.lookup List.mem_cons_self)

section Home

variable {Γs H : Ctx} [Γs.Flat] [H.Presented] [H.Flat]

/-- U2's `⇑ψ°`, written at an edge's source (the committed part's view, the parent as home). -/
noncomputable def homeSrc (hU : ModalSys.upOn = true) (ψ : WFF σ H 0) :
    WFF σ (Γs.boxIn.withHome H) 0 :=
  .up hU rfl (WFF.subst VarSymb.upShift (Subst.shiftH (Γs.boxIn.withHome H).up)
    (Subst.ok_shiftH (Subst.ShiftFits.upFrom (Γs.boxIn.withHome H) H))
    (Subst.coh_shiftH (Subst.ShiftFits.upFrom (Γs.boxIn.withHome H) H) rfl) Ctx.NoSlots.slots
    (Ctx.slotsFrom_withHome_up hU) ψ)

/-- ⭐**Weakened into the parent's view it is U2's formula.** -/
theorem mono_homeSrc (hle : Γs.Le H) (hU : ModalSys.upOn = true) (ψ : WFF σ H 0) :
    WFF.mono (Ctx.boxIn_withHome_le hle) (homeSrc hU ψ) =
      .up hU rfl (WFF.subst VarSymb.upShift (Subst.homeShift H) Subst.ok_homeShift
        Subst.coh_homeShift Ctx.NoSlots.slots (Ctx.slotsFrom_boxIn_up hU) ψ) := by
  unfold homeSrc
  rw [WFF.mono]
  congr 1
  rw [WFF.mono_subst ((Ctx.boxIn_withHome_le hle).up hU) _ _ _ _ _ (Ctx.slotsFrom_boxIn_up hU)]
  exact WFF.subst_congr _ _ _ _ _ _ _ _
    (Subst.sim_of (θ := (Subst.shiftH (Γs.boxIn.withHome H).up).mono
      ((Ctx.boxIn_withHome_le hle).up hU)) (θ' := Subst.homeShift H)
      (fun _ _ _ _ => .refl _) (fun _ _ _ _ => .refl _)) ψ
    (Subst.SimHomes.mono_id (θ' := Subst.homeShift (σ := σ) H)
      ((Ctx.boxIn_withHome_le hle).up hU)
      (fun _ => by unfold Ctx.HomeRel; rw [Ctx.Flat.home]; trivial) (fun _ => rfl) (fun _ => rfl))

/-- ⭐**Translated along an edge it is `⇑ψ°` at the edge.** -/
theorem edgeTr_homeSrc {L : List Entry} (hle : Γs.Le H) {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk Γs.boxIn (ctxOfE L) g) (hw : WitOkE Γs (ctxOfE L) fw)
    (hU : ModalSys.upOn = true) (ψ : WFF σ H 0) :
    edgeTr hle (ctxOfE_home L) hg hw (homeSrc hU ψ) = WFF.homeUp hU ψ := by
  unfold edgeTr homeSrc WFF.homeUp
  rw [WFF.subst_up_of _ _ _ _ _ hU rfl _ (ModalSys.noT_of_upOn hU) (ModalSys.noFour_of_upOn hU)
    (SubstStack.topD_id_some H)]
  congr 1
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ
  refine Subst.sim_of (fun v T hlp hv => ?_) (fun _ y X hy => ?_)
  · obtain ⟨r, rfl⟩ := (inferInstance : H.Flat).ty v T hv
    change SubE.Sim T (.ren (VarSymb.root (.free r)).upShift)
      ((eSW σ ((ctxOfE L).withHome H) g fw).up (Γs.boxIn.withHome H) hU
        (ModalSys.noFour_of_upOn hU)
        ((Ctx.withHome_slotsFrom (Γ := ctxOfE L) (H := H)).fresh hU).self.upFresh
        (SubstLevel.id σ H)
        (VarSymb.root (.free r)).upShift)
    unfold Subst.up
    simp only [VarSymb.backOf_upShift, VarSymb.upUnshift_upShift]
    exact .refl _
  · obtain ⟨r, rfl⟩ := (inferInstance : H.Flat).wit y X hy
    change WitE.Sim X (.ren (VarSymb.root (.free r)).upShift)
      (((eSW σ ((ctxOfE L).withHome H) g fw).up (Γs.boxIn.withHome H) hU
        (ModalSys.noFour_of_upOn hU)
        ((Ctx.withHome_slotsFrom (Γ := ctxOfE L) (H := H)).fresh hU).self.upFresh
        (SubstLevel.id σ H)).wit
        (VarSymb.root (.free r)).upShift)
    unfold Subst.up
    simp only [VarSymb.backOf_upShift, VarSymb.upUnshift_upShift]
    rw [if_neg (by
      change ¬ (H (.step (.root (.free r)) .dia)).isSome = true
      rw [show H (.step (.root (.free r)) .dia) = none from
        Option.eq_none_iff_forall_ne_some.mpr fun T hT => by
          obtain ⟨_, h⟩ := (inferInstance : H.Flat).ty _ T hT
          cases h]
      decide)]
    exact .refl _

/-- ⭐**`⇑`-agreement** (§12.100 2): an edge's theory holds `⇑ψ°` exactly when the parent holds
    `ψ`. -/
theorem EdgeType.homeUp_iff [ModalSys.FourFalse] (hU : ModalSys.upOn = true) {L : List Entry}
    {c : ℕ} (hc : H.boxIn.RootFresh (.free c)) (hle : Γs.Le H) {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk Γs.boxIn (ctxOfE L) g) (hw : WitOkE Γs (ctxOfE L) fw)
    {pd : ℕ → Option (ℕ × VarType)} {pw : ℕ → Option VarSymb}
    (hR : Realises Γs H L c g fw pd pw) {C : WFF σ (kTgt H c L) 0} {Mx : Set (WFF σ H 0)}
    {Me : Set (WFF σ ((ctxOfE L).withHome H) 0)} (hMx : Theory.IsMCS Mx)
    (hE : EdgeType hc (hR.pullOk hc) C Mx Me) (ψ : WFF σ H 0) :
    WFF.homeUp hU ψ ∈ Me ↔ ψ ∈ Mx := by
  have fwd : ∀ ψ : WFF σ H 0, ψ ∈ Mx → WFF.homeUp hU ψ ∈ Me := fun ψ hψ => by
    have hb : WFF.box (WFF.mono (Ctx.boxIn_withHome_le hle) (homeSrc (Γs := Γs) hU ψ)) ∈ Mx := by
      rw [mono_homeSrc hle hU ψ]
      exact hMx.closed ⟨[ψ], fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hψ,
        ⟨Proof.up_home hU (ModalSys.noT_of_upOn hU) (ModalSys.noFour_of_upOn hU) (Proof.ax ψ)⟩⟩
    have h := hE.kTransfer hc hle hg hw hR hMx (homeSrc hU ψ) hb
    rwa [edgeTr_homeSrc hle hg hw hU ψ] at h
  refine ⟨fun h => ?_, fwd ψ⟩
  by_contra hψ
  have hn := fwd ψ.neg (hMx.neg_mem_iff.mpr hψ)
  refine (hE.isMCS hU hMx).1 ⟨[WFF.homeUp hU ψ, WFF.homeUp hU ψ.neg], fun φ hφ => ?_, ⟨?_⟩⟩
  · rcases List.mem_cons.mp hφ with rfl | hφ
    · exact h
    · rw [List.mem_singleton.mp hφ]
      exact hn
  · unfold WFF.homeUp
    exact Proof.up_bot hU rfl (Proof.up_K (Δ := [_, _]) hU rfl (Proof.negPairBot _))

end Home

/-- ⭐**The child's own formulas agree**: where the child's theory sits inside an edge's (the
    invariant the chain keeps), a formula of the child's language is in one exactly when it is in
    the other. -/
theorem child_iff {L : List Entry} {H : Ctx} {My : Set (WFF σ (ctxOfE L) 0)}
    {Me : Set (WFF σ ((ctxOfE L).withHome H) 0)} (hMy : Theory.IsMCS My)
    (hMe : Theory.IsMCS Me)
    (hsub : ∀ φ ∈ My, WFF.mono (Ctx.le_withHome (ctxOfE_home L) H) φ ∈ Me)
    (φ : WFF σ (ctxOfE L) 0) :
    WFF.mono (Ctx.le_withHome (ctxOfE_home L) H) φ ∈ Me ↔ φ ∈ My := by
  refine ⟨fun h => ?_, hsub φ⟩
  by_contra hφ
  exact hMe.neg_mem_iff.mp (hsub _ (hMy.neg_mem_iff.mpr hφ)) h

end OBArrow

end V12M
