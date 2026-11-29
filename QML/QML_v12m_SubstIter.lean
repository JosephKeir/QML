import QML.QML_v12m_ShiftIter
import QML.QML_v12m_SubstTwice
import QML.QML_v12m_SubstCompose
import QML.QML_v12m_GK

/-!
# QML v12m — substitutions along iterated views

What the tree substitution needs along 4's paths (docs §12.60): a substitution's `□` view taken
`n` times (`Subst.boxIter`), and substituting commutes with the iterated shifts the path rules
read (`WFF.subst_shiftIter`, `WFF.subst_shiftDiaIter`): each step is `WFF.shift_subst` with the
correspondences `Subst.shiftCorr_box_box` and `Subst.shiftCorr_dia_keep`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

namespace Subst

/-- A substitution's `□` view taken `n` times. -/
def boxIter : (n : ℕ) → {Δ : Ctx} → Subst σ Δ → Subst σ (Ctx.boxIter n Δ)
  | 0, _, θ => θ
  | n + 1, _, θ => boxIter n θ.box

theorem ok_boxIter : ∀ (n : ℕ) {Γ Δ : Ctx} {θ : Subst σ Δ}, Ok Γ θ →
    Ok (Ctx.boxIter n Γ) (θ.boxIter n)
  | 0, _, _, _, h => h
  | n + 1, _, _, _, h => ok_boxIter n (ok_box h)

theorem coh_boxIter : ∀ (n : ℕ) {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {θ : Subst σ Δ}, Ok Γ θ →
    Coh ι Γ θ → Coh ι (Ctx.boxIter n Γ) (θ.boxIter n)
  | 0, _, _, _, _, _, h => h
  | n + 1, _, _, _, _, hθ, hc => coh_boxIter n (ok_box hθ) (coh_box hθ hc)

/-- Under 4, the `□` view's index of a kept `◇` address is the kept index. -/
theorem idx_box_keep (hF : ModalSys.Four = true) {Γ Δ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    {x : VarSymb} {X : VarType} (hX : Γ.ref x = some (.VTypeDia X)) :
    (θ.box.at (.step x .keep)).idxAlong [] = .step ((θ.at x).idxAlong []) .keep := by
  have he := okRef_at hθ hX
  change ((θ.at x).keepE).idxAlong [] = _
  rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia he, SubE.idxAlong_keep_dia he]

/-- Under 4, the iterated `□` view's index of `x.keepⁿ` is `x`'s index kept `n` times. -/
theorem idx_boxIter : ∀ (n : ℕ), (n ≠ 0 → ModalSys.Four = true) → ∀ {Γ Δ : Ctx}
    {θ : Subst σ Δ}, Ok Γ θ → ∀ {x : VarSymb} {X : VarType}, Γ.ref x = some (.VTypeDia X) →
    ((θ.boxIter n).at (VarSymb.keepIter n x)).idxAlong [] =
      VarSymb.keepIter n ((θ.at x).idxAlong [])
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, h4, _, _, θ, hθ, x, _, hX => by
      have hF := h4 (Nat.succ_ne_zero n)
      have h' := idx_boxIter n (fun _ => hF) (ok_box hθ)
        (Ctx.ref_keep_of' hF hX VarType.keepable_dia)
      rw [idx_box_keep hF hθ hX] at h'
      exact h'

end Subst

/-- ⭐**Substituting a `□` body read `n` views further in** (4e): the iterated `□` view of the
    substitution, on the body shifted `n` times, is the body's `□`-view substitute shifted. -/
theorem WFF.subst_shiftIter : ∀ (n : ℕ) (h4 : n ≠ 0 → ModalSys.Four = true)
    {ι : VarSymb → VarSymb}
    {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    (hθn : Subst.Ok (Ctx.boxIter (n + 1) Γ) (θ.boxIter (n + 1)))
    (hcn : Subst.Coh ι (Ctx.boxIter (n + 1) Γ) (θ.boxIter (n + 1)))
    (hΓn : (Ctx.boxIter (n + 1) Γ).SlotsFrom 0) (hΔn : (Ctx.boxIter (n + 1) Δ).SlotsFrom 0)
    (χ : WFF σ Γ.boxIn 0),
    WFF.subst ι (θ.boxIter (n + 1)) hθn hcn hΓn hΔn (WFF.shiftIter n h4 hΓ χ) =
      WFF.shiftIter n h4 hΔ
        (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn χ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, h4, _, Γ, Δ, θ, hθ, hc, hΓ, hΔ, hθn, hcn, hΓn, hΔn, χ =>
      have hF := h4 (Nat.succ_ne_zero n)
      (WFF.subst_shiftIter n (fun _ => hF) θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
        hΔ.boxIn hθn hcn hΓn hΔn _).trans
        (congrArg (WFF.shiftIter n (fun _ => hF) hΔ.boxIn)
          (WFF.shift_subst (Ctx.shifts_boxIn_boxIn hF Γ) (Ctx.shifts_boxIn_boxIn hF Δ) θ.box
            (Subst.ok_box hθ) (Subst.coh_box hθ hc) θ.box.box (Subst.ok_box (Subst.ok_box hθ))
            (Subst.coh_box (Subst.ok_box hθ) (Subst.coh_box hθ hc)) hΓ.boxIn hΓ.boxIn.boxIn
            hΔ.boxIn hΔ.boxIn.boxIn (Subst.shiftCorr_box_box hF hθ) χ
            (fun _ => Subst.shiftCorrW_box_box hF hθ)).symm)

/-- ⭐**Substituting a `◇_x` body read `n` views further in** (4e): through `x.keepⁿ` and its
    index kept `n` times. -/
theorem WFF.subst_shiftDiaIter : ∀ (n : ℕ) (h4 : n ≠ 0 → ModalSys.Four = true)
    {ι : VarSymb → VarSymb}
    {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (_hc : Subst.Coh ι Γ θ) {x ιx : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hw : (θ.at x).idxAlong [] = ιx)
    (hcd : Subst.Coh ι (Γ.diaIn x) (θ.dia x ιx))
    (hΓ : Γ.SlotsFrom 0) (hΔ : Δ.SlotsFrom 0)
    (hθn : Subst.Ok ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x))
      ((θ.boxIter n).dia (VarSymb.keepIter n x) (VarSymb.keepIter n ιx)))
    (hcn : Subst.Coh ι ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x))
      ((θ.boxIter n).dia (VarSymb.keepIter n x) (VarSymb.keepIter n ιx)))
    (hΓn : ((Ctx.boxIter n Γ).diaIn (VarSymb.keepIter n x)).SlotsFrom 0)
    (hΔn : ((Ctx.boxIter n Δ).diaIn (VarSymb.keepIter n ιx)).SlotsFrom 0)
    (φ : WFF σ (Γ.diaIn x) 0),
    WFF.subst ι ((θ.boxIter n).dia (VarSymb.keepIter n x) (VarSymb.keepIter n ιx)) hθn hcn hΓn hΔn
        (WFF.shiftDiaIter n h4 hΓ φ) =
      WFF.shiftDiaIter n h4 hΔ
        (WFF.subst ι (θ.dia x ιx) (Subst.ok_dia hθ hx hw) hcd (hΓ.diaIn x) (hΔ.diaIn ιx) φ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, h4, ι, Γ, Δ, θ, hθ, hc, x, ιx, hx, hw, hcd, hΓ, hΔ, hθn, hcn, hΓn, hΔn, φ => by
      have hF := h4 (Nat.succ_ne_zero n)
      obtain ⟨X, hX⟩ := id hx
      have hX' := Ctx.ref_keep_of' hF hX VarType.keepable_dia
      have hw' : (θ.box.at (.step x .keep)).idxAlong [] = .step ιx .keep := by
        rw [Subst.idx_box_keep hF hθ hX, hw]
      have hcb := Subst.coh_box hθ hc
      have hι : ι (.step x .keep) = .step ιx .keep := by
        have := hcb (.step x .keep) _ hX' [] (by up_free)
        exact this.symm.trans hw'
      have hcd' : Subst.Coh ι (Γ.boxIn.diaIn (.step x .keep))
          (θ.box.dia (.step x .keep) (.step ιx .keep)) := by
        have := Subst.coh_dia (Subst.ok_box hθ) hcb ⟨X, hX'⟩
        rwa [hι] at this
      exact (WFF.subst_shiftDiaIter n (fun _ => hF) θ.box (Subst.ok_box hθ) hcb ⟨X, hX'⟩ hw' hcd'
        hΓ.boxIn hΔ.boxIn hθn hcn hΓn hΔn _).trans
        (congrArg (WFF.shiftDiaIter n (fun _ => hF) hΔ.boxIn)
          (WFF.shift_subst (Ctx.shifts_diaIn_keep hF Γ x) (Ctx.shifts_diaIn_keep hF Δ ιx)
            (θ.dia x ιx) (Subst.ok_dia hθ hx hw) hcd (θ.box.dia (.step x .keep) (.step ιx .keep))
            (Subst.ok_dia (Subst.ok_box hθ) ⟨X, hX'⟩ hw') hcd' (hΓ.diaIn x)
            (hΓ.boxIn.diaIn _) (hΔ.diaIn ιx) (hΔ.boxIn.diaIn _)
            (Subst.shiftCorr_dia_keep hF hθ hx hw) φ
            (fun _ => Subst.shiftCorrW_dia_keep hF hθ x ιx)).symm)

/-! ## Agreement up to weakening -/

theorem SubE.mono_self {Δ : Ctx} (h : Δ.Le Δ) : ∀ e : SubE σ Δ, e.mono h = e
  | .hide => rfl
  | .ren _ => rfl
  | .tm t => congrArg SubE.tm (Term.mono_refl h t)

theorem WitE.mono_self {Δ : Ctx} (h : Δ.Le Δ) : ∀ e : WitE σ Δ, e.mono h = e
  | .hide => rfl
  | .ren _ => rfl
  | .tm z b => congrArg (WitE.tm z) (Term.mono_refl _ b)
  | .absent => rfl
  | .val t => congrArg WitE.val (Term.mono_refl _ t)

theorem Subst.box_wit {Δ : Ctx} (θ : Subst σ Δ) (y : VarSymb) :
    θ.box.wit y = (θ.at y).toWit := rfl

theorem Subst.dia_wit {Δ : Ctx} (θ : Subst σ Δ) (x z y : VarSymb) :
    (θ.dia x z).wit y = (θ.box.wit y).mono (Ctx.le_boxIn_diaIn Δ z) := rfl

/-- Agreement at the visible addresses and at the witnesses is similarity. -/
theorem Subst.sim_mono_of {Γ Δ Δ' : Ctx} {θ : Subst σ Δ} {θ' : Subst σ Δ'}
    (h : Δ.Le Δ') (hvis : ∀ v U, v.lastProj = false → Γ v = some U → θ' v = (θ v).mono h)
    (hwit : ∀ y X, Γ.wit y = some X → θ'.wit y = (θ.wit y).mono h) :
    Subst.Sim Γ θ' (θ.mono h) :=
  Subst.sim_of (fun v U hl hv => by rw [hvis v U hl hv]; exact .refl _)
    (fun _ y X hy => by rw [hwit y X hy]; exact .refl _)



section Agree

variable [ModalSys.KeepOff]

/-- Entries that agree up to weakening at a context's addresses agree in its `□` view. -/
theorem Subst.box_eq_mono_of {Γ Δ Δ' : Ctx} {θ : Subst σ Δ} {θ' : Subst σ Δ'}
    (h : Δ.Le Δ') (hat : ∀ w U, Γ.ref w = some U → θ'.at w = (θ.at w).mono h) :
    ∀ v U, v.lastProj = false → Γ.boxIn v = some U → θ'.box v = (θ.box v).mono h.boxIn := by
  intro v U _ hv
  match v with
  | .step w .box =>
      change (θ'.at w).unbox = ((θ.at w).unbox).mono h.boxIn
      rw [hat w _ (Ctx.boxIn_step_box hv), SubE.unbox_mono]
  | .step w .keep =>
      change (θ'.at w).keepE = ((θ.at w).keepE).mono h.boxIn
      rw [hat w _ (Ctx.boxIn_keep hv).2.1, SubE.keepE_mono]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- Entries that agree up to weakening at a context's addresses agree in its `◇_x` view. -/
theorem Subst.dia_eq_mono_of {Γ Δ Δ' : Ctx} {θ : Subst σ Δ} {θ' : Subst σ Δ'}
    (h : Δ.Le Δ') (hat : ∀ w U, Γ.ref w = some U → θ'.at w = (θ.at w).mono h)
    (x ιx : VarSymb) :
    ∀ v U, v.lastProj = false → (Γ.diaIn x) v = some U →
      θ'.dia x ιx v = (θ.dia x ιx v).mono (h.diaIn ιx) := by
  intro v U _ hv
  match v with
  | .step w .dia =>
      obtain ⟨-, rfl, hx⟩ := Ctx.diaIn_dia hv
      change (if w = w then (θ'.at w).diaBody ιx else SubE.hide) =
        SubE.mono _ (if w = w then (θ.at w).diaBody ιx else SubE.hide)
      rw [if_pos rfl, if_pos rfl, hat w _ hx, SubE.diaBody_mono]
  | .step w .at =>
      have := (Ctx.diaIn_at hv).1
      rw [ModalSys.KeepOff.keepOff] at this
      cases this
  | .step w .box =>
      change ((θ'.at w).unbox).mono _ = (((θ.at w).unbox).mono _).mono _
      rw [hat w _ (Ctx.boxIn_step_box (Γ := Γ) hv), SubE.unbox_mono, SubE.mono_mono,
        SubE.mono_mono]
  | .step w .keep =>
      change ((θ'.at w).keepE).mono _ = (((θ.at w).keepE).mono _).mono _
      rw [hat w _ (Ctx.boxIn_keep (Γ := Γ) hv).2.1, SubE.keepE_mono, SubE.mono_mono,
        SubE.mono_mono]
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

/-- ⭐**Agreement up to weakening** at a context's visible addresses and at its witnesses: what
    a tree substitution's family at a node keeps from an ancestor's.  Unlike `Subst.Sim` it
    composes (`AgreeMono.trans`). -/
def Subst.AgreeMono {Δ Δ' : Ctx} (Γ : Ctx) (θ' : Subst σ Δ') (θ : Subst σ Δ) (h : Δ.Le Δ') :
    Prop :=
  (∀ v U, v.lastProj = false → Γ v = some U → θ' v = (θ v).mono h) ∧
    (∀ y X, Γ.wit y = some X → θ'.wit y = (θ.wit y).mono h)

namespace Subst.AgreeMono

variable {Γ Γ₁ Δ Δ' : Ctx} {θ' : Subst σ Δ'} {θ : Subst σ Δ} {h : Δ.Le Δ'}

theorem refl (Γ : Ctx) (θ : Subst σ Δ) : Subst.AgreeMono Γ θ θ (Ctx.Le.refl Δ) :=
  ⟨fun _ _ _ _ => (SubE.mono_self _ _).symm, fun _ _ _ => (WitE.mono_self _ _).symm⟩

theorem «at» (hA : Subst.AgreeMono Γ θ' θ h) :
    ∀ v U, Γ.ref v = some U → θ'.at v = (θ.at v).mono h :=
  Subst.at_eq_mono_of h hA.1

theorem box (hA : Subst.AgreeMono Γ θ' θ h) : Subst.AgreeMono Γ.boxIn θ'.box θ.box h.boxIn := by
  refine ⟨Subst.box_eq_mono_of h hA.at, fun y X hy => ?_⟩
  rw [Subst.box_wit, Subst.box_wit, hA.at y _ (Ctx.boxIn_wit.mp hy).2.2, SubE.toWit_mono]

theorem boxIter : ∀ (n : ℕ) {Γ Δ Δ' : Ctx} {θ' : Subst σ Δ'} {θ : Subst σ Δ} {h : Δ.Le Δ'},
    Subst.AgreeMono Γ θ' θ h →
    Subst.AgreeMono (Ctx.boxIter n Γ) (θ'.boxIter n) (θ.boxIter n) (Ctx.Le.boxIter n h)
  | 0, _, _, _, _, _, _, hA => hA
  | n + 1, _, _, _, _, _, _, hA => AgreeMono.boxIter n hA.box

theorem dia (hA : Subst.AgreeMono Γ θ' θ h) (x ιx : VarSymb) :
    Subst.AgreeMono (Γ.diaIn x) (θ'.dia x ιx) (θ.dia x ιx) (h.diaIn ιx) := by
  refine ⟨Subst.dia_eq_mono_of h hA.at x ιx, fun y X hy => ?_⟩
  rw [Subst.dia_wit, Subst.dia_wit, hA.box.2 y X hy, WitE.mono_mono, WitE.mono_mono]

theorem restrict (hA : Subst.AgreeMono Γ₁ θ' θ h) (hle : Γ.Le Γ₁) : Subst.AgreeMono Γ θ' θ h :=
  ⟨fun v U hl hv => hA.1 v U hl (hle v U hv), fun y X hy => hA.2 y X (hle.wit y X hy)⟩

theorem trans {Δ₀ Δ₁ Δ₂ : Ctx} {θ₂ : Subst σ Δ₂} {θ₁ : Subst σ Δ₁} {θ₀ : Subst σ Δ₀}
    {h₁₂ : Δ₁.Le Δ₂} {h₀₁ : Δ₀.Le Δ₁} (A₂ : Subst.AgreeMono Γ θ₂ θ₁ h₁₂)
    (A₁ : Subst.AgreeMono Γ θ₁ θ₀ h₀₁) : Subst.AgreeMono Γ θ₂ θ₀ (h₀₁.trans h₁₂) :=
  ⟨fun v U hl hv => by rw [A₂.1 v U hl hv, A₁.1 v U hl hv, SubE.mono_mono],
    fun y X hy => by rw [A₂.2 y X hy, A₁.2 y X hy, WitE.mono_mono]⟩

theorem sim (hA : Subst.AgreeMono Γ θ' θ h) : Subst.Sim Γ θ' (θ.mono h) :=
  Subst.sim_mono_of h hA.1 hA.2

end Subst.AgreeMono

end Agree

end V12M
