import QML.QML_v12m_ReadName
import QML.QML_v12m_ReadNamesSubstD

/-!
# QML v12m — reading an arrow witness's view at a name

The sibling of `QML_v12m_ReadName` for arrow witnesses (docs §12.57, (N)): a node of the growing
tree has a witness `x` (the parent's possible object along the edge in) but declares no content
`x.dia`; `x`'s view `Γ.optIn x` is read at a name `c` (`x.dia ↦ c`, `TCanon.nameAt`).

* `Ctx.NoTopDia`: no content (`dia` or `at`) declared at the top, so a declared address is not
  renamed (`VarSymb.readNamesD_raw`).
* `TCanon.readsNameD`, `readsNameInD`: the reading's typing, at a fresh root and at a declared one.
* ⭐`TCanon.roundTripD`: read at a fresh root, bound to the slot, filled with `x.dia` in the view,
  the formula again (`WFF.subst_readNamesD`).
* `TCanon.nameSentD`, `◇⁰_x (x.dia ≡ t)`; `instantiate_optNameD` (`optName` filled is it);
  ⭐`TCanon.opt_namedD`, ⭐`TCanon.named_optD`: `◇⁰_x (x.dia ≡ t) ⊢ ◇⁰_x χ ↔ Φ(t)`, by Leibniz.
* `Term.readNamesD_mono`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- No content (an arrow witness's `dia`, an identity reading `at`) is declared at the top. -/
def Ctx.NoTopDia (Γ : Ctx) : Prop :=
  ∀ u s T, (s = .dia ∨ s = .at) → Γ (.step u s) = some T → False

omit [ModalSys] in
/-- A declared address of a context with no content at its top is not renamed at level 0. -/
theorem VarSymb.readNamesD_raw {ν : VarSymb → Option VarSymb} {Γ : Ctx} (h : Γ.NoTopDia) :
    ∀ {v : VarSymb} {T : VarType}, v.lastProj = false → Γ v = some T → v.readNamesD ν 0 = v
  | .root _, _, _, _ => rfl
  | .step u s, T, hlp, hv => by
      have hs : s.isStruct = false := hlp
      by_cases hd : s = .dia ∨ s = .at
      · exact (h u s T hd hv).elim
      · have hp : s.isProj = false := by
          cases s <;> first | exact absurd (Or.inr rfl) hd | rfl | cases hs
        exact VarSymb.readNamesD_level_zero hp (fun he => hd (Or.inl he))

theorem ctxOf_noTopDia (l : List VarType) : (BArrow.ctxOf l).NoTopDia := fun u s T _ h => by
  obtain ⟨r, e⟩ := BArrow.ctxOf_decl (v := .step u s) h
  cases e

namespace TCanon

variable {σ : Signature} (hO : ModalSys.Opt = true)

theorem nameAt_domD {Γ : Ctx} [Γ.NoSlots] {x : VarSymb} {X : VarType}
    (hx : Γ.wit x = some X) {c : ℕ} :
    ∀ y n, nameAt x c y = some n → ∀ e, y.rt ≠ .bnd e := by
  intro y n h e he
  obtain ⟨rfl, -⟩ := nameAt_eq h
  rw [((Ctx.NoSlots.slots (Γ := Γ)).rootFresh (Nat.zero_le e)).wit y he] at hx
  cases hx

/-- ⭐Reading `x`'s view at a fresh root is well typed. -/
theorem readsNameD {Γ : Ctx} (hfree : Γ.NoTopDia) {x : VarSymb} {A : VarType}
    (hx : Γ.wit x = some A) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (hU : ModalSys.upOn = false := by up_false) :
    Ctx.ReadsNamesD (nameAt x c) 0 (Γ.optIn x) (Γ.insert (.free c) A) := by
  refine Ctx.ReadsNamesD.of_raw (hU := hU) (fun v T hlp hv => ?_)
    (fun y X hy => (Ctx.le_insert hc A).wit _ _ hy) (fun _ y n hyn => ?_)
  · by_cases hvx : v = .step x .dia
    · subst hvx
      rw [Ctx.optIn_content hx] at hv
      cases hv
      rw [VarSymb.readNamesD_dia_named (nameAt_self x c)]
      exact Ctx.ref_insert_root Γ _ A
    · rw [Ctx.optIn_ne hvx] at hv
      rw [VarSymb.readNamesD_raw hfree hlp hv]
      have hrt : v.rt ≠ .free c := fun he => by rw [hc.ty v he] at hv; cases hv
      rw [Ctx.ref_insert_ne A hrt, Ctx.ref_nonproj Γ hlp]
      exact hv
  · obtain ⟨rfl, rfl⟩ := nameAt_eq hyn
    exact ⟨A, (Ctx.le_optIn Γ y).wit _ _ hx, Ctx.ref_insert_root Γ _ A⟩

/-- ⭐**The round trip**: `x`'s view read at a fresh root, bound to the slot, and filled with
    `x.dia` in the view, is the formula again. -/
theorem roundTripD {Γ : Ctx} [Γ.Presented] (hfree : Γ.NoTopDia) {x : VarSymb} {A : VarType}
    (hx : Γ.wit x = some A) {c : ℕ} (hc : Γ.RootFresh (.free c)) (χ : WFF σ (Γ.optIn x) 0)
    (hU : ModalSys.upOn = false := by up_false) :
    WFF.instantiate Ctx.NoSlots.slots
        (Term.eta (.step x .dia) A (Ctx.ref_optIn_content hx))
        (WFF.mono ((Ctx.le_optIn Γ x).insert (.bnd 0) A)
          (WFF.bindFree c hc Ctx.NoSlots.slots A
            (WFF.readNamesD nameAt_rt (readsNameD hfree hx hc hU) Ctx.NoSlots.slots χ))) =
      χ := by
  have hΓx : (Γ.optIn x).SlotsFrom 0 := Ctx.NoSlots.slots
  rw [WFF.instantiate_bindFree (Ctx.le_optIn Γ x) c hc]
  have hp : Subst.PreReadD (nameAt x c) 0 (Γ.optIn x)
      (Subst.single (.free c) (.tm (Term.eta (σ := σ) (.step x .dia) A
        (Ctx.ref_optIn_content hx))))
      (Subst.idRen (Γ.optIn x)) := by
    refine Subst.preReadD_of (hlands := fun _ _ _ _ => rfl) (fun v T hlp hv => ?_)
      (fun _ y X _ => .refl _)
      (fun _ y n X hyn hy => ?_)
    · by_cases hvx : v = .step x .dia
      · subst hvx
        rw [Ctx.optIn_content hx] at hv
        cases hv
        rw [VarSymb.readNamesD_dia_named (nameAt_self x c), Subst.at_single_root]
        exact .eta_ren _ _
      · rw [Ctx.optIn_ne hvx] at hv
        rw [VarSymb.readNamesD_raw hfree hlp hv,
          Subst.single_at_ne (fun he => by rw [hc.ty v he] at hv; cases hv)]
        exact .refl _
    · obtain ⟨rfl, rfl⟩ := nameAt_eq hyn
      change Γ.wit y = some X at hy
      rw [hx] at hy
      cases hy
      rw [Subst.at_single_root]
      change SubE.Sim A (SubE.tm (Term.mono _ (Term.eta (.step y .dia) A _)))
        (SubE.ren (.step y .dia))
      rw [Term.mono_eta]
      exact .eta_ren _ _
  refine (WFF.subst_readNamesD nameAt_rt (nameAt_domD hx) (readsNameD hfree hx hc hU) hΓx
    ((Ctx.NoSlots.slots (Γ := Γ)).insertFree c A) _ _ _ (Subst.idRen _) Subst.ok_idRen
    Subst.coh_idRen hΓx hp χ).trans ?_
  exact (WFF.subst_ren (Ctx.Le.refl _) _ _ _ hΓx _ (fun v _ _ => Subst.at_idRen v) χ
    (fun _ _ _ _ => rfl)).trans (WFF.mono_refl _ χ)

/-- ⭐`x`'s view read at a fresh root and bound to the slot: a formula of `Γ` with a hole of the
    content type. -/
abbrev readSlotD {Γ : Ctx} [Γ.NoSlots] (hfree : Γ.NoTopDia) {x : VarSymb} {A : VarType}
    (hx : Γ.wit x = some A) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (χ : WFF σ (Γ.optIn x) 0) (hU : ModalSys.upOn = false := by up_false) :
    WFF σ (Γ.insert (.bnd 0) A) 1 :=
  WFF.bindFree c hc Ctx.NoSlots.slots A
    (WFF.readNamesD nameAt_rt (readsNameD hfree hx hc hU) Ctx.NoSlots.slots χ)

/-- `◇⁰_x (x.dia ≡ t)`: `x` is present along the arrow in, its content `≡` to `t`. -/
abbrev nameSentD {Γ : Ctx} {x : VarSymb} {A : VarType} (hx : Γ.wit x = some A)
    {a : Ann A} (t : Term σ Γ A a) : WFF σ Γ 0 :=
  .optx hO .arrow x ⟨A, hx⟩
    (eqH hO A (Term.eta (.step x .dia) A (Ctx.ref_optIn_content hx))
      (Term.mono (Ctx.le_optIn Γ x) t))

/-- ⭐**Reading an arrow witness's view at a name**, one way:
    `◇⁰_x (x.dia ≡ t), ◇⁰_x χ ⊢ Φ(t)`. -/
def opt_namedD {Γ : Ctx} [Γ.Presented] (hfree : Γ.NoTopDia) {x : VarSymb} {A : VarType}
    (hx : Γ.wit x = some A) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (χ : WFF σ (Γ.optIn x) 0) {a : Ann A} (t : Term σ Γ A a)
    (hU : ModalSys.upOn = false := by up_false) :
    Proof σ Γ [nameSentD hO hx t, .optx hO .arrow x ⟨A, hx⟩ χ]
      (WFF.instantiate Ctx.NoSlots.slots t (readSlotD hfree hx hc χ hU)) := by
  have hy : ∃ X, Γ.witK .arrow x = some X := ⟨A, hx⟩
  have inner : Proof σ (Γ.optIn x)
      [(eqH hO A (Term.eta (.step x .dia) A (Ctx.ref_optIn_content hx))
        (Term.mono (Ctx.le_optIn Γ x) t)).and χ]
      (WFF.mono (Ctx.le_optIn Γ x)
        (WFF.instantiate Ctx.NoSlots.slots t (readSlotD hfree hx hc χ hU))) :=
    Proof.conv (WFF.mono_instantiate (Ctx.le_optIn Γ x) _ Ctx.NoSlots.slots t _).symm
      (Proof.leibnizH hO A (.and_elim_l (Proof.lookup List.mem_cons_self))
        (Proof.conv (roundTripD hfree hx hc χ hU).symm
          (.and_elim_r (Proof.lookup List.mem_cons_self))))
  have k := Proof.K_opt hO .arrow x hy (Δ₁ := []) (Δ₂ := []) inner
  have f := Proof.opt_fun hO .arrow x hy
    (eqH hO A (Term.eta (.step x .dia) A (Ctx.ref_optIn_content hx))
      (Term.mono (Ctx.le_optIn Γ x) t)) χ
  exact Proof.opt_out hO .arrow x hy
    (.imp_elim (Proof.ofSubset (fun _ h => by simp at h) (.imp_intro k)) f)

/-- ⭐**Reading an arrow witness's view at a name**, the other way:
    `◇⁰_x (x.dia ≡ t), Φ(t) ⊢ ◇⁰_x χ`. -/
def named_optD {Γ : Ctx} [Γ.Presented] (hfree : Γ.NoTopDia) {x : VarSymb} {A : VarType}
    (hx : Γ.wit x = some A) {c : ℕ} (hc : Γ.RootFresh (.free c))
    (χ : WFF σ (Γ.optIn x) 0) {a : Ann A} (t : Term σ Γ A a)
    (hU : ModalSys.upOn = false := by up_false) :
    Proof σ Γ [nameSentD hO hx t,
        WFF.instantiate Ctx.NoSlots.slots t (readSlotD hfree hx hc χ hU)]
      (.optx hO .arrow x ⟨A, hx⟩ χ) := by
  have hy : ∃ X, Γ.witK .arrow x = some X := ⟨A, hx⟩
  refine Proof.K_opt hO .arrow x hy (Δ₂ := [])
    (Δ₁ := [WFF.instantiate Ctx.NoSlots.slots t (readSlotD hfree hx hc χ hU)]) ?_
  refine Proof.conv (roundTripD hfree hx hc χ hU)
    (Proof.leibnizH hO A (Proof.eqH_symm hO A (Proof.lookup List.mem_cons_self))
      (Proof.conv (WFF.mono_instantiate (Ctx.le_optIn Γ x) _ Ctx.NoSlots.slots t _)
        (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- ⭐Reading `x`'s view at a name **already declared** in the context (a Henkin root): the target
    is the context itself. -/
theorem readsNameInD {Γ : Ctx} (hfree : Γ.NoTopDia) {x : VarSymb} {A : VarType}
    (hx : Γ.wit x = some A) {c : ℕ} (hc : Γ.ref (.root (.free c)) = some A)
    (hU : ModalSys.upOn = false := by up_false) :
    Ctx.ReadsNamesD (nameAt x c) 0 (Γ.optIn x) Γ := by
  refine Ctx.ReadsNamesD.of_raw (hU := hU) (fun v T hlp hv => ?_) (fun y X hy => hy)
    (fun _ y n hyn => ?_)
  · by_cases hvx : v = .step x .dia
    · subst hvx
      rw [Ctx.optIn_content hx] at hv
      cases hv
      rw [VarSymb.readNamesD_dia_named (nameAt_self x c)]
      exact hc
    · rw [Ctx.optIn_ne hvx] at hv
      rw [VarSymb.readNamesD_raw hfree hlp hv, Ctx.ref_nonproj Γ hlp]
      exact hv
  · obtain ⟨rfl, rfl⟩ := nameAt_eq hyn
    exact ⟨A, (Ctx.le_optIn Γ y).wit _ _ hx, hc⟩

end TCanon

/-! ## Reading at names commutes with weakening -/

mutual
  theorem Func.readNamesD_mono {σ : Signature} {ν : VarSymb → Option VarSymb} {k : ℕ}
      {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx} (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) (h' : Ctx.ReadsNamesD ν k Γ₁' Γ₂')
      (l₁ : Γ₁.Le Γ₁') (l₂ : Γ₂.Le Γ₂') :
      {n : ℕ} → (f : Func σ Γ₁ n) →
      Func.readNamesD h' (Func.mono l₁ f) = Func.mono l₂ (Func.readNamesD h f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.readNamesD h' (Func.mono l₁ g))
          (Term.readNamesD h' (Term.mono l₁ t)) = _
        rw [Func.readNamesD_mono h h' l₁ l₂ g, Term.readNamesD_mono h h' l₁ l₂ t]
        rfl
    termination_by structural _ f => f

  /-- ⭐Reading at names commutes with weakening. -/
  theorem Term.readNamesD_mono {σ : Signature} {ν : VarSymb → Option VarSymb} {k : ℕ}
      {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx} (h : Ctx.ReadsNamesD ν k Γ₁ Γ₂) (h' : Ctx.ReadsNamesD ν k Γ₁' Γ₂')
      (l₁ : Γ₁.Le Γ₁') (l₂ : Γ₂.Le Γ₂') :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      Term.readNamesD h' (Term.mono l₁ t) = Term.mono l₂ (Term.readNamesD h t)
    | _, _, .var _ _ => rfl
    | _, _, .func f => by
        change Term.func (Func.readNamesD h' (Func.mono l₁ f)) = _
        rw [Func.readNamesD_mono h h' l₁ l₂ f]
        rfl
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change Term.pair (Term.readNamesD h' (Term.mono l₁ s))
          (Term.readNamesD h' (Term.mono l₁ t)) = _
        rw [Term.readNamesD_mono h h' l₁ l₂ s, Term.readNamesD_mono h h' l₁ l₂ t]
        rfl
    | _, _, .boxtm t => by
        change Term.boxtm (Term.readNamesD h'.boxIn (Term.mono l₁.boxIn t)) = _
        rw [Term.readNamesD_mono h.boxIn h'.boxIn l₁.boxIn l₂.boxIn t]
        rfl
    | _, _, .diatm x _ t => by
        change Term.diatm _ _ (Term.readNamesD (h'.diaIn x) (Term.mono (l₁.diaIn x) t)) = _
        rw [Term.readNamesD_mono (h.diaIn x) (h'.diaIn x) (l₁.diaIn x) (l₂.diaIn _) t]
        rfl
    termination_by structural _ _ t => t
end

end V12M
