import QML.QML_v13_Subst

/-!
# QML v13 — substitutions acting as the identity

* `Term.subst_diatm`: `diatm`'s case of substitution, restated for any entry known to be `θ.at x`
  (the target witness is computed from the entry, and the body's context depends on it; stated
  this way, a proof can put a concrete entry there).
* ⭐`Term.subst_mono_id`: a substitution sending every root of a term's context to itself leaves
  the term as it was (weakened into the target).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- `diatm`'s case of substitution, at any entry equal to `θ.at x`. -/
theorem Term.subst_diatm [ModalSys.KEdges] (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) {A : VarType} (x : VarSymb)
    (hx : ∃ X, Γ.ty x = some (.VTypeDia X)) (t : Term σ (Γ.push.openW (.step x .dia)) A)
    {e : SubE σ} (he : θ.at x = e) :
    Term.subst θ hf hθ (Term.diatm x hx t) =
      Term.diatm e.dIdx (by have := Subst.dIdx_ty hf hθ hx; rwa [he] at this)
        (Term.subst θ (Δ := Δ.push.openW (.step e.dIdx .dia))
          (by simp only [Ctx.openW, Ctx.modifyFocus, Ctx.push, hf])
          (by have := hθ.ctxDia hf hx; rwa [he] at this) t) := by
  subst he
  rfl

/-- A value entry's base term depends only on the entry. -/
theorem SubE.toVar_congr {Δ : Ctx} {e e' : SubE σ} (he : e = e')
    (h : e.Fits Δ.layers Δ.focus .Var) (h' : e'.Fits Δ.layers Δ.focus .Var) :
    e.toVar Δ h = e'.toVar Δ h' := by
  subst he
  rfl

/-- A substitution sending every typed root to itself sends every typed address to itself. -/
theorem Subst.at_eq_ren {θ : Subst σ} {L : Stack}
    (hid : ∀ r : Root, (∃ U, L.decl r = some U ∨ L.wit (.root r) = some U) →
      θ.root r = .ren (.root r))
    {v : VarSymb} (hv : ∃ T, L.ref v = some T ∨ L.wit v = some T) : θ.at v = .ren v := by
  obtain ⟨T, hT | hT⟩ := hv
  · rw [Subst.at_congr (θ' := Subst.id) v (hid _ (Stack.ref_rt hT)), Subst.at_id]
  · rw [Subst.at_congr (θ' := Subst.id) v (hid _ (Stack.wit_rt hT)), Subst.at_id]

mutual
  theorem Func.subst_mono_id [ModalSys.KEdges] {θ : Subst σ} {Γ₀ Γ Δ : Ctx} (h : Γ₀.Le Γ)
      (h' : Γ₀.Le Δ) (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
      (hid : ∀ r : Root, (∃ U, Γ₀.layers.decl r = some U ∨ Γ₀.layers.wit (.root r) = some U) →
        θ.root r = .ren (.root r)) :
      {n : ℕ} → (g : Func σ Γ₀ n) → Func.subst θ hf hθ (Func.mono h g) = Func.mono h' g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.mono, Func.subst, Func.subst_mono_id h h' hf hθ hid g,
          Term.subst_mono_id h h' hf hθ hid t]

  /-- ⭐**The identity on a term's roots leaves the term as it was.** -/
  theorem Term.subst_mono_id [ModalSys.KEdges] {θ : Subst σ} {Γ₀ Γ Δ : Ctx} (h : Γ₀.Le Γ)
      (h' : Γ₀.Le Δ) (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
      (hid : ∀ r : Root, (∃ U, Γ₀.layers.decl r = some U ∨ Γ₀.layers.wit (.root r) = some U) →
        θ.root r = .ren (.root r)) :
      {T : VarType} → (t : Term σ Γ₀ T) → Term.subst θ hf hθ (Term.mono h t) = Term.mono h' t
    | _, .var v hv => by
        have he : θ.at v = .ren v := Subst.at_eq_ren hid ⟨_, Or.inl (Ctx.ty_iff.mp hv).2⟩
        simp only [Term.mono, Term.subst]
        exact SubE.toVar_congr he _ (he ▸ hθ.fits_ty hf (h.ty hv))
    | _, .func f => by
        simp only [Term.mono, Term.subst, Func.subst_mono_id h h' hf hθ hid f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.mono, Term.subst, Term.subst_mono_id h h' hf hθ hid s,
          Term.subst_mono_id h h' hf hθ hid t]
    | _, .boxtm t => by
        simp only [Term.mono, Term.subst]
        congr 1
        refine Term.subst_mono_id h.push h'.push _ _ (fun r ⟨U, hU⟩ => hid r ⟨U, ?_⟩) t
        rw [Ctx.push_layers] at hU
        rcases hU with hU | hU
        · exact Or.inl (Stack.decl_push Γ₀.wf hU).2
        · exact Or.inr (Stack.wit_root_push Γ₀.wf hU).2
    | _, .diatm x hx t => by
        obtain ⟨X, hX⟩ := hx
        have he : θ.at x = .ren x :=
          Subst.at_eq_ren hid ⟨_, Or.inl (Ctx.ty_iff.mp hX).2⟩
        simp only [Term.mono]
        rw [Term.subst_diatm θ hf hθ x _ _ he]
        congr 1
        refine Term.subst_mono_id (h.push.openW _) (h'.push.openW _) _ _
          (fun r ⟨U, hU⟩ => hid r ⟨U, ?_⟩) t
        rw [Ctx.openW_layers, Stack.decl_openAt, Stack.wit_root_openAt, Ctx.push_layers] at hU
        rcases hU with hU | hU
        · exact Or.inl (Stack.decl_push Γ₀.wf hU).2
        · exact Or.inr (Stack.wit_root_push Γ₀.wf hU).2
end

/-! ## Substituting into a larger target -/

/-- A value entry's base term, weakened, is its base term in the larger target. -/
theorem SubE.mono_toVar {Δ Δ' : Ctx} (h : Δ.Le Δ') :
    ∀ (e : SubE σ) (he : e.Fits Δ.layers Δ.focus .Var) (he' : e.Fits Δ'.layers Δ'.focus .Var),
      Term.mono h (e.toVar Δ he) = e.toVar Δ' he'
  | .ren _, _, _ => rfl
  | .tm _ _ t, ⟨rfl, _⟩, ⟨_, _⟩ => Term.mono_mono _ _ t
  | .body _ _ _ t, ⟨rfl, _, _⟩, ⟨_, _, _⟩ => Term.mono_mono _ _ t
  | .hide, he, _ => he.elim
  | .absent, he, _ => he.elim

mutual
  theorem Func.mono_subst [ModalSys.KEdges] (θ : Subst σ) {Γ Δ Δ' : Ctx} (h : Δ.Le Δ')
      (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hf' : Γ.focus = Δ'.focus)
      (hθ' : θ.Ok Γ.layers Δ'.layers) :
      {n : ℕ} → (g : Func σ Γ n) → Func.mono h (Func.subst θ hf hθ g) = Func.subst θ hf' hθ' g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.mono, Func.subst, Func.mono_subst θ h hf hθ hf' hθ' g,
          Term.mono_subst θ h hf hθ hf' hθ' t]

  /-- ⭐**Substituting, then weakening, is substituting into the larger target.** -/
  theorem Term.mono_subst [ModalSys.KEdges] (θ : Subst σ) {Γ Δ Δ' : Ctx} (h : Δ.Le Δ')
      (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hf' : Γ.focus = Δ'.focus)
      (hθ' : θ.Ok Γ.layers Δ'.layers) :
      {T : VarType} → (t : Term σ Γ T) → Term.mono h (Term.subst θ hf hθ t) =
        Term.subst θ hf' hθ' t
    | _, .var v hv => SubE.mono_toVar h _ _ _
    | _, .func f => by
        simp only [Term.subst, Term.mono, Func.mono_subst θ h hf hθ hf' hθ' f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.mono, Term.mono_subst θ h hf hθ hf' hθ' s,
          Term.mono_subst θ h hf hθ hf' hθ' t]
    | _, .boxtm t => by
        simp only [Term.subst, Term.mono]
        congr 1
        exact Term.mono_subst θ h.push _ _ _ _ t
    | _, .diatm x hx t => by
        simp only [Term.subst, Term.mono]
        congr 1
        exact Term.mono_subst θ (h.push.openW _) _ _ _ _ t
end

theorem Rel.mono_subst [ModalSys.KEdges] (θ : Subst σ) {Γ Δ Δ' : Ctx} (h : Δ.Le Δ')
    (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hf' : Γ.focus = Δ'.focus)
    (hθ' : θ.Ok Γ.layers Δ'.layers) :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.mono h (Rel.subst θ hf hθ ρ) = Rel.subst θ hf' hθ' ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst, Rel.mono, Rel.mono_subst θ h hf hθ hf' hθ' ρ,
        Term.mono_subst θ h hf hθ hf' hθ' t]

/-- ⭐**Substituting a formula, then weakening, is substituting into the larger target.** -/
theorem WFF.mono_subst [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ (θ : Subst σ) {Δ Δ' : Ctx} {d' : ℕ} (h : Δ.Le Δ') (hf : Γ.focus = Δ.focus)
      (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d) (ht : Δ.layers.BndBelow d')
      (hf' : Γ.focus = Δ'.focus) (hθ' : θ.Ok Γ.layers Δ'.layers)
      (ht' : Δ'.layers.BndBelow d'),
      WFF.mono h (WFF.subst θ hf hθ hs ht φ) = WFF.subst θ hf' hθ' hs ht' φ := by
  induction φ with
  | atom ρ =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      rw [Rel.mono_subst θ h hf hθ hf' hθ']
  | eq s t =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      rw [Term.mono_subst θ h hf hθ hf' hθ', Term.mono_subst θ h hf hθ hf' hθ']
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ihφ ihψ =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ h hf hθ hs ht hf' hθ' ht', ihψ θ h hf hθ hs ht hf' hθ' ht']
  | or φ ψ ihφ ihψ =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ h hf hθ hs ht hf' hθ' ht', ihψ θ h hf hθ hs ht hf' hθ' ht']
  | imp φ ψ ihφ ihψ =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ h hf hθ hs ht hf' hθ' ht', ihψ θ h hf hθ hs ht hf' hθ' ht']
  | all T φ ih =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ (h.bind d' T) _ _ _ _ _ _ _
  | ex T φ ih =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ (h.bind d' T) _ _ _ _ _ _ _
  | box φ ih =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ h.push _ _ _ _ _ _ _
  | optx y hy φ ih =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      rw [WFF.subst, WFF.subst]
      split
      · simp only [WFF.mono]
        congr 1
        exact ih _ (h.openW _) _ _ _ _ _ _ _
      · simp only [WFF.mono]
        congr 1
        exact ih _ (h.openW _) _ _ _ _ _ _ _
      · exact ih _ h _ _ _ _ _ _ _
      · rfl
      · rename_i he
        exact False.elim (hy.elim fun X hX => by
          have hw := hθ.fitsW_wit hf hX
          rw [he] at hw
          exact hw)
  | up hh φ ih =>
      intro θ Δ Δ' d' h hf hθ hs ht hf' hθ' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ h.down _ _ _ _ _ _ _

/-! ## Weakening both sides, and restricted terms -/

mutual
  theorem Func.subst_mono_both [ModalSys.KEdges] (θ : Subst σ) {Γ Γ' Δ Δ' : Ctx}
      (hA : Γ.Le Γ') (hB : Δ.Le Δ') (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
      (hf' : Γ'.focus = Δ'.focus) (hθ' : θ.Ok Γ'.layers Δ'.layers) :
      {n : ℕ} → (g : Func σ Γ n) →
        Func.mono hB (Func.subst θ hf hθ g) = Func.subst θ hf' hθ' (Func.mono hA g)
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.mono, Func.subst, Func.subst_mono_both θ hA hB hf hθ hf' hθ' g,
          Term.subst_mono_both θ hA hB hf hθ hf' hθ' t]

  /-- ⭐**Substituting, then weakening the target, is substituting the weakened term** (both
      sides grown alike). -/
  theorem Term.subst_mono_both [ModalSys.KEdges] (θ : Subst σ) {Γ Γ' Δ Δ' : Ctx}
      (hA : Γ.Le Γ') (hB : Δ.Le Δ') (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
      (hf' : Γ'.focus = Δ'.focus) (hθ' : θ.Ok Γ'.layers Δ'.layers) :
      {T : VarType} → (t : Term σ Γ T) →
        Term.mono hB (Term.subst θ hf hθ t) = Term.subst θ hf' hθ' (Term.mono hA t)
    | _, .var v hv => SubE.mono_toVar hB _ _ _
    | _, .func f => by
        simp only [Term.subst, Term.mono, Func.subst_mono_both θ hA hB hf hθ hf' hθ' f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.subst, Term.mono, Term.subst_mono_both θ hA hB hf hθ hf' hθ' s,
          Term.subst_mono_both θ hA hB hf hθ hf' hθ' t]
    | _, .boxtm t => by
        simp only [Term.subst, Term.mono]
        congr 1
        exact Term.subst_mono_both θ hA.push hB.push _ _ _ _ t
    | _, .diatm x hx t => by
        simp only [Term.subst, Term.mono]
        congr 1
        exact Term.subst_mono_both θ (hA.push.openW _) (hB.push.openW _) _ _ _ _ t
end

mutual
  theorem Func.restrict_mono [ModalSys.KEdges] {Γ : Ctx} :
      {n : ℕ} → (g : Func σ Γ n) → Func.mono Γ.trunc_le (Func.restrict g) = g
    | _, .F _ => rfl
    | _, .eval g t => by
        simp only [Func.restrict, Func.mono, Func.restrict_mono g, Term.restrict_mono t]

  /-- A restricted term, weakened back, is the term. -/
  theorem Term.restrict_mono [ModalSys.KEdges] {Γ : Ctx} :
      {T : VarType} → (t : Term σ Γ T) → Term.mono Γ.trunc_le (Term.restrict t) = t
    | _, .var _ _ => rfl
    | _, .func f => by simp only [Term.restrict, Term.mono, Func.restrict_mono f]
    | _, .unit => rfl
    | _, .pair s t => by
        simp only [Term.restrict, Term.mono, Term.restrict_mono s, Term.restrict_mono t]
    | _, .boxtm t => by simp only [Term.restrict, Term.mono, Term.mono_mono, Term.mono_self]
    | _, .diatm x hx t => by simp only [Term.restrict, Term.mono, Term.mono_mono, Term.mono_self]
end

end V13
