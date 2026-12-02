import QML.QML_v13_SubstComp

/-!
# QML v13 — formulas at the layers up to the focus

Under K's edges nothing at the focus reads a layer above it, so a formula restricts to the
truncated context (`WFF.restrict`, as `Term.restrict`), and weakening the restriction back gives the
formula (`WFF.restrict_mono`).

A judgment cannot be restricted in the same way: layers above the focus say that successors exist
(without D, `◇⊤` holds at a context with a layer above its focus).  Leibniz uses the restriction of
**formulas**: it proves its implications at truncated contexts, where every hypothesis lies within
the stack, and weakens them back (spec §5.11).

Also here: substituting commutes with weakening the source and the target together
(`WFF.subst_mono_both`), and a substitution fits between truncated stacks (`Subst.Ok.take`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Truncation under the formers -/

theorem Ctx.trunc_modifyFocus_le (Γ : Ctx) (g : Layer → Layer) :
    (Γ.modifyFocus g).trunc.Le (Γ.trunc.modifyFocus g) := by
  refine ⟨rfl, ?_⟩
  change Stack.Le ((Stack.modifyAt g Γ.layers Γ.focus).take (Γ.focus + 1))
    (Stack.modifyAt g (Γ.layers.take (Γ.focus + 1)) Γ.focus)
  rw [Stack.take_modifyAt g _ (Nat.lt_succ_self _)]
  exact Stack.Le.refl _

theorem Ctx.trunc_bind_le (Γ : Ctx) (d : ℕ) (T : VarType) :
    (Γ.bind d T).trunc.Le (Γ.trunc.bind d T) :=
  Γ.trunc_modifyFocus_le _

theorem Ctx.trunc_openW_le (Γ : Ctx) (y : VarSymb) : (Γ.openW y).trunc.Le (Γ.trunc.openW y) :=
  Γ.trunc_modifyFocus_le _

theorem Ctx.trunc_down_le (Γ : Ctx) : Γ.down.trunc.Le Γ.trunc.down :=
  ⟨rfl, Stack.take_le_take _ (by change Γ.focus - 1 + 1 ≤ Γ.focus + 1; omega)⟩

theorem Ctx.wit_trunc [ModalSys.KEdges] {Γ : Ctx} {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) : Γ.trunc.wit y = some X := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  exact Ctx.wit_iff.mpr ⟨hl, Stack.wit_take hr (Int.le_of_eq hl)⟩

/-! ## A substitution between truncated stacks -/

theorem Stack.leTo_take {L : Stack} {j k : ℕ} (h : j < k) : Stack.LeTo L (L.take k) j := by
  unfold Stack.LeTo
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact Stack.Le.refl _

theorem Stack.take_leTo {L : Stack} {j k : ℕ} (h : j < k) : Stack.LeTo (L.take k) L j := by
  unfold Stack.LeTo
  rw [List.take_take, Nat.min_eq_left (by omega)]
  exact Stack.Le.refl _

theorem Stack.lt_of_layerAt_take {L : Stack} {k : ℕ} {m : ℤ}
    (h : (Stack.layerAt (L.take k) m).isSome) : 0 ≤ m ∧ m.toNat < k := by
  obtain ⟨h0, hl⟩ := Stack.layerAt_isSome h
  rw [List.length_take] at hl
  exact ⟨h0, by omega⟩

theorem Stack.layerAt_take' {L : Stack} {k : ℕ} {m : ℤ} (h0 : 0 ≤ m) (hm : m.toNat < k) :
    Stack.layerAt (L.take k) m = L.layerAt m := by
  unfold Stack.layerAt
  rw [if_pos h0, if_pos h0]
  exact List.getElem?_take_of_lt hm

theorem Stack.decl_take_lt {L : Stack} {k : ℕ} {r : Root} {T : VarType}
    (h : Stack.decl (L.take k) r = some T) : r.layer < k := by
  by_contra hk
  obtain ⟨j, n | d⟩ := r <;>
    simp only [Stack.decl, List.getElem?_take, if_neg (show ¬ j < k from hk)] at h <;> cases h

theorem Stack.wit_root_take_lt {L : Stack} {k : ℕ} {r : Root} {X : VarType}
    (h : Stack.wit (L.take k) (.root r) = some X) : r.layer < k ∧ L.wit (.root r) = some X := by
  obtain ⟨j, n | d⟩ := r
  · by_cases hk : j < k
    · refine ⟨hk, ?_⟩
      simp only [Stack.wit, List.getElem?_take_of_lt hk] at h ⊢
      exact h
    · simp only [Stack.wit, List.getElem?_take, if_neg hk] at h
      cases h
  · simp [Stack.wit] at h

/-- ⭐**A substitution fits between the stacks truncated alike.** -/
theorem Subst.Ok.take [ModalSys.KEdges] {θ : Subst σ} {L L' : Stack} (h : θ.Ok L L') (k : ℕ) :
    θ.Ok (L.take k) (L'.take k) := by
  refine ⟨by rw [List.length_take, List.length_take, h.length], fun r U hd => ?_,
    fun r X hw => ?_, fun y hy => ?_⟩
  · have hk := Stack.decl_take_lt hd
    rw [Stack.decl_take hk] at hd
    exact (h.decl r U hd).mono (Stack.leTo_take hk)
  · obtain ⟨hk, hw⟩ := Stack.wit_root_take_lt hw
    exact (h.wroot r X hw).mono (Stack.leTo_take hk)
  · unfold Stack.isOpened at hy
    have hs : (Stack.layerAt (L.take k) y.layer).isSome := by
      cases hl : Stack.layerAt (L.take k) y.layer with
      | none => rw [hl] at hy; cases hy
      | some _ => rfl
    obtain ⟨h0, hk⟩ := Stack.lt_of_layerAt_take hs
    rw [Stack.layerAt_take' h0 hk] at hy
    obtain ⟨X, hX, hfit⟩ := h.opened y hy
    refine ⟨X, ?_, hfit.mono (Stack.leTo_take hk)⟩
    have e : k = (k - 1) + 1 := by omega
    rw [e]
    exact Stack.wit_take hX (by omega)

/-! ## Substituting with both sides weakened -/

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

theorem Rel.subst_mono_both [ModalSys.KEdges] (θ : Subst σ) {Γ Γ' Δ Δ' : Ctx}
    (hA : Γ.Le Γ') (hB : Δ.Le Δ') (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
    (hf' : Γ'.focus = Δ'.focus) (hθ' : θ.Ok Γ'.layers Δ'.layers) :
    {n : ℕ} → (ρ : Rel σ Γ n) →
      Rel.mono hB (Rel.subst θ hf hθ ρ) = Rel.subst θ hf' hθ' (Rel.mono hA ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst, Rel.mono, Rel.subst_mono_both θ hA hB hf hθ hf' hθ' ρ,
        Term.subst_mono_both θ hA hB hf hθ hf' hθ' t]

/-- ⭐**Substituting a formula, then weakening the target, is substituting the weakened formula**
    into the larger target (both sides grown alike). -/
theorem WFF.subst_mono_both [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ (θ : Subst σ) {Γ' Δ Δ' : Ctx} {d' : ℕ} (hA : Γ.Le Γ') (hB : Δ.Le Δ')
      (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d)
      (ht : Δ.layers.BndBelow d') (hf' : Γ'.focus = Δ'.focus) (hθ' : θ.Ok Γ'.layers Δ'.layers)
      (hs' : Γ'.layers.BndBelow d) (ht' : Δ'.layers.BndBelow d'),
      WFF.mono hB (WFF.subst θ hf hθ hs ht φ) = WFF.subst θ hf' hθ' hs' ht' (WFF.mono hA φ) := by
  induction φ with
  | atom ρ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [Rel.subst_mono_both θ hA hB hf hθ hf' hθ']
  | eq s t =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [Term.subst_mono_both θ hA hB hf hθ hf' hθ', Term.subst_mono_both θ hA hB hf hθ hf' hθ']
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ihφ ihψ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ hA hB hf hθ hs ht hf' hθ' hs' ht', ihψ θ hA hB hf hθ hs ht hf' hθ' hs' ht']
  | or φ ψ ihφ ihψ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ hA hB hf hθ hs ht hf' hθ' hs' ht', ihψ θ hA hB hf hθ hs ht hf' hθ' hs' ht']
  | imp φ ψ ihφ ihψ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ hA hB hf hθ hs ht hf' hθ' hs' ht', ihψ θ hA hB hf hθ hs ht hf' hθ' hs' ht']
  | @all Γ₀ d₀ T φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      have e : θ.under Γ'.focus d₀ d' = θ.under Γ₀.focus d₀ d' :=
        congrArg (θ.under · d₀ d') hA.focus.symm
      simp only [e]
      exact ih _ (hA.bind _ T) (hB.bind d' T) _ _ _ _ _ _ _ _
  | @ex Γ₀ d₀ T φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      have e : θ.under Γ'.focus d₀ d' = θ.under Γ₀.focus d₀ d' :=
        congrArg (θ.under · d₀ d') hA.focus.symm
      simp only [e]
      exact ih _ (hA.bind _ T) (hB.bind d' T) _ _ _ _ _ _ _ _
  | box φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ hA.push hB.push _ _ _ _ _ _ _ _
  | optx y hy φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.mono]
      rw [WFF.subst, WFF.subst]
      split
      · simp only [WFF.mono]
        congr 1
        exact ih _ (hA.openW _) (hB.openW _) _ _ _ _ _ _ _ _
      · simp only [WFF.mono]
        congr 1
        exact ih _ (hA.openW _) (hB.openW _) _ _ _ _ _ _ _ _
      · exact ih _ (hA.openW _) hB _ _ _ _ _ _ _ _
      · rfl
      · rename_i he
        exact False.elim (hy.elim fun X hX => by
          have hw := hθ.fitsW_wit hf hX
          rw [he] at hw
          exact hw)
  | up hh φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ hA.down hB.down _ _ _ _ _ _ _ _

/-! ## Restriction -/

/-- Relation applications at the layers up to the focus. -/
def Rel.restrict [ModalSys.KEdges] {Γ : Ctx} : {n : ℕ} → Rel σ Γ n → Rel σ Γ.trunc n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.restrict ρ) (Term.restrict t)

/-- ⭐**A formula at the layers up to the focus** (K's edges: no formula reads a layer above its
    own). -/
def WFF.restrict [ModalSys.KEdges] : {Γ : Ctx} → {d : ℕ} → WFF σ Γ d → WFF σ Γ.trunc d
  | _, _, .atom ρ => .atom (Rel.restrict ρ)
  | _, _, .eq s t => .eq (Term.restrict s) (Term.restrict t)
  | _, _, .top => .top
  | _, _, .bot => .bot
  | _, _, .and φ ψ => .and (WFF.restrict φ) (WFF.restrict ψ)
  | _, _, .or φ ψ => .or (WFF.restrict φ) (WFF.restrict ψ)
  | _, _, .imp φ ψ => .imp (WFF.restrict φ) (WFF.restrict ψ)
  | Γ, d, .all T φ => .all T (WFF.mono (Γ.trunc_bind_le d T) (WFF.restrict φ))
  | Γ, d, .ex T φ => .ex T (WFF.mono (Γ.trunc_bind_le d T) (WFF.restrict φ))
  | Γ, _, .box φ => .box (WFF.mono Γ.push_le_trunc φ)
  | Γ, _, .optx y hy φ =>
      .optx y (hy.imp fun _ h => Ctx.wit_trunc h)
        (WFF.mono (Γ.trunc_openW_le y) (WFF.restrict φ))
  | Γ, _, .up hh φ => .up hh (WFF.mono Γ.trunc_down_le (WFF.restrict φ))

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

theorem Rel.restrict_mono [ModalSys.KEdges] {Γ : Ctx} :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.mono Γ.trunc_le (Rel.restrict ρ) = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.restrict, Rel.mono, Rel.restrict_mono ρ, Term.restrict_mono t]

/-- ⭐**A restricted formula, weakened back, is the formula.** -/
theorem WFF.restrict_mono [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    WFF.mono Γ.trunc_le (WFF.restrict φ) = φ := by
  induction φ with
  | atom ρ => simp only [WFF.restrict, WFF.mono, Rel.restrict_mono]
  | eq s t => simp only [WFF.restrict, WFF.mono, Term.restrict_mono]
  | top => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ => simp only [WFF.restrict, WFF.mono, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [WFF.restrict, WFF.mono, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp only [WFF.restrict, WFF.mono, ihφ, ihψ]
  | all T φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]
  | ex T φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]
  | box φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, WFF.mono_self]
  | optx y hy φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]
  | up hh φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]

end V13
