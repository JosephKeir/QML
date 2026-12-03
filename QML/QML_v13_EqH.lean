import QML.QML_v13_Proof

/-!
# QML v13 — `≡`, the defined equality

Spec D6.  `≡` is not a former: only `=` at `Var` is primitive.  `eqH T t s` (`t ≡ s`) is defined by
recursion on the type, as v12m's `eqH`:
* at `Var`, `t = s`; at `𝟙`, `⊤`; at products, componentwise;
* at `□A`, `boxtm t ≡ boxtm s := □(t ≡ s)`;
* at `◇A`, `diatm y t ≡ diatm y' s` is
  `□((◇⁰_y ⊤ ∨ ◇⁰_{y'} ⊤) → ◇⁰_y ◇⁰_{y'} (t ≡ s))`: at every successor,
  either content is present only if both are, and then they are `≡`.

Also here: `Proof.box_any`, `□`-introduction at any focus (the top-layer rule on the truncated
stack, then weakening); `Proof.eqH_refl`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Opening one more witness keeps the earlier openings. -/
theorem Ctx.le_openW_swap (Γ : Ctx) (a b : VarSymb) : (Γ.openW b).Le ((Γ.openW a).openW b) :=
  (Γ.le_openW a).openW b

/-- ⭐**`≡`**, defined by recursion on the type. -/
def WFF.eqH : (T : VarType) → {Γ : Ctx} → {d : ℕ} → Term σ Γ T → Term σ Γ T →
    WFF σ Γ d
  | .Var, _, _, t, s => .eq t s
  | .VTypeOne, _, _, _, _ => .top
  | .VTypeProd A B, _, _, .pair t₁ t₂, .pair s₁ s₂ => .and (WFF.eqH A t₁ s₁) (WFF.eqH B t₂ s₂)
  | .VTypeBox A, _, _, .boxtm t, .boxtm s => .box (WFF.eqH A t s)
  | .VTypeDia A, Γ, _, .diatm y hy t, .diatm y' hy' s =>
      .box (.imp (.or (.optx y (hy.imp fun _ h => h.1) .top)
          (.optx y' (hy'.imp fun _ h => h.1) .top))
        (.optx y (hy.imp fun _ h => h.1)
          (.optx y' (hy'.imp fun _ h => (Γ.push.le_openW _).witF h.1)
            (WFF.eqH A (Term.mono ((Γ.push.openW _).le_openW _) t)
              (Term.mono (Γ.push.le_openW_swap _ _) s)))))

/-- ⭐**Weakening commutes with `≡`.** -/
theorem WFF.eqH_mono :
    ∀ (T : VarType) {Γ Γ' : Ctx} {d : ℕ} (h : Γ.Le Γ') (t s : Term σ Γ T),
      WFF.mono h (WFF.eqH T t s : WFF σ Γ d) = WFF.eqH T (Term.mono h t) (Term.mono h s)
  | .Var, _, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, _, h, .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [WFF.eqH, WFF.mono, Term.mono, WFF.eqH_mono A h, WFF.eqH_mono B h]
  | .VTypeBox A, _, _, _, h, .boxtm t, .boxtm s => by
      simp only [WFF.eqH, WFF.mono, Term.mono, WFF.eqH_mono A h.push]
  | .VTypeDia A, _, _, _, h, .diatm x hx t, .diatm x' hx' s => by
      simp only [WFF.eqH, WFF.mono, Term.mono, WFF.eqH_mono A, Term.mono_mono]

/-- ⭐**Moving commutes with `≡`.** -/
theorem WFF.eqH_move : ∀ (T : VarType) {ρ : ℕ → ℕ} {Γ Γ' : Ctx} {d : ℕ} (h : Γ.Moves ρ Γ')
    (hs : Γ.layers.BndBelow d) (t s : Term σ Γ T),
      WFF.move h hs (WFF.eqH T t s : WFF σ Γ d) = WFF.eqH T (Term.move h t) (Term.move h s)
  | .Var, _, _, _, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, _, _, h, hs, .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [WFF.eqH, WFF.move, Term.move, WFF.eqH_move A h, WFF.eqH_move B h]
  | .VTypeBox A, _, _, _, _, h, hs, .boxtm t, .boxtm s => by
      simp only [WFF.eqH, WFF.move, Term.move, WFF.eqH_move A h.push]
  | .VTypeDia A, _, _, _, _, h, hs, .diatm y hy t, .diatm y' hy' s => by
      simp only [WFF.eqH, WFF.move, Term.move]
      rw [WFF.eqH_move A, ← Term.move_mono_both _ _ (h.push.openW y) _ (fun _ _ => rfl) t,
        ← Term.move_mono_both _ _ (h.push.openW y') _ (fun _ _ => rfl) s]

namespace Proof

/-- Change a conclusion along an equation. -/
def cast {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ 0} (h : φ = ψ)
    (p : Proof σ Γ H φ) : Proof σ Γ H ψ :=
  h ▸ p

theorem hypsIn_take {Γ : Ctx} {H : List (Hyp σ)} (hin : HypsIn H (Γ.layers.take (Γ.focus + 1))) :
    HypsIn H Γ.push.layers := fun x hx =>
  (hin x hx).trans (Stack.Le.of_prefix (List.prefix_append _ _))

/-- ⭐**`□`-introduction at any focus**: on the stack truncated at the focus, whose top it is,
    then weakened by the layers above; the hypotheses used lie within the truncated stack. -/
def box_any {Γ : Ctx} {H H' : List (Hyp σ)} (hsub : ∀ x ∈ H', x ∈ H)
    (hin : HypsIn H' (Γ.layers.take (Γ.focus + 1))) {φ : WFF σ Γ.push 0}
    (p : Proof σ Γ.push H' φ) : Proof σ Γ H (.box φ) :=
  have htop : Γ.trunc.focus + 1 = Γ.trunc.layers.length := by
    have := Γ.wf
    change Γ.focus + 1 = (Γ.layers.take (Γ.focus + 1)).length
    rw [List.length_take]; omega
  have p₁ : Proof σ Γ.trunc.push H' (φ.mono Γ.push_le_trunc) :=
    .weak Γ.push_le_trunc (fun _ h => h) (hypsIn_take hin) p
  have p₂ := Proof.box_intro htop p₁
  have p₃ := Proof.weak Γ.trunc_le hsub hin p₂
  Proof.cast (by simp only [WFF.mono, WFF.mono_mono, WFF.mono_self]) p₃

/-- ⭐**Reflexivity of `≡`.** -/
def eqH_refl : (T : VarType) → {Γ : Ctx} → {H : List (Hyp σ)} →
    (t : Term σ Γ T) → Proof σ Γ H (WFF.eqH T t t)
  | .Var, _, _, t => .eq_intro t
  | .VTypeOne, _, _, _ => .top_intro
  | .VTypeProd A B, _, _, .pair t₁ t₂ => .and_intro (eqH_refl A t₁) (eqH_refl B t₂)
  | .VTypeBox A, _, _, .boxtm t => box_any (H' := []) (fun _ h => by cases h)
      (fun _ h => by cases h) (eqH_refl A t)
  | .VTypeDia A, Γ, H, .diatm y hy t => by
      have hw : ∃ X, Γ.push.wit y = some X := hy.imp fun _ h => h.1
      have hw' : ∃ X, (Γ.push.openW y).wit y = some X :=
        hw.imp fun _ h => (Γ.push.le_openW _).witF h
      have hoΔ : (Γ.push.openW y).layers.isOpened
          (Γ.push.openW y).focus y = true := by
        rw [Ctx.openW_layers]
        exact Stack.isOpened_openAt_self (by
          rw [Ctx.push_layers, Ctx.length_push_aux]; change Γ.focus + 1 < Γ.focus + 2; omega) _
      -- in `x`'s view: `◇⁰_x ◇⁰_x (t ≡ t)`, both openings already made
      have inner : Proof σ (Γ.push.openW y) []
          (WFF.mono (Γ.push.le_openW y) (WFF.optx y hw
            (WFF.optx y hw' (WFF.eqH A
              (Term.mono ((Γ.push.openW y).le_openW y) t)
              (Term.mono (Γ.push.le_openW_swap y y) t))))) := by
        refine Proof.optx_intro _ hoΔ ?_
        refine Proof.optx_intro _ hoΔ ?_
        refine Proof.cast ?_ (eqH_refl A t)
        simp only [WFF.eqH_mono, Term.mono_mono, Term.mono_self]
      refine box_any (H' := []) (fun _ h => by cases h) (fun _ h => by cases h) ?_
      refine Proof.imp_intro (Proof.or_elim
        (Proof.cast (WFF.mono_self _ _) (Proof.ax List.mem_cons_self (Ctx.Le.refl _))) ?_ ?_) <;>
      exact Proof.optx_elim
        (Proof.cast (WFF.mono_self _ _) (Proof.ax List.mem_cons_self (Ctx.Le.refl _)))
        (Proof.cast (WFF.mono_self _ _)
          (Proof.weak (Ctx.Le.refl _) (fun _ h => by cases h) (fun _ h => by cases h) inner))

end Proof

end V13
