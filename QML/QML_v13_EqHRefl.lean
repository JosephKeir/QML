import QML.QML_v13_Proof

/-!
# QML v13 — reflexivity of `≡`

`Proof.box_any`, `□`-introduction at any focus (the top-layer rule on the truncated stack, then
weakening), and with it `Proof.eqH_refl`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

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
