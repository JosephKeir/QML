import QML.QML_v13_Proof

/-!
# QML v13 — `≡`, the defined equality

Spec D6.  `≡` is not a former: only `=` at `Var` is primitive.  `eqH T t s` (`t ≡ s`) is defined by
recursion on the type, as v12m's `eqH`:
* at `Var`, `t = s`; at `𝟙`, `⊤`; at products, componentwise;
* at `□A`, `boxtm t ≡ boxtm s := □(t ≡ s)`;
* at `◇A`, `diatm x t ≡ diatm x' s` is
  `□((◇⁰_{x.dia} ⊤ ∨ ◇⁰_{x'.dia} ⊤) → ◇⁰_{x.dia} ◇⁰_{x'.dia} (t ≡ s))`: at every successor,
  either content is present only if both are, and then they are `≡`.

Also here: `Proof.box_any`, `□`-introduction at any focus (the top-layer rule on the truncated
stack, then weakening); `Proof.eqH_refl`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A possible object's content is a witness of `□`'s body (K's edges). -/
theorem Ctx.push_wit_dia [ModalSys.KEdges] {Γ : Ctx} {x : VarSymb} {X : VarType}
    (hx : Γ.ty x = some (.VTypeDia X)) : Γ.push.wit (.step x .dia) = some X := by
  obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hx
  refine Ctx.wit_iff.mpr ⟨by
    rw [VarSymb.layer_step, hl]; change (Γ.focus : ℤ) + 1 = ((Γ.focus + 1 : ℕ) : ℤ); omega, ?_⟩
  refine Stack.wit_step_iff.mpr ⟨rfl, ?_, X, ?_, rfl⟩
  · rw [hl]
    have := Stack.layerAt_lt (L := Γ.push.layers) (j := Γ.focus + 1)
      (by rw [Ctx.push_layers, Ctx.length_push_aux]; omega)
    have e : (Γ.focus : ℤ) + Step.levels .dia = ((Γ.focus + 1 : ℕ) : ℤ) := by
      change (Γ.focus : ℤ) + 1 = ((Γ.focus + 1 : ℕ) : ℤ); omega
    rw [e]
    exact this
  · rw [Ctx.push_layers]
    exact (Stack.Le.of_prefix (List.prefix_append _ _)).ref x (Stack.ref_take hr (Int.le_of_eq hl))

/-- Opening one more witness keeps the earlier openings. -/
theorem Ctx.le_openW_swap (Γ : Ctx) (a b : VarSymb) : (Γ.openW b).Le ((Γ.openW a).openW b) :=
  (Γ.le_openW a).openW b

/-- ⭐**`≡`**, defined by recursion on the type (K's edges, for `◇`'s witnesses). -/
def WFF.eqH [ModalSys.KEdges] : (T : VarType) → {Γ : Ctx} → {d : ℕ} → Term σ Γ T → Term σ Γ T →
    WFF σ Γ d
  | .Var, _, _, t, s => .eq t s
  | .VTypeOne, _, _, _, _ => .top
  | .VTypeProd A B, _, _, .pair t₁ t₂, .pair s₁ s₂ => .and (WFF.eqH A t₁ s₁) (WFF.eqH B t₂ s₂)
  | .VTypeBox A, _, _, .boxtm t, .boxtm s => .box (WFF.eqH A t s)
  | .VTypeDia A, Γ, _, .diatm x hx t, .diatm x' hx' s =>
      have hw : ∃ X, Γ.push.wit (.step x .dia) = some X := hx.imp fun _ h => Ctx.push_wit_dia h
      have hw' : ∃ X, Γ.push.wit (.step x' .dia) = some X :=
        hx'.imp fun _ h => Ctx.push_wit_dia h
      .box (.imp (.or (.optx _ hw .top) (.optx _ hw' .top))
        (.optx _ hw (.optx _ (hw'.imp fun _ h => (Γ.push.le_openW _).witF h)
          (WFF.eqH A (Term.mono ((Γ.push.openW _).le_openW _) t)
            (Term.mono (Γ.push.le_openW_swap _ _) s)))))

/-- ⭐**Weakening commutes with `≡`.** -/
theorem WFF.eqH_mono [ModalSys.KEdges] :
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

namespace Proof

/-- Change a conclusion along an equation. -/
def cast {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ 0} [ModalSys.KEdges] (h : φ = ψ)
    (p : Proof σ Γ H φ) : Proof σ Γ H ψ :=
  h ▸ p

theorem hypsIn_take {Γ : Ctx} {H : List (Hyp σ)} (hin : HypsIn H (Γ.layers.take (Γ.focus + 1))) :
    HypsIn H Γ.push.layers := fun x hx =>
  (hin x hx).trans (Stack.Le.of_prefix (List.prefix_append _ _))

/-- ⭐**`□`-introduction at any focus**: on the stack truncated at the focus, whose top it is,
    then weakened by the layers above; the hypotheses used lie within the truncated stack. -/
def box_any [ModalSys.KEdges] {Γ : Ctx} {H H' : List (Hyp σ)} (hsub : ∀ x ∈ H', x ∈ H)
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
def eqH_refl [ModalSys.KEdges] : (T : VarType) → {Γ : Ctx} → {H : List (Hyp σ)} →
    (t : Term σ Γ T) → Proof σ Γ H (WFF.eqH T t t)
  | .Var, _, _, t => .eq_intro t
  | .VTypeOne, _, _, _ => .top_intro
  | .VTypeProd A B, _, _, .pair t₁ t₂ => .and_intro (eqH_refl A t₁) (eqH_refl B t₂)
  | .VTypeBox A, _, _, .boxtm t => box_any (H' := []) (fun _ h => by cases h)
      (fun _ h => by cases h) (eqH_refl A t)
  | .VTypeDia A, Γ, H, .diatm x hx t => by
      have hw : ∃ X, Γ.push.wit (.step x .dia) = some X := hx.imp fun _ h => Ctx.push_wit_dia h
      have hw' : ∃ X, (Γ.push.openW (.step x .dia)).wit (.step x .dia) = some X :=
        hw.imp fun _ h => (Γ.push.le_openW _).witF h
      have hoΔ : (Γ.push.openW (.step x .dia)).layers.isOpened
          (Γ.push.openW (.step x .dia)).focus (.step x .dia) = true := by
        rw [Ctx.openW_layers]
        exact Stack.isOpened_openAt_self (by
          rw [Ctx.push_layers, Ctx.length_push_aux]; change Γ.focus + 1 < Γ.focus + 2; omega) _
      -- in `x`'s view: `◇⁰_x ◇⁰_x (t ≡ t)`, both openings already made
      have inner : Proof σ (Γ.push.openW (.step x .dia)) []
          (WFF.mono (Γ.push.le_openW (.step x .dia)) (WFF.optx (.step x .dia) hw
            (WFF.optx (.step x .dia) hw' (WFF.eqH A
              (Term.mono ((Γ.push.openW (.step x .dia)).le_openW (.step x .dia)) t)
              (Term.mono (Γ.push.le_openW_swap (.step x .dia) (.step x .dia)) t))))) := by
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
