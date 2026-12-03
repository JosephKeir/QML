import QML.QML_v13_Eta

/-!
# QML v13 — `≡`, the defined equality

Spec D6.  `≡` is not a former: only `=` at `Var` is primitive.  `eqH T t s` (`t ≡ s`) is defined by
recursion on the type, as v12m's `eqH`:
* at `Var`, `t = s`; at `𝟙`, `⊤`; at products, componentwise;
* at `□A`, `boxtm t ≡ boxtm s := □(t ≡ s)`;
* at `◇A`, `diatm y t ≡ diatm y' s` is
  `□((◇⁰_y ⊤ ∨ ◇⁰_{y'} ⊤) → ◇⁰_y ◇⁰_{y'} (t ≡ s))`: at every successor,
  either content is present only if both are, and then they are `≡`.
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

end V13
