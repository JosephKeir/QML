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

A term's own branch is frozen and a formula's is not, so the bodies are weakened (`View.thaw`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- A term's own branch, in a formula. -/
theorem View.thaw (V : View) : (V.push true).Le (V.push false) := (View.Le.refl V).push fun _ => rfl

theorem View.Poss.witF {V : View} {y : VarSymb} (h : ∃ X, V.Poss y X) :
    ∃ X, (V.push false).Wit y X := h.imp fun _ h => V.thaw.wit h.1

/-- The second of two possible objects' contents, with the first opened. -/
theorem Ctx.witF₂ {Γ : Ctx} {y y' : VarSymb} (hy : ∃ X, Γ.Poss y X) (hy' : ∃ X, Γ.Poss y' X) :
    ∃ X, (Γ.push.openW y (View.Poss.witF hy)).Wit y' X :=
  (View.Poss.witF hy').imp fun _ => (Γ.push.le_openW y _).view.wit

/-- The contents of two possible objects, both opened in a formula. -/
abbrev Ctx.pushWW (Γ : Ctx) (y y' : VarSymb) (hy : ∃ X, Γ.Poss y X) (hy' : ∃ X, Γ.Poss y'
    X) : Ctx :=
  (Γ.push.openW y (View.Poss.witF hy)).openW y' (Ctx.witF₂ hy hy')

theorem Ctx.le_pushWW₁ (Γ : Ctx) (y y' : VarSymb) (hy : ∃ X, Γ.Poss y X) (hy' : ∃ X, Γ.Poss y' X) :
    (Γ.pushW y hy).Le (Γ.pushWW y y' hy hy').toView :=
  (Γ.toView.thaw.openW y _ (View.Poss.witF hy)).trans
    (Ctx.le_openW _ y' (Ctx.witF₂ hy hy')).view

theorem Ctx.le_pushWW₂ (Γ : Ctx) (y y' : VarSymb) (hy : ∃ X, Γ.Poss y X) (hy' : ∃ X, Γ.Poss y' X) :
    (Γ.pushW y' hy').Le (Γ.pushWW y y' hy hy').toView :=
  (Γ.toView.thaw.trans (Γ.push.le_openW y (View.Poss.witF hy)).view).openW y' _ (Ctx.witF₂ hy hy')

/-- ⭐**`≡`**, defined by recursion on the type. -/
def WFF.eqH : (T : VarType) → {Γ : Ctx} → Term σ Γ.toView T → Term σ Γ.toView T → WFF σ Γ
  | .Var, _, t, s => .eq t s
  | .VTypeOne, _, _, _ => .top
  | .VTypeProd A B, _, .pair t₁ t₂, .pair s₁ s₂ => .and (WFF.eqH A t₁ s₁) (WFF.eqH B t₂ s₂)
  | .VTypeBox A, Γ, .boxtm t, .boxtm s =>
      .box (WFF.eqH A (Term.mono Γ.toView.thaw t) (Term.mono Γ.toView.thaw s))
  | .VTypeDia A, Γ, .diatm y hy t, .diatm y' hy' s =>
      .box (.imp (.or (.optx y (View.Poss.witF hy) .top) (.optx y' (View.Poss.witF hy') .top))
        (.optx y (View.Poss.witF hy) (.optx y' (Ctx.witF₂ hy hy')
          (WFF.eqH A (Γ := Γ.pushWW y y' hy hy') (Term.mono (Γ.le_pushWW₁ y y' hy hy') t)
            (Term.mono (Γ.le_pushWW₂ y y' hy hy') s)))))

/-- ⭐**Weakening commutes with `≡`.** -/
theorem WFF.eqH_mono : ∀ (T : VarType) {Γ Γ' : Ctx} (h : Γ.Le Γ') (t s : Term σ Γ.toView T),
    WFF.mono h (WFF.eqH T t s) = WFF.eqH T (Term.mono h.view t) (Term.mono h.view s)
  | .Var, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, h, .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [WFF.eqH, WFF.mono, Term.mono, WFF.eqH_mono A h, WFF.eqH_mono B h]
  | .VTypeBox A, _, _, h, .boxtm t, .boxtm s => by
      simp only [WFF.eqH, WFF.mono, Term.mono, WFF.eqH_mono A h.push, Term.mono_mono]
  | .VTypeDia A, _, _, h, .diatm x hx t, .diatm x' hx' s => by
      simp only [WFF.eqH, WFF.mono, Term.mono, WFF.eqH_mono A, Term.mono_mono]

/-- ⭐**Moving commutes with `≡`.** -/
theorem WFF.eqH_move : ∀ (T : VarType) {ρ : Pos → Pos} {ν : Root → Name} {Γ Γ' : Ctx}
    (h : Γ.Moves ρ Γ' ν) (t s : Term σ Γ.toView T),
    WFF.move h (WFF.eqH T t s) = WFF.eqH T (Term.move h.view t) (Term.move h.view s)
  | .Var, _, _, _, _, _, _, _ => rfl
  | .VTypeOne, _, _, _, _, _, _, _ => rfl
  | .VTypeProd A B, _, _, _, _, h, .pair t₁ t₂, .pair s₁ s₂ => by
      simp only [WFF.eqH, WFF.move, Term.move, WFF.eqH_move A h, WFF.eqH_move B h]
  | .VTypeBox A, _, _, _, _, h, .boxtm t, .boxtm s => by
      simp only [WFF.eqH, WFF.move, Term.move, WFF.eqH_move A h.push, Term.move_mono,
          Term.mono_move]
  | .VTypeDia A, _, _, _, _, h, .diatm y hy t, .diatm y' hy' s => by
      simp only [WFF.eqH, WFF.move, Term.move, WFF.eqH_move A, Term.move_mono, Term.mono_move]

end V13
