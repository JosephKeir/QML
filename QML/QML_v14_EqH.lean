import QML.QML_v14_Derived

/-!
# QML v14 — `≡`, the defined equality

`docs/v14-plan.md` §2.3.  Only `=` at base type is primitive.  `eqH T t s` (`t ≡ s`) is defined by
recursion on the type, reading each term through its introduction form (terms are η-long):
* at base type, `t = s`; at `𝟙`, `⊤`; at products, componentwise;
* at `ν.B`, `ν. (t c ≡ s c)`: the bodies at a new branch, the focus staying;
* at `@p A`, `goto p (u ≡ v)`;
* at `◇A`, for `t` built on `x` and `s` on `x'`:
  `□((◇⁰_{x.dia ▢0} ⊤ ∨ ◇⁰_{x'.dia ▢0} ⊤) → ◇⁰_{x.dia ▢0} ◇⁰_{x'.dia ▢0} (u ≡ v))`: at every
  successor, either content is present only if both are, and then they are `≡`.

A term's body enters the formula along the identity (`Term.wkTo`): a term's own branch and a
formula's `ν` add the same layer.

The definition is in `QML_v14_EqHDef` (before natural deduction, whose injectivity rule states
`≡`).  `Proof.eqH_refl`: reflexivity, with the derived rule `Pf.opn_of` (a `◇⁰_y` fact opens `y`
for another).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Reflexivity -/

/-- ⭐**`◇⁰_y` from another `◇⁰_y` fact**: the content, present for one formula, is present for
    another. -/
def Pf.opn_of {B : Board} {p : Pos} {hp : B.tree.Has p} {H : List (HypOn σ B)} {y : Addr}
    {hy : ∃ X, B.tree.Wit y X} {ψ φ : WFF σ ((B.at p hp).openW y hy)}
    (q : Pf σ B p hp H (.opn y hy ψ))
    (r : Proof σ ((B.at p hp).openW y hy) (H.map (HypOn.wk ((B.at p hp).inc_openW y hy))) φ) :
    Pf σ B p hp H (.opn y hy φ) := by
  have ho : ((B.at p hp).openW y hy).tree.Opened (y.move (fun p => p) (fun r => r.name)) := by
    rw [Addr.move_id]
    exact hy.elim fun _ hX => hX.opened_openW
  exact .opn_elim q (Pf.lift (.opn_intro ho ((Proof.wk (Ctx.inc_openW _ _ _) r).addHyps
    fun _ h => h)))

/-- ⭐**Reflexivity of `≡`.** -/
theorem HypsIn.pair {Γ : Ctx} {φ ψ : WFF σ Γ} : HypsIn [⟨Γ, φ⟩, ⟨Γ, ψ⟩] Γ := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .refl _
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .refl _
  cases hx

def Proof.eqH_refl : (T : Ty) → {Γ : Ctx} → (t : Term σ Γ.toView T) →
    Proof σ Γ [] (WFF.eqH T t t)
  | .base, _, t => Pf.cast rfl (by rw [WFF.eqH]) (.eq_intro t)
  | .unit, _, _ => Pf.cast rfl (by rw [WFF.eqH]) .top_intro
  | .prod A B, _, .pair t₁ t₂ =>
      Pf.cast rfl (by rw [WFF.eqH])
          (.and_intro (Proof.eqH_refl A t₁) (Proof.eqH_refl B t₂))
  | .nu B, Γ, t => Pf.cast rfl (by rw [WFF.eqH])
      (.nu_intro (Proof.eqH_refl (B.inst 0 Γ.toView.c)
      (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
        (Tree.Le.refl _) t.nuBody)))
  | .at _ A, Γ, .atm _ ha u => Pf.cast rfl (by rw [WFF.eqH]; rfl)
      (.goto_intro (Proof.eqH_refl A (Γ := Γ.goto _ ha) u))
  | .dia A, Γ, t => by
      rw [WFF.eqH]
      have hx := t.diaHeld_ty
      have ho : ((WFF.boxCtx Γ).openW (Γ.cont t.diaHeld) (Γ.wit_cont hx)).tree.Opened
          (Γ.cont t.diaHeld) := by
        obtain ⟨_, hX⟩ := Γ.wit_cont hx
        exact hX.opened_openW
      refine .nu_intro
          (.goto_intro (.imp_intro (.or_elim (Pf.hyp List.mem_cons_self) ?_ ?_)))
      all_goals
        refine Pf.opn_of (Pf.hyp List.mem_cons_self) (.opn_intro ho ?_)
        exact (Proof.eqH_refl (A.inst 0 Γ.toView.c) _).addHyps fun _ h => by cases h
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

end V14
