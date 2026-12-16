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

A term's own branch is frozen and a formula's is not; a frozen layer is included in a thawed one,
so a term's body enters the formula along the identity (`Term.wkTo`).

The definition is in `QML_v14_EqHDef` (before natural deduction, whose injectivity rule states
`≡`).  `Proof.Raw.eqH_refl`: reflexivity, with the derived rule `Proof.Raw.opn_of` (a `◇⁰_y` fact
opens
`y` for another).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Reflexivity -/

/-- ⭐**`◇⁰_y` from another `◇⁰_y` fact**: the content, present for one formula, is present for
    another. -/
def Proof.Raw.opn_of {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
    {ψ φ : WFF σ (Γ.openW y hy)} (hin : HypsIn H Γ) (p : Proof.Raw σ Γ H (.opn y hy ψ))
    (q : Proof.Raw σ (Γ.openW y hy) H φ) : Proof.Raw σ Γ H (.opn y hy φ) := by
  have hin' : HypsIn H (Γ.openW y hy) := fun x hx => (hin x hx).trans (Γ.inc_openW y hy).in
  have ho : (Γ.openW y hy).tree.Opened (y.move (fun p => p) (fun r => r.name)) := by
    rw [Addr.move_id]
    exact hy.elim fun _ hX => hX.opened_openW
  exact .opn_elim p (Proof.Raw.lift (.opn_intro ho (Proof.Raw.weakTo (Ctx.inc_openW _ _ _) hin' q)))

theorem HypsIn.pair {Γ : Ctx} {φ ψ : WFF σ Γ} : HypsIn [⟨Γ, φ⟩, ⟨Γ, ψ⟩] Γ := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .refl _
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .refl _
  cases hx

/-- ⭐**Reflexivity of `≡`.** -/
def Proof.Raw.eqH_refl : (T : Ty) → {Γ : Ctx} → (t : Term σ Γ.toView T) →
    Proof.Raw σ Γ [] (WFF.eqH T t t)
  | .base, _, t => Proof.Raw.cast (by rw [WFF.eqH]) (.eq_intro t)
  | .unit, _, _ => Proof.Raw.cast (by rw [WFF.eqH]) .top_intro
  | .prod A B, _, .pair t₁ t₂ =>
      Proof.Raw.cast (by rw [WFF.eqH])
          (.and_intro (Proof.Raw.eqH_refl A t₁) (Proof.Raw.eqH_refl B t₂))
  | .nu B, Γ, t => Proof.Raw.cast (by rw [WFF.eqH])
      (.nu_intro (Proof.Raw.eqH_refl (B.inst 0 Γ.toView.c)
      (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
        (Tree.le_add_thaw _ _) t.nuBody)))
  | .at _ A, _, .atm _ _ u => Proof.Raw.cast (by rw [WFF.eqH])
      (.goto_intro (Proof.Raw.eqH_refl A u))
  | .dia A, Γ, t => by
      rw [WFF.eqH]
      have hx := t.diaHeld_ty
      have ho : ((WFF.boxCtx Γ).openW (Γ.cont t.diaHeld) (Γ.wit_cont hx)).tree.Opened
          (Γ.cont t.diaHeld) := by
        obtain ⟨_, hX⟩ := Γ.wit_cont hx
        exact hX.opened_openW
      refine .nu_intro
          (.goto_intro (.imp_intro (.or_elim (Proof.Raw.hyp List.mem_cons_self) ?_ ?_)))
      all_goals
        refine Proof.Raw.opn_of HypsIn.pair (Proof.Raw.hyp List.mem_cons_self)
          (.opn_intro ho ?_)
        exact (Proof.Raw.eqH_refl (A.inst 0 Γ.toView.c) _).addHyps fun _ h => by cases h
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

end V14
