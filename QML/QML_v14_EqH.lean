import QML.QML_v14_Derived

/-!
# QML v14 — `≡`, the defined equality

`docs/v14-plan.md` §2.3.  Only `=` at base type is primitive.  `eqH T t s` (`t ≡ s`) is defined by
recursion on the type, reading each term through its introduction form (terms are η-long):
* at base type, `t = s`; at `𝟙`, `⊤`; at products, componentwise;
* at `ν.B`, `ν. (t c ≡ s c)`: the bodies at a new branch, the focus staying;
* at `@p A`, `goto p (u ≡ v)`; at `◇⁰_y B`, `◇⁰_y (u ≡ v)`;
* at `◇A`, for `t` built on `x` and `s` on `x'`:
  `□((◇⁰_{x.dia ▢0} ⊤ ∨ ◇⁰_{x'.dia ▢0} ⊤) → ◇⁰_{x.dia ▢0} ◇⁰_{x'.dia ▢0} (u ≡ v))`: at every
  successor, either content is present only if both are, and then they are `≡`.

A term's own branch is frozen and a formula's is not; a frozen layer is included in a thawed one,
so a term's body enters the formula along the identity (`Term.wkTo`).

`Proof.eqH_refl`: reflexivity, with the derived rule `Proof.opn_of` (a `◇⁰_y` fact makes `y`
present for another).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## A term's own branch, thawed -/

/-- ⭐**A frozen new layer is included in a thawed one.** -/
theorem Tree.le_add_thaw (L : Tree) (c : Pos) : (L.add c true).Le (L.add c false) :=
  fun q ℓ hq => by
    rw [Tree.at_add] at hq ⊢
    split_ifs at hq ⊢ with e
    · cases hq
      exact ⟨_, rfl, ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => h, fun h => by cases h⟩⟩
    · exact ⟨ℓ, hq, .refl ℓ⟩

/-- ⭐**A term in a larger tree**, the focus kept: moved along the identity. -/
def Term.wkTo {V W : View} (hf : W.focus = V.focus) (hle : V.tree.Le W.tree) {T : Ty}
    (t : Term σ V T) : Term σ W T :=
  Ty.move_id T ▸ Term.move (⟨hf, Tree.Moves.of_le hle⟩ : V.Moves (fun p => p) W (fun r => r.name)) t

/-! ## Reading terms through their introductions -/

/-- `ν.B`'s object at the term's own branch. -/
def Term.nuBody {V : View} : {B : Ty} → Term σ V (.nu B) → Term σ V.child (B.inst 0 V.c)
  | _, .nutm t => (Ty.inst_abst 0 V.c _).symm ▸ t

/-- The possible object a term of `◇A` is built on. -/
def Term.diaHeld {V : View} : {A : Ty} → Term σ V (.dia A) → Addr
  | _, .diatm x _ _ _ => x

theorem Term.diaHeld_ty {V : View} : ∀ {A : Ty} (t : Term σ V (.dia A)),
    ∃ X, V.Ty t.diaHeld (.dia X)
  | _, .diatm _ hx _ _ => hx

/-- `◇A`'s content term, at the term's own branch with the held object's content opened. -/
def Term.diaBodyTm {V : View} : {A : Ty} → (t : Term σ V (.dia A)) →
    Term σ (V.diaBody t.diaHeld t.diaHeld_ty) (A.inst 0 V.c)
  | _, .diatm _ _ _ u => (Ty.inst_abst 0 V.c _).symm ▸ u

/-! ## `≡` -/

/-- The content of a second possible object, with a first one's opened, in `□`'s body. -/
theorem Ctx.wit_cont₂ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) :
    ∃ X, (WFF.diaXCtx Γ x hx).tree.Wit (Γ.cont x') X :=
  (Γ.wit_cont hx').imp fun _ => (Tree.le_openW (Γ.nu Γ.focus Γ.here).tree (Γ.cont x)).wit

/-- `◇`'s body for two possible objects: both contents opened at `□`'s branch. -/
abbrev Ctx.diaXXCtx (Γ : Ctx) (x x' : Addr) (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) : Ctx :=
  (WFF.diaXCtx Γ x hx).openW (Γ.cont x') (Γ.wit_cont₂ hx hx')

theorem Ctx.le_diaXX₁ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) :
    (Γ.toView.diaBody x hx).tree.Le (Γ.diaXXCtx x x' hx hx').tree :=
  ((Tree.le_add_thaw Γ.tree Γ.toView.c).openW (Γ.cont x)).trans
    (Tree.le_openW ((Γ.tree.add Γ.toView.c false).openW (Γ.cont x)) (Γ.cont x'))

theorem Ctx.le_diaXX₂ (Γ : Ctx) {x x' : Addr} (hx : ∃ X, Γ.toView.Ty x (.dia X))
    (hx' : ∃ X, Γ.toView.Ty x' (.dia X)) :
    (Γ.toView.diaBody x' hx').tree.Le (Γ.diaXXCtx x x' hx hx').tree :=
  ((Tree.le_add_thaw Γ.tree Γ.toView.c).openW (Γ.cont x')).trans
    ((Tree.le_openW (Γ.tree.add Γ.toView.c false) (Γ.cont x)).openW (Γ.cont x'))

/-- ⭐**`≡`**, defined by recursion on the type. -/
def WFF.eqH : (T : Ty) → {Γ : Ctx} → Term σ Γ.toView T → Term σ Γ.toView T → WFF σ Γ
  | .base, _, t, s => .eq t s
  | .unit, _, _, _ => .top
  | .prod A B, _, .pair t₁ t₂, .pair s₁ s₂ => .and (WFF.eqH A t₁ s₁) (WFF.eqH B t₂ s₂)
  | .nu B, Γ, t, s =>
      .nu Γ.focus Γ.here (WFF.eqH (B.inst 0 Γ.toView.c)
        (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
          (Tree.le_add_thaw _ _) t.nuBody)
        (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
          (Tree.le_add_thaw _ _) s.nuBody))
  | .at _ A, _, .atm p ha u, .atm _ _ v => .goto p ha (WFF.eqH A u v)
  | .opn _ B, _, .opm y hy _ u, .opm _ _ _ v => .opn y hy (WFF.eqH B u v)
  | .dia A, Γ, t, s =>
      .box (.imp (.or (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty) .top)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top))
        (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont₂ t.diaHeld_ty s.diaHeld_ty)
            (WFF.eqH (A.inst 0 Γ.toView.c)
              (Term.wkTo (V := Γ.toView.diaBody _ t.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
                (Γ.le_diaXX₁ t.diaHeld_ty s.diaHeld_ty) t.diaBodyTm)
              (Term.wkTo (V := Γ.toView.diaBody _ s.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
                (Γ.le_diaXX₂ t.diaHeld_ty s.diaHeld_ty) s.diaBodyTm)))))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-! ## Reflexivity -/

/-- ⭐**`◇⁰_y` from another `◇⁰_y` fact**: the content, present for one formula, is present for
    another. -/
def Proof.opn_of {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
    {ψ φ : WFF σ (Γ.openW y hy)} (hin : HypsIn H Γ) (p : Proof σ Γ H (.opn y hy ψ))
    (q : Proof σ (Γ.openW y hy) H φ) : Proof σ Γ H (.opn y hy φ) := by
  have hin' : HypsIn H (Γ.openW y hy) := fun x hx => (hin x hx).trans (Γ.inc_openW y hy).in
  have ho : (Γ.openW y hy).tree.Present (y.move (fun p => p) (fun r => r.name)) := by
    rw [Addr.move_id]
    exact .inl (hy.elim fun _ hX => hX.opened_openW)
  exact .opn_elim p (Proof.lift (.opn_intro ho (Proof.weakTo (Ctx.inc_openW _ _ _) hin' q)))

theorem HypsIn.pair {Γ : Ctx} {φ ψ : WFF σ Γ} : HypsIn [⟨Γ, φ⟩, ⟨Γ, ψ⟩] Γ := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .refl _
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .refl _
  cases hx

/-- ⭐**Reflexivity of `≡`.** -/
def Proof.eqH_refl : (T : Ty) → {Γ : Ctx} → (t : Term σ Γ.toView T) →
    Proof σ Γ [] (WFF.eqH T t t)
  | .base, _, t => Proof.cast (by rw [WFF.eqH]) (.eq_intro t)
  | .unit, _, _ => Proof.cast (by rw [WFF.eqH]) .top_intro
  | .prod A B, _, .pair t₁ t₂ =>
      Proof.cast (by rw [WFF.eqH]) (.and_intro (Proof.eqH_refl A t₁) (Proof.eqH_refl B t₂))
  | .nu B, Γ, t => Proof.cast (by rw [WFF.eqH]) (.nu_intro (Proof.eqH_refl (B.inst 0 Γ.toView.c)
      (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
        (Tree.le_add_thaw _ _) t.nuBody)))
  | .at _ A, _, .atm _ _ u => Proof.cast (by rw [WFF.eqH]) (.goto_intro (Proof.eqH_refl A u))
  | .opn _ B, _, .opm _ _ hp u =>
      Proof.cast (by rw [WFF.eqH]) (.opn_intro hp (Proof.eqH_refl B u))
  | .dia A, Γ, t => by
      rw [WFF.eqH]
      have hx := t.diaHeld_ty
      have ho : ((WFF.boxCtx Γ).openW (Γ.cont t.diaHeld) (Γ.wit_cont hx)).tree.Opened
          (Γ.cont t.diaHeld) := by
        obtain ⟨_, hX⟩ := Γ.wit_cont hx
        exact hX.opened_openW
      refine .nu_intro (.goto_intro (.imp_intro (.or_elim (Proof.hyp List.mem_cons_self) ?_ ?_)))
      all_goals
        refine Proof.opn_of HypsIn.pair (Proof.hyp List.mem_cons_self)
          (.opn_intro (.inl ho) ?_)
        exact (Proof.eqH_refl (A.inst 0 Γ.toView.c) _).addHyps fun _ h => by cases h
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

end V14
