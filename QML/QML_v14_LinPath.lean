import QML.QML_v14_LinDescent

/-!
# QML v14 — linear trees: the conclusion's tree, cut down to the path

At the body stage a packed context `P` is `C`'s tree cut down to the path to its focus (with the
layers on the way `C`'s, `PathOK`).  So `C`'s tree shrinks to `P` (with `C`'s next branch) off the
region `OffPath`: the subtrees off the path (`docs/v14-plan.md` §7.2p, Stage A).  Hence

* ⭐`WFF.wk_inj_path`: weakening from `P` is injective on formulas that avoid the region (atoms,
  stacked formulas over stacked roots);
* ⭐`Term.toPath`: a term over `C`'s tree that avoids the region is a weakened term of `P`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The region off the path -/

/-- ⭐**Off the path to `p`** in `C`'s tree: at or below a held place not on the path. -/
def OffPath (C : Ctx) (p q : Pos) : Prop := ∃ q', C.tree.Has q' ∧ ¬ q' <:+ p ∧ q' <:+ q

theorem offPath_region (C : Ctx) (p : Pos) : Region (OffPath C p) C.tree where
  up _ _ := fun ⟨q', hq, hn, hs⟩ => ⟨q', hq, hn, hs.trans (List.suffix_cons _ _)⟩
  rooted _ hq := let ⟨q', h₁, h₂, h₃⟩ := hq; ⟨q', h₁, ⟨q', h₁, h₂, List.suffix_refl _⟩, h₃⟩

theorem not_offPath {C : Ctx} {p q : Pos} (hq : q <:+ p) : ¬ OffPath C p q :=
  fun ⟨_, _, hn, hs⟩ => hn (hs.trans hq)

/-! ## A packed context is the path -/

namespace PathOK

variable {C P : Ctx}

/-- At the body stage a packed context's layers are `C`'s. -/
theorem at_eq (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) :
    ∀ q, P.tree.Has q → P.tree.at q = C.tree.at q := fun q hq => by
  by_cases e : q = P.focus
  · rw [e]; exact hl
  · exact h.agree q hq e

theorem has_of (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) {q : Pos}
    (hq : P.tree.Has q) : C.tree.Has q := by
  obtain ⟨ℓ, hℓ⟩ := hq
  exact ⟨ℓ, (h.at_eq hl q ⟨ℓ, hℓ⟩).symm.trans hℓ⟩

theorem has_iff (h : PathOK C P) {q : Pos} : P.tree.Has q ↔ q <:+ P.focus :=
  ⟨h.top q, fun hq => P.good.has_suffix P.here hq⟩

/-- The packed context's tree is good for `C`'s next branch. -/
theorem good (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) :
    P.tree.Good C.bd :=
  { P.good with boxes := fun q hq => C.good.boxes q (h.has_of hl hq) }

/-- ⭐**`C`'s tree, cut down to the path, is the packed context's.** -/
theorem treeShrink (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) :
    Tree.Shrink (OffPath C P.focus) C.tree P.tree where
  keep q hq := by
    by_cases hP : P.tree.Has q
    · exact h.at_eq hl q hP
    · have hC : ¬ C.tree.Has q := fun hC =>
        hP (h.has_iff.mpr (by_contra fun hn => hq ⟨q, hC, hn, List.suffix_refl _⟩))
      have e₁ : P.tree.at q = none := Option.eq_none_iff_forall_ne_some.mpr fun ℓ e => hP ⟨ℓ, e⟩
      have e₂ : C.tree.at q = none := Option.eq_none_iff_forall_ne_some.mpr fun ℓ e => hC ⟨ℓ, e⟩
      rw [e₁, e₂]
  drop q hq := Option.eq_none_iff_forall_ne_some.mpr fun ℓ e =>
    not_offPath (h.top q ⟨ℓ, e⟩) hq
  up := (offPath_region C P.focus).up
  rooted := (offPath_region C P.focus).rooted

/-- The packed context with `C`'s next branch. -/
abbrev wide (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) : Ctx :=
  P.withBd C.bd (h.good hl)

/-- ⭐**A place of `C`'s tree at the focus shrinks to the packed context**, with `C`'s next
    branch. -/
theorem shrink (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus)
    (hsd : P.sd = C.sd) {Γ : Ctx} (hΓ : Γ.tree = C.tree) (hbd : Γ.bd = C.bd)
    (hf : Γ.focus = P.focus) : Γ.Shrink (OffPath C P.focus) (h.wide hl) where
  toShrinkT := ⟨hΓ ▸ h.treeShrink hl, hbd.symm, hf.symm⟩
  sd := hsd.trans (Ctx.sd_of_tree hΓ).symm

theorem inc_wide (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) :
    P.Inc (h.wide hl) :=
  ⟨Tree.Le.refl _, rfl, rfl⟩

theorem wide_inc (h : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus) :
    (h.wide hl).Inc P :=
  ⟨Tree.Le.refl _, rfl, rfl⟩

end PathOK

/-! ## Weakening from the path is injective off the region -/

section Inj

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐⭐**Weakening from a packed context to a place of `C`'s tree at its focus is injective**
    on formulas whose weakening avoids the region off the path. -/
theorem WFF.wk_inj_path {C P Γ : Ctx} (hP : PathOK C P)
    (hl : P.tree.at P.focus = C.tree.at P.focus) (hΓ : Γ.tree = C.tree) (hbd : Γ.bd = C.bd)
    (h₁ h₂ : P.Inc Γ) {y₁ y₂ : WFF σ P} (e : y₁.wk h₁ = y₂.wk h₂)
    (hw : (y₁.wk h₁).Within (OffPath C P.focus)) : y₁ = y₂ := by
  have hsd : P.sd = C.sd := h₁.sd.trans (Ctx.sd_of_tree hΓ)
  have sh := hP.shrink hl hsd hΓ hbd h₁.focus
  have hQΓ : (hP.wide hl).Inc Γ := (hP.wide_inc hl).trans h₁
  have e' : (y₁.wk (hP.inc_wide hl)).wk hQΓ = (y₂.wk (hP.inc_wide hl)).wk hQΓ := by
    rw [WFF.wk_wk, WFF.wk_wk]
    exact e
  have k := WFF.wk_inj_of_shrink hB h5 hQΓ sh e' (by rw [WFF.wk_wk]; exact hw)
  have k' := congrArg (fun y => y.wk (hP.wide_inc hl)) k
  simp only [WFF.wk_wk] at k'
  rwa [WFF.wk_refl, WFF.wk_refl] at k'

/-- ⭐⭐**Terms strengthen to the path**: a term of stacked type over stacked roots at a place of
    `C`'s tree at the packed context's focus is a weakened term of the packed context. -/
theorem Term.toPath {C P Γ : Ctx} (hP : PathOK C P) (hl : P.tree.at P.focus = C.tree.at P.focus)
    (hΓ : Γ.tree = C.tree) (hbd : Γ.bd = C.bd) (hS : C.tree.StkRoots) (h : P.Inc Γ) {T : Ty}
    (hT : T.Stk) (t : Term σ Γ T) :
    ∃ t' : Term σ P T, HEq (Term.move h.moves.toMovesT t') t := by
  have hsd : P.sd = C.sd := h.sd.trans (Ctx.sd_of_tree hΓ)
  have sh := hP.shrink hl hsd hΓ hbd h.focus
  have hw : Term.Within (OffPath C P.focus) t :=
    Term.within_of hB h5 t (hΓ ▸ hS) (hΓ ▸ offPath_region C P.focus)
      (not_offPath (h.focus ▸ List.suffix_refl _)) (hT.supp _ _ 0)
  have hQΓ : (hP.wide hl).Inc Γ := (hP.wide_inc hl).trans h
  have k₁ := Term.move_shrink hB h5 sh.toShrinkT t hw (fun _ => rfl) hQΓ.moves.toMovesT rfl
  have k₂ := Term.move_move (hP.wide_inc hl).moves.toMovesT h.moves.toMovesT hQΓ.moves.toMovesT rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (Term.shrink hB h5 sh.toShrinkT t hw)
  have key : ∀ (T₁ : Ty) (_ : T₁ = T) (s : Term σ P T₁),
      HEq (Term.move h.moves.toMovesT s) t → ∃ t' : Term σ P T,
        HEq (Term.move h.moves.toMovesT t') t := by
    intro T₁ e s hs
    subst e
    exact ⟨s, hs⟩
  exact key _ (Ty.move_id T) _ (k₂.trans k₁)

end Inj

end V14
