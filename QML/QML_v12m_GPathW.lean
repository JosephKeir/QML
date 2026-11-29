import QML.QML_v12m_GCanonPath
import QML.QML_v12m_Completeness

/-!
# QML v12m — the growing tree: formulas translated along a path

* `pTrW`: a `□` view's formula translated along a path, as `pTr` of terms.
* ⭐`box_mem_path`: what is necessary is translated into every descendant (`four_box`, `T_box` and
  the edges' transfers).
* `pTrW_ident`: the translation of an identity view's formula is one (`◇⁰ᵀ` stays `◇⁰ᵀ`).
For both canonical models on the growing tree.
-/

namespace V12M

-- `NoArrowWit` is a scope assumption (the growing tree's views carry no arrow witnesses, docs
-- §12.56), asked of every declaration
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hM₀ : Theory.IsMCS M₀)

/-- ⭐A `□` view's formula translated along a path. -/
noncomputable def pTrW : (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) → PathOk P →
    (i : ℕ) → WFF σ ((ctxOfE (glat s i)).kView none) 0 → WFF σ (ctxOfE (glat t (pstg s t P h i))) 0
  | _, _, [], h, hP, i, φ =>
      WFF.mono (glat_le_of_eq h i)
        (WFF.collapse (Ctx.collapses_boxIn_self hP.T_of_nil _) Ctx.NoSlots.slots φ)
  | _, t, [c], h, _, i, φ =>
      WFF.subst (eIdx (fmapL hF M₀ t.1)) (eS σ _ (fmapL hF M₀ t.1))
        (ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)) (coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i))
        Ctx.NoSlots.slots Ctx.NoSlots.slots φ
  | s, t, c :: c' :: P, h, _, i, φ =>
      pTrW (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons)
        (glstg s (stepW s c (born_step h)) i)
        (WFF.subst (eIdx (fmapL hF M₀ (c :: s.1)))
          (eS σ (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1))).box
          (Subst.ok_box (ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)))
          (Subst.coh_box (ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
            (coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)))
          Ctx.NoSlots.slots Ctx.NoSlots.slots
          (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) Ctx.NoSlots.slots φ))

theorem size_pTrW : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (φ : WFF σ ((ctxOfE (glat s i)).kView none) 0),
    (pTrW hM₀ s t P h hP i φ).size = φ.size
  | _, _, [], _, _, _, φ => (WFF.size_mono _ _).trans (WFF.size_collapse _ _ φ)
  | _, _, [_], _, _, _, _ => WFF.size_subst _ _ _ _ _ _
  | s, t, c :: c' :: P, h, _, _, φ =>
      (size_pTrW (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons) _ _).trans
        ((WFF.size_subst _ _ _ _ _ _).trans (WFF.size_shift _ _ φ))

/-- ⭐**What is necessary is translated into every descendant**: `four_box`, then the first
    edge's transfer, then the rest of the path. -/
theorem box_mem_path : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (φ : WFF σ ((ctxOfE (glat s i)).kView none) 0), .box φ ∈ (gw hM₀ s).M i →
    pTrW hM₀ s t P h hP i φ ∈ (gw hM₀ t).M (pstg s t P h i)
  | s, t, [], h, hP, i, φ, hφ => by
      have hT := hP.T_of_nil
      obtain rfl : t = s := gw_eq h
      have hc : WFF.collapse (Ctx.collapses_boxIn_self hT _) Ctx.NoSlots.slots φ ∈
          (gw hM₀ t).M i :=
        BWorld.mem_of_provable (Δ := [.box φ])
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hφ)
          ⟨Proof.T_box hT (Proof.lookup List.mem_cons_self)⟩
      refine (BWorld.mem_mono_congr (w := gw hM₀ t) (glat_le_of_eq h i) (Ctx.Le.refl _)).mpr ?_
      rw [WFF.mono_refl]
      exact hc
  | _, _, [c], h, _, i, φ, hφ => gltr hM₀ ⟨c, h⟩ i φ hφ
  | s, t, c :: c' :: P, h, _, i, φ, hφ => by
      have h4 : WFF.box (.box (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) Ctx.NoSlots.slots φ)) ∈
          (gw hM₀ s).M i :=
        BWorld.mem_of_provable (Δ := [.box φ])
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hφ)
          ⟨Proof.four_box hF (Proof.lookup List.mem_cons_self)⟩
      exact box_mem_path (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons) _ _
        (gltr hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i _ h4)

theorem pTrW_neg : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (χ : WFF σ ((ctxOfE (glat s i)).kView none) 0),
    pTrW hM₀ s t P h hP i χ.neg = (pTrW hM₀ s t P h hP i χ).neg
  | _, _, [], _, _, _, _ => rfl
  | _, _, [_], _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _ =>
      pTrW_neg (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons) _ _

/-- ⭐**The translation of an identity view's formula is one**, its body of the same size. -/
theorem pTrW_ident : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (hO : ModalSys.Opt = true) (y : VarSymb)
    (hy : ∃ X, ((ctxOfE (glat s i)).kView none).witK .ident y = some X)
    (ψ : WFF σ (((ctxOfE (glat s i)).kView none).optInT y) 0),
    ∃ (y' : VarSymb) (hy' : ∃ X, (ctxOfE (glat t (pstg s t P h i))).witK .ident y' = some X)
      (ψ' : WFF σ ((ctxOfE (glat t (pstg s t P h i))).optInT y') 0),
      pTrW hM₀ s t P h hP i (.optx hO .ident y hy ψ) = .optx hO .ident y' hy' ψ' ∧
        ψ'.size = ψ.size
  | _, _, [], _, _, _, _, _, _, _ =>
      ⟨_, _, _, rfl, (WFF.size_mono _ _).trans (WFF.size_collapse _ _ _)⟩
  | _, _, [_], _, _, _, _, _, _, _ => ⟨_, _, _, rfl, WFF.size_subst _ _ _ _ _ _⟩
  | s, t, c :: c' :: P, h, _, i, hO, y, hy, ψ => by
      obtain ⟨y', hy', ψ', e, hs⟩ := pTrW_ident (stepW s c (born_step h)) t (c' :: P) h
        (pathOk_cons) _ hO _ _ _
      exact ⟨y', hy', ψ', e, hs.trans ((WFF.size_subst _ _ _ _ _ _).trans (WFF.size_shift _ _ ψ))⟩

end GArrow

end V12M
