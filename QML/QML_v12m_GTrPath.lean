import QML.QML_v12m_GTr
import QML.QML_v12m_GCanonPath

/-!
# QML v12m — the growing tree: paths' translations as chains

A path's translation of a `□` view (`pTr`) and of a witness's view with the witness kept
(`pTrXK`) are chains (`ptrC`, `ptrXKC`; `pTr_app`, `pTrXK_app`), for both canonical models on the
growing tree.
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

/-- A path's translation of a `□` view, as a chain. -/
noncomputable def ptrC : (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) → PathOk P →
    (i : ℕ) → GTr σ ((ctxOfE (glat s i)).kView none) (ctxOfE (glat t (pstg s t P h i)))
  | _, _, [], h, hP, i =>
      .col (Ctx.collapses_boxIn_self hP.T_of_nil _) (.mono (glat_le_of_eq h i) (.nil _))
  | _, t, [c], h, _, i =>
      .sub (eS σ _ (fmapL hF M₀ t.1)) (ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i))
        (coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)) (.nil _)
  | s, t, c :: c' :: P, h, _, i =>
      .sh (Ctx.shifts_boxIn_boxIn hF _)
        (.sub (eS σ (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1))).box
          (Subst.ok_box (ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)))
          (Subst.coh_box (ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
            (coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)))
          (ptrC (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons)
            (glstg s (stepW s c (born_step h)) i)))

theorem pTr_app : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) {A : VarType} {a : Ann A} (b : Term σ ((ctxOfE (glat s i)).kView none) A a),
    pTr hM₀ s t P h hP i b = (ptrC hM₀ s t P h hP i).app b
  | _, _, [], _, _, _, _, _, _ => rfl
  | _, _, [_], _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _ =>
      pTr_app (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons) _ _

/-- A path's translation of a witness's view with the witness kept, as a chain. -/
noncomputable def ptrXKC : (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) →
    (i : ℕ) → (x : VarSymb) → (∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) →
    GTr σ ((ctxOfE (glat s i)).kView (some x))
      ((ctxOfE (glat t (pstg s t P h i))).kView (some (kw s t P h x)))
  | _, _, [], h, i, _, _ => .mono ((glat_le_of_eq h i).kView _) (.nil _)
  | _, t, [c], h, i, x, hx =>
      .sh (Ctx.shifts_diaIn_keep hF _ x)
        (.sub ((eS σ (ctxOfE (glat t (glstg _ t i))) (fmapL hF M₀ t.1)).dia (.step x .keep)
            (wit t x))
          (Subst.ok_dia (ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)) (Ctx.exists_keep_dia hF hx)
            ((coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i))
              (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)))
          (Subst.coh_dia (ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i))
            (coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)) (Ctx.exists_keep_dia hF hx)) (.nil _))
  | s, t, c :: c' :: P, h, i, x, hx =>
      .sh (Ctx.shifts_diaIn_keep hF _ x)
        (.sub ((eS σ (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1))).dia (.step x .keep) (wit (stepW s c (born_step h)) x))
          (Subst.ok_dia (ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
            (Ctx.exists_keep_dia hF hx)
            ((coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
              (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)))
          (Subst.coh_dia (ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
            (coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
            (Ctx.exists_keep_dia hF hx))
          (ptrXKC (stepW s c (born_step h)) t (c' :: P) h (glstg s (stepW s c (born_step h)) i)
            (wit (stepW s c (born_step h)) x) (wit_ref hM₀ (born_step h) i hx)))

theorem pTrXK_app : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (i : ℕ)
    (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType}
    {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).kView (some x)) A a),
    pTrXK hM₀ s t P h i x hx u = (ptrXKC hM₀ s t P h i x hx).app u
  | _, _, [], _, _, _, _, _, _, _ => rfl
  | _, _, [_], _, _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _, _ =>
      pTrXK_app (stepW s c (born_step h)) t (c' :: P) h _ _ _ _

end GArrow

end V12M
