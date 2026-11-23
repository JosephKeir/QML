import QML.QML_v12m_GPathA
import QML.QML_v12m_GTr

/-!
# QML v12m — the growing tree with arrow witnesses: path translations as chains

`GTrPath` for the path layer along `eSW` (docs §12.57, step 4): `ptrCA` (a `□` view along a path,
`pTrA_app`) and `ptrXAC` (a `◇_x` body into the end's arrow view, `pTrXA_app`), so that the truth
lemma for terms can grow its chains by them.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀)

/-- A path's translation of a `□` view along `eSW`, as a chain. -/
noncomputable def ptrCA : (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) →
    PathOk P → (i : ℕ) → GTr σ (ctxOfE (glat s i)).boxIn (ctxOfE (glat t (pstg s t P h i)))
  | _, _, [], _, hP, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i =>
      .sub (eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)) (okA hwa hM₀ ⟨c, h⟩ i)
        (cohA hwa hM₀ ⟨c, h⟩ i) (.nil _)
  | s, t, c :: c' :: P, h, _, i =>
      .sh (Ctx.shifts_boxIn_boxIn hF _)
        (.sub (eSW σ (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1))).box
          (Subst.ok_box (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
          (Subst.coh_box (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
          (ptrCA (stepW s c (born_step h)) t (c' :: P) h pathOk_cons
            (glstg s (stepW s c (born_step h)) i)))

theorem pTrA_app : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) {A : VarType} {a : Ann A} (b : Term σ (ctxOfE (glat s i)).boxIn A a),
    pTrA hwa hM₀ s t P h hP i b = (ptrCA hwa hM₀ s t P h hP i).app b
  | _, _, [], _, hP, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _ =>
      pTrA_app (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _

/-- A path's translation of a `◇_x` body into the end's arrow view, as a chain. -/
noncomputable def ptrXAC : (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) →
    PathOk P → (i : ℕ) → (x : VarSymb) →
    (∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) →
    GTr σ ((ctxOfE (glat s i)).diaIn x)
      ((ctxOfE (glat t (pstg s t P h i))).optIn (awt s t P h x))
  | _, _, [], _, hP, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, x, hx =>
      .mono (Ctx.le_diaIn_boxIn_optIn' (ModalSys.arrowWit_iff.mp hwa).1 hx
          (ModalSys.arrowWit_iff.mp hwa).2)
        (.sub ((eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)).optIn x
            (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) x))
          (Subst.ok_optIn (okA hwa hM₀ ⟨c, h⟩ i) (ModalSys.arrowWit_iff.mp hwa).1
            (boxIn_wit_of hwa hx.choose_spec)
            ((cohA hwa hM₀ ⟨c, h⟩ i).wit (ModalSys.arrowWit_iff.mp hwa).1 x _
              (boxIn_wit_of hwa hx.choose_spec) [] (WitE.lands_nil rfl) (by up_free)) rfl)
          (Subst.coh_optIn (okA hwa hM₀ ⟨c, h⟩ i) (cohA hwa hM₀ ⟨c, h⟩ i)
            (ModalSys.arrowWit_iff.mp hwa).1 (boxIn_wit_of hwa hx.choose_spec) rfl) (.nil _))
  | s, t, c :: c' :: P, h, _, i, x, hx =>
      .sh (Ctx.shifts_diaIn_keep hF _ x)
        (.sub ((eSW σ
            (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1))).dia (.step x .keep)
            (witA hF M₀ (stepW s c (born_step h)) x))
          (Subst.ok_dia (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (Ctx.exists_keep_dia hF hx)
            ((cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
              (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)))
          (Subst.coh_dia (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (Ctx.exists_keep_dia hF hx))
          (ptrXAC (stepW s c (born_step h)) t (c' :: P) h pathOk_cons
            (glstg s (stepW s c (born_step h)) i)
            (witA hF M₀ (stepW s c (born_step h)) x) (witA_ref hM₀ (born_step h) i hx)))

theorem pTrXA_app : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {A : VarType} {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a),
    pTrXA hwa hM₀ s t P h hP i x hx u = (ptrXAC hwa hM₀ s t P h hP i x hx).app u
  | _, _, [], _, hP, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _, _, _ =>
      pTrXA_app (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _ _ _

end GArrow

end V12M
