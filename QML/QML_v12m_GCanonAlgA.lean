import QML.QML_v12m_GPathA
import QML.QML_v12m_GCanonAlg

/-!
# QML v12m — the growing tree with arrow witnesses: path translations and the function algebra

`GCanonAlg`'s syntactic half for the path layer along `eSW` (docs §12.57, step 4): the first edge
kept (`eTrKA`, `eTrKA_dup`, `eTrKXA`, `eTrKA_dkeep`), and applying a map, pairing and `strength`
along a path (`pTrA_applyG`, `pTrXA_applyG`, `pTrA_pair`, `pTrXA_pair`, ⭐`pTrXA_box`: a `□` view's
term moved into the `◇` view is translated into the end's arrow view as its plain translation,
weakened).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀)

omit [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- Substituting into a term moved into a witness's view is substituting, then moving it. -/
theorem term_subst_optIn_mono {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hO : ModalSys.Opt = true) {y : VarSymb}
    {X : VarType} (hy : Γ.wit y = some X) (hwt : (θ.wit y).isWit = true) {A : VarType}
    {a : Ann A} (b : Term σ Γ A a) :
    Term.subst ι (θ.optIn y (ι y))
        (Subst.ok_optIn hθ hO hy (hc.wit hO y X hy [] (WitE.lands_nil hwt) (by up_free)) hwt)
        (Subst.coh_optIn hθ hc hO hy hwt) (Term.mono (Ctx.le_optIn Γ y) b) =
      Term.mono (Ctx.le_optIn Δ (ι y)) (Term.subst ι θ hθ hc b) := by
  rw [Term.subst_mono, Term.mono_subst]
  refine eq_of_heq (Sigma.mk.inj (Term.subst_congr _ _ _ _ _ _ ?_ b)).2
  intro v T hv
  rw [Subst.optIn_eq_mono θ hc hO hy hwt v T hv, Subst.at_mono]
  exact .refl _

/-! ## The first edge, kept -/

/-- ⭐The first edge's translation of a `□` view's term, kept (`pTrA`'s step). -/
noncomputable def eTrKA (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ)
    {A : VarType} {a : Ann A} (b : Term σ (ctxOfE (glat s i)).boxIn A a) :
    Σ b' : Ann A, Term σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))).boxIn A b' :=
  ⟨_, Term.subst (eIdxW (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1)))
    (eSW σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))) (fmapL hF M₀ (c :: s.1))
      (fwitL hF M₀ (c :: s.1))).box
    (Subst.ok_box (okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
    (Subst.coh_box (okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
      (cohA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
    (Term.shift (Ctx.shifts_boxIn_boxIn hF _) b)⟩

/-- ⭐The kept translation commutes with `dup`'s shift. -/
theorem eTrKA_dup (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ) {A : VarType}
    {a : Ann A} (b : Term σ (ctxOfE (glat s i)).boxIn A a) :
    (⟨_, .boxtm (eTrKA hwa hM₀ s c hb i
        (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) b))).2⟩ :
        Σ b', Term σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i)))
          (.VTypeBox (.VTypeBox A)) b') =
      ⟨_, .boxtm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF _)
        (eTrKA hwa hM₀ s c hb i b).2))⟩ := by
  have hθ := okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
  have hc := cohA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
  have H1 := Term.shift_shift_same (m := 0) (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i)))
    (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i)).boxIn)
    (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))).boxIn b
  have H2 := Canon.applyG_subst (.dup hF) _ hθ hc
    (Term.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) b))
  exact (sig_subst _ hθ hc (sig_boxtm (sig_boxtm H1.symm))).trans H2.symm

/-- ⭐The first edge's translation of a witness's view, kept (`pTrXA`'s step). -/
noncomputable def eTrKXA (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ)
    (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {A : VarType} {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    Σ b' : Ann A, Term σ ((ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))).diaIn
      (witA hF M₀ (stepW s c hb) x)) A b' :=
  ⟨_, Term.subst (eIdxW (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1)))
    ((eSW σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i)))
      (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1))).dia (.step x .keep)
      (witA hF M₀ (stepW s c hb) x))
    (Subst.ok_dia (okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i) (Ctx.exists_keep_dia hF hx)
      ((cohA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
        (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)))
    (Subst.coh_dia (okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
      (cohA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i) (Ctx.exists_keep_dia hF hx))
    (Term.shift (Ctx.shifts_diaIn_keep hF _ x) u)⟩

/-- ⭐The kept translation commutes with `dkeep`'s shift. -/
theorem eTrKA_dkeep (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    (⟨_, .boxtm (eTrKA hwa hM₀ s c hb i (.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
        (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x) u))).2⟩ :
        Σ b', Term σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i)))
          (.VTypeBox (.VTypeDia A)) b') =
      ⟨_, .boxtm (.diatm (.step (witA hF M₀ (stepW s c hb) x) .keep)
        (Ctx.exists_keep_dia hF (witA_ref hM₀ hb i hx))
        (Term.shift (Ctx.shifts_diaIn_keep hF _ (witA hF M₀ (stepW s c hb) x))
          (eTrKXA hwa hM₀ s c hb i x hx u).2))⟩ := by
  have hθ := okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
  have hc := cohA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
  have H1 : (⟨_, Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i)))
        (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x) u))⟩ :
        Σ b, Term σ (ctxOfE (glat s i)).boxIn.boxIn (.VTypeDia A) b) =
      ⟨_, Term.diatm (.step (.step x .keep) .keep)
        (Ctx.exists_keep_dia hF (Ctx.exists_keep_dia hF hx))
        (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)).boxIn (.step x .keep))
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x) u))⟩ := by
    simp only [Term.shift]
    have H := Term.shift_shift_same (m := 0) (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x)
      (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)).boxIn (.step x .keep))
      ((Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))).diaIn (.step x .keep)) u
    first
      | exact sig_diatm H
      | exact sig_diatm H.symm
  have H2 := Canon.applyG_subst (.dkeep hF) _ hθ hc
    (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
      (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x) u))
  exact (sig_subst _ hθ hc (sig_boxtm H1)).trans H2.symm

/-! ## Maps, pairs and `strength` along a path -/

/-- ⭐Translating along a path commutes with applying a definable map. -/
theorem pTrA_applyG {A C : VarType} (g : GFunc σ A C) : ∀ (s t : GW hF M₀) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (hP : PathOk P) (i : ℕ) {a : Ann A}
    (b : Term σ (ctxOfE (glat s i)).boxIn A a),
    pTrA hwa hM₀ s t P h hP i (Canon.applyG g b).2 =
      Canon.applyG g (pTrA hwa hM₀ s t P h hP i b).2
  | _, _, [], _, hP, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _, b => (Canon.applyG_subst g _ _ _ b).symm
  | s, t, c :: c' :: P, h, _, i, _, b => by
      have hθ := okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i
      have hc := cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i
      refine (pTrA_sigma hwa hM₀ _ t (c' :: P) h pathOk_cons _
        ((sig_subst _ (Subst.ok_box hθ) (Subst.coh_box hθ hc)
          (Canon.applyG_shift g (Ctx.shifts_boxIn_boxIn hF _) b).symm).trans
          (Canon.applyG_subst g _ (Subst.ok_box hθ) (Subst.coh_box hθ hc) _).symm)).trans ?_
      exact pTrA_applyG g (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _

/-- ⭐Translating a witness's view along a path commutes with applying a definable map. -/
theorem pTrXA_applyG {A C : VarType} (g : GFunc σ A C) : ∀ (s t : GW hF M₀) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (hP : PathOk P) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a),
    pTrXA hwa hM₀ s t P h hP i x hx (Canon.applyG g u).2 =
      Canon.applyG g (pTrXA hwa hM₀ s t P h hP i x hx u).2
  | _, _, [], _, hP, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, x, hx, _, u => by
      have hO := (ModalSys.arrowWit_iff.mp hwa).1
      have hwx := boxIn_wit_of hwa hx.choose_spec
      have hθ := okA hwa hM₀ ⟨c, h⟩ i
      have hc := cohA hwa hM₀ ⟨c, h⟩ i
      have hok := Subst.ok_optIn hθ hO hwx (hc.wit hO x _ hwx [] (WitE.lands_nil rfl)
          (by up_free)) rfl
      have hcoh := Subst.coh_optIn hθ hc hO hwx rfl
      exact (sig_subst _ hok hcoh (Canon.applyG_mono g _ u).symm).trans
        (Canon.applyG_subst g _ hok hcoh _).symm
  | s, t, c :: c' :: P, h, _, i, x, hx, _, u => by
      have hθ := okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i
      have hc := cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec []
      have hok := Subst.ok_dia hθ (Ctx.exists_keep_dia hF hx) (hw (by up_free))
      have hcoh := Subst.coh_dia hθ hc (Ctx.exists_keep_dia hF hx)
      refine (pTrXA_sigma hwa hM₀ _ t (c' :: P) h pathOk_cons _ _
        (witA_ref hM₀ (born_step h) i hx)
        ((sig_subst _ hok hcoh
          (Canon.applyG_shift g (Ctx.shifts_diaIn_keep hF _ x) u).symm).trans
          (Canon.applyG_subst g _ hok hcoh _).symm)).trans ?_
      exact pTrXA_applyG g _ t (c' :: P) h pathOk_cons _ _ _ _

theorem pTrA_pair : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) {A C : VarType} {a₁ : Ann A} {a₂ : Ann C}
    (b : Term σ (ctxOfE (glat s i)).boxIn A a₁) (d : Term σ (ctxOfE (glat s i)).boxIn C a₂),
    pTrA hwa hM₀ s t P h hP i (.pair b d) =
      ⟨_, .pair (pTrA hwa hM₀ s t P h hP i b).2 (pTrA hwa hM₀ s t P h hP i d).2⟩
  | _, _, [], _, hP, _, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _, _, _, _ =>
      pTrA_pair (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _ _

theorem pTrXA_pair : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {A C : VarType} {a₁ : Ann A} {a₂ : Ann C}
    (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a₁)
    (d : Term σ ((ctxOfE (glat s i)).diaIn x) C a₂),
    pTrXA hwa hM₀ s t P h hP i x hx (.pair b d) =
      ⟨_, .pair (pTrXA hwa hM₀ s t P h hP i x hx b).2 (pTrXA hwa hM₀ s t P h hP i x hx d).2⟩
  | _, _, [], _, hP, _, _, _, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _, _, _, _, _, _ =>
      pTrXA_pair (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _ _ _ _

/-- ⭐**A witness's translation of a `□` view's term is the plain translation, weakened into the
    end's arrow view.** -/
theorem pTrXA_box : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {A : VarType} {a : Ann A} (b : Term σ (ctxOfE (glat s i)).boxIn A a),
    pTrXA hwa hM₀ s t P h hP i x hx (Term.mono (Ctx.le_boxIn_diaIn _ x) b) =
      ⟨_, Term.mono (Ctx.le_optIn _ (awt s t P h x)) (pTrA hwa hM₀ s t P h hP i b).2⟩
  | _, _, [], _, hP, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, x, hx, _, _, b => by
      have hO := (ModalSys.arrowWit_iff.mp hwa).1
      have hwx := boxIn_wit_of hwa hx.choose_spec
      have hθ := okA hwa hM₀ ⟨c, h⟩ i
      have hc := cohA hwa hM₀ ⟨c, h⟩ i
      change (⟨_, Term.subst _ _ _ _ (Term.mono _ (Term.mono _ b))⟩ : Σ c, Term σ _ _ c) = _
      rw [Term.mono_mono]
      exact congrArg (Sigma.mk _) (term_subst_optIn_mono _ hθ hc hO hwx rfl b)
  | s, t, c :: c' :: P, h, _, i, x, hx, _, _, b => by
      have hθ := okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i
      have hc := cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec []
      simp only [pTrXA, pTrA]
      exact (pTrXA_sigma hwa hM₀ _ t (c' :: P) h pathOk_cons _ _
        (witA_ref hM₀ (born_step h) i hx)
        (congrArg (Sigma.mk _) (subst_dia_shift_mono (hF := hF) _ hθ hc hx (hw
            (by up_free)) b))).trans
        (pTrXA_box _ t (c' :: P) h pathOk_cons _ _ _ _)

end GArrow

end V12M
