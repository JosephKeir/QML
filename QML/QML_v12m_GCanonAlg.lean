import QML.QML_v12m_GCanonPath
import QML.QML_v12m_CanonFunc

/-!
# QML v12m — the growing tree: path translations and the function algebra

The syntactic half of `GCanonFunc` (split out for the `◇⁰` model, docs §12.56): how a path's
translations meet the operations a definable map is built of — the first edge kept (`eTrK`,
`eTrK_dup`, `eTrKX`, `eTrK_dkeep`), kept translations (`pTrK`, `collapse_pTrK`), and applying a map,
pairing and `strength` along a path (`pTr_applyG`, `pTrXK_applyG`, `pTrXK_box`, …).  No denotation:
both canonical models on the growing tree use them.
-/

namespace V12M

-- Paths and their translations need no arrow witnesses: `NoArrowWit` is a scope assumption
-- (docs §12.56)
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hM₀ : Theory.IsMCS M₀}

variable (hM₀) in
/-- ⭐The first edge's translation of a `□` view's term, kept (`pTr`'s step). -/
noncomputable def eTrK (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ)
    {A : VarType} {a : Ann A} (b : Term σ ((ctxOfE (glat s i)).kView none) A a) :
    Σ b' : Ann A,
      Term σ ((ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))).kView none) A b' :=
  ⟨_, Term.subst (eIdx (fmapL hF M₀ (c :: s.1)))
    (eS σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))) (fmapL hF M₀ (c :: s.1))).box
    (Subst.ok_box (ok_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)))
    (Subst.coh_box (ok_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
      (coh_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)))
    (Term.shift (Ctx.shifts_boxIn_boxIn hF _) b)⟩

/-- ⭐The kept translation commutes with `dup`'s shift. -/
theorem eTrK_dup (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ) {A : VarType}
    {a : Ann A} (b : Term σ ((ctxOfE (glat s i)).kView none) A a) :
    (⟨_, .boxtm (eTrK hM₀ s c hb i
        (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) b))).2⟩ :
        Σ b', Term σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i)))
          (.VTypeBox (.VTypeBox A)) b') =
      ⟨_, .boxtm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF _) (eTrK hM₀ s c hb i b).2))⟩ := by
  have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
  have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
  have H1 := Term.shift_shift_same (m := 0) (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i)))
    (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i)).boxIn)
    (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))).boxIn b
  have H2 := Canon.applyG_subst (.dup hF) _ hθ hc
    (Term.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) b))
  exact (sig_subst _ hθ hc (sig_boxtm (sig_boxtm H1.symm))).trans H2.symm

variable (hM₀) in
/-- ⭐A `□` view's term translated along a path into the end's `□` view: every edge kept, as
    `pTr` keeps all but the last.  Under T collapsing it is `pTr` (`collapse_pTrK`). -/
noncomputable def pTrK : (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) → (i : ℕ) →
    {A : VarType} → {a : Ann A} → Term σ ((ctxOfE (glat s i)).kView none) A a →
      Σ b : Ann A, Term σ ((ctxOfE (glat t (pstg s t P h i))).kView none) A b
  | _, _, [], h, i, _, _, b => ⟨_, Term.mono ((glat_le_of_eq h i).kView none) b⟩
  | _, t, [c], h, i, _, _, b =>
      ⟨_, Term.subst (eIdx (fmapL hF M₀ t.1))
        (eS σ (ctxOfE (glat t (glstg _ t i))) (fmapL hF M₀ t.1)).box
        (Subst.ok_box (ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)))
        (Subst.coh_box (ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i))
          (coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)))
        (Term.shift (Ctx.shifts_boxIn_boxIn hF _) b)⟩
  | s, t, c :: c' :: P, h, i, _, _, b =>
      pTrK (stepW s c (born_step h)) t (c' :: P) h (glstg s (stepW s c (born_step h)) i)
        (eTrK hM₀ s c (born_step h) i b).2

/-- ⭐**Under T a path's translation is its kept translation collapsed**: along an edge, collapsing
    the kept substitution is substituting into the collapsed term (`Term.collapse_subst`,
    `Subst.corr_box_self`), and collapsing the shift undoes it. -/
theorem collapse_pTrK (hT : ModalSys.T = true) : ∀ (s t : GW hF M₀) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (hP : PathOk P) (i : ℕ) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView none) A a),
    (⟨_, Term.collapse (Ctx.collapses_boxIn_self hT _) (pTrK hM₀ s t P h i b).2⟩ :
        Σ c, Term σ (ctxOfE (glat t (pstg s t P h i))) A c) = pTr hM₀ s t P h hP i b
  | s, _, [], h, _, i, _, _, b => by
      change (⟨_, Term.collapse _ (Term.mono _ b)⟩ : Σ c, Term σ _ _ c) =
        ⟨_, Term.mono _ (Term.collapse _ b)⟩
      rw [Term.collapse_mono (Ctx.collapses_boxIn_self hT (ctxOfE (glat s i)))
        (Ctx.collapses_boxIn_self hT _) _ (glat_le_of_eq h i)]
  | s, t, [c], h, _, i, _, _, b => by
      have hθ := ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)
      have hk : ModalSys.keepOnly = true := by simp [ModalSys.keepOnly, hT, hF]
      have hcs := Term.collapse_shift_same (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i)))
        (Ctx.collapses_boxIn_self hT (ctxOfE (glat s i)).boxIn) (Ctx.Le.refl _)
        (Ctx.shiftCollapseId_keepOnly hk (ctxOfE (glat s i))) b
      rw [Term.mono_refl] at hcs
      exact (Term.collapse_subst (Ctx.collapses_boxIn_self hT _)
        (Ctx.collapses_boxIn_self hT _) _ (Subst.ok_box hθ) (Subst.coh_box hθ hc) _ hθ hc
        (Subst.corr_box_self hT hθ) _).trans (sig_subst _ hθ hc hcs)
  | s, t, c :: c' :: P, h, _, _, _, _, _ =>
      collapse_pTrK hT (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _

/-- Keeping a witness's view along the empty path changes nothing. -/
theorem pTrXK_nil (s : GW hF M₀) (h : s.1 = nodeOf s.1 []) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (u : Term σ ((ctxOfE (glat s i)).kView (some x)) A a) :
    pTrXK hM₀ s s [] h i x hx u = ⟨_, u⟩ := by
  change (⟨_, Term.mono (Ctx.Le.refl _) u⟩ :
    Σ b, Term σ ((ctxOfE (glat s i)).kView (some x)) A b) = _
  rw [Term.mono_refl]

variable (hM₀) in
/-- ⭐The first edge's translation of a witness's view, kept (`pTrX`'s step). -/
noncomputable def eTrKX (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ)
    (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {A : VarType} {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).kView (some x)) A a) :
    Σ b' : Ann A, Term σ ((ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))).kView
      (some (wit (stepW s c hb) x))) A b' :=
  ⟨_, Term.subst (eIdx (fmapL hF M₀ (c :: s.1)))
    ((eS σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i)))
      (fmapL hF M₀ (c :: s.1))).dia (.step x .keep) (wit (stepW s c hb) x))
    (Subst.ok_dia (ok_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
      (Ctx.exists_keep_dia hF hx)
      ((coh_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
        (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)))
    (Subst.coh_dia (ok_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
      (coh_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
      (Ctx.exists_keep_dia hF hx))
    (Term.shift (Ctx.shifts_diaIn_keep hF _ x) u)⟩

/-- ⭐The kept translation commutes with `dkeep`'s shift. -/
theorem eTrK_dkeep (s : GW hF M₀) (c : ℕ) (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    (⟨_, .boxtm (eTrK hM₀ s c hb i (.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
        (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x) u))).2⟩ :
        Σ b', Term σ (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i)))
          (.VTypeBox (.VTypeDia A)) b') =
      ⟨_, .boxtm (.diatm (.step (wit (stepW s c hb) x) .keep)
        (Ctx.exists_keep_dia hF (wit_ref hM₀ hb i hx))
        (Term.shift (Ctx.shifts_diaIn_keep hF _ (wit (stepW s c hb) x))
          (eTrKX hM₀ s c hb i x hx u).2))⟩ := by
  have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
  have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i)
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

/-- ⭐Translating along a path commutes with applying a definable map. -/
theorem pTr_applyG {A C : VarType} (g : GFunc σ A C) : ∀ (s t : GW hF M₀) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (hP : PathOk P) (i : ℕ) {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView none) A a),
    pTr hM₀ s t P h hP i (Canon.applyG g b).2 = Canon.applyG g (pTr hM₀ s t P h hP i b).2
  | _, _, [], _, hP, i, _, b => by
      simp only [pTr]
      rw [Canon.applyG_mono, Canon.applyG_collapse]
  | _, _, [_], _, _, _, _, b => (Canon.applyG_subst g _ _ _ b).symm
  | s, t, c :: c' :: P, h, _, i, _, b => by
      have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      refine (pTr_sigma hM₀ _ t (c' :: P) h (pathOk_cons) _
        ((sig_subst _ (Subst.ok_box hθ) (Subst.coh_box hθ hc)
          (Canon.applyG_shift g (Ctx.shifts_boxIn_boxIn hF _) b).symm).trans
          (Canon.applyG_subst g _ (Subst.ok_box hθ) (Subst.coh_box hθ hc) _).symm)).trans ?_
      exact pTr_applyG g (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons) _ _

/-- ⭐Translating a witness's view along a path commutes with applying a definable map. -/
theorem pTrX_applyG {A C : VarType} (g : GFunc σ A C) : ∀ (s t : GW hF M₀) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) (hm : InExt s t P h x)
    {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).kView (some x)) A a),
    pTrX hM₀ s t P h i x hx hm (Canon.applyG g u).2 =
      Canon.applyG g (pTrX hM₀ s t P h i x hx hm u).2
  | _, _, [], _, _, _, _, hm, _, _ => hm.elim
  | _, _, [_], _, _, _, _, _, _, u => (Canon.applyG_subst g _ _ _ u).symm
  | s, t, c :: c' :: P, h, i, x, hx, hm, _, u => by
      have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)
      have hok := Subst.ok_dia hθ (Ctx.exists_keep_dia hF hx) hw
      have hcoh := Subst.coh_dia hθ hc (Ctx.exists_keep_dia hF hx)
      refine (pTrX_sigma hM₀ _ t (c' :: P) h _ _ (wit_ref hM₀ (born_step h) i hx) hm
        ((sig_subst _ hok hcoh
          (Canon.applyG_shift g (Ctx.shifts_diaIn_keep hF _ x) u).symm).trans
          (Canon.applyG_subst g _ hok hcoh _).symm)).trans ?_
      exact pTrX_applyG g _ t (c' :: P) h _ _ _ hm _

theorem pTr_pair : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) {A C : VarType} {a₁ : Ann A} {a₂ : Ann C}
    (b : Term σ ((ctxOfE (glat s i)).kView none) A a₁)
    (d : Term σ ((ctxOfE (glat s i)).kView none) C a₂),
    pTr hM₀ s t P h hP i (.pair b d) =
      ⟨_, .pair (pTr hM₀ s t P h hP i b).2 (pTr hM₀ s t P h hP i d).2⟩
  | _, _, [], _, _, _, _, _, _, _, _, _ => rfl
  | _, _, [_], _, _, _, _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _, _, _, _ =>
      pTr_pair (stepW s c (born_step h)) t (c' :: P) h (pathOk_cons) _ _ _

theorem pTrX_pair : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (i : ℕ)
    (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (hm : InExt s t P h x) {A C : VarType} {a₁ : Ann A} {a₂ : Ann C}
    (b : Term σ ((ctxOfE (glat s i)).kView (some x)) A a₁)
    (d : Term σ ((ctxOfE (glat s i)).kView (some x)) C a₂),
    pTrX hM₀ s t P h i x hx hm (.pair b d) =
      ⟨_, .pair (pTrX hM₀ s t P h i x hx hm b).2 (pTrX hM₀ s t P h i x hx hm d).2⟩
  | _, _, [], _, _, _, _, hm, _, _, _, _, _, _ => hm.elim
  | _, _, [_], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, hm, _, _, _, _, _, _ =>
      pTrX_pair (stepW s c (born_step h)) t (c' :: P) h _ _ _ hm _ _

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- Keeping a `□` view's term into the kept witness's view is weakening its kept translation. -/
theorem subst_dia_shift_mono {Γ Δ : Ctx} {ι : VarSymb → VarSymb} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ.boxIn θ) (hc : Subst.Coh ι Γ.boxIn θ) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (hw : (θ.at (.step x .keep)).idxAlong [] = ι (.step x .keep)) {A : VarType} {a : Ann A}
    (b : Term σ Γ.boxIn A a) :
    Term.subst ι (θ.dia (.step x .keep) (ι (.step x .keep)))
        (Subst.ok_dia hθ (Ctx.exists_keep_dia hF hx) hw)
        (Subst.coh_dia hθ hc (Ctx.exists_keep_dia hF hx))
        (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) (Term.mono (Ctx.le_boxIn_diaIn Γ x) b)) =
      Term.mono (Ctx.le_boxIn_diaIn Δ (ι (.step x .keep)))
        (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
          (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b)) := by
  rw [Term.shift_mono (Ctx.shifts_boxIn_boxIn hF Γ) (Ctx.shifts_diaIn_keep hF Γ x)
    (Ctx.le_boxIn_diaIn Γ x) (Ctx.le_boxIn_diaIn Γ.boxIn (.step x .keep)) b]
  exact Canon.Term.subst_dia_mono θ hθ hc (Ctx.exists_keep_dia hF hx) hw _

/-- ⭐A witness's translation agrees with the plain one on the `□` view. -/
theorem pTrX_box : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (hm : InExt s t P h x) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView none) A a),
    pTrX hM₀ s t P h i x hx hm (Term.mono (Ctx.le_boxIn_diaIn _ x) b) = pTr hM₀ s t P h hP i b
  | _, _, [], _, _, _, _, _, hm, _, _, _ => hm.elim
  | _, _, [_], _, _, _, _, _, _, _, _, b => congrArg (Sigma.mk _) (Term.subst_mono _ _ _ _ b)
  | s, t, c :: c' :: P, h, _, i, x, hx, hm, _, _, b => by
      have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)
      simp only [pTr, pTrX]
      exact (pTrX_sigma hM₀ _ t (c' :: P) h _ _ (wit_ref hM₀ (born_step h) i hx) hm
        (congrArg (Sigma.mk _) (subst_dia_shift_mono (hF := hF) _ hθ hc hx hw b))).trans
        (pTrX_box _ t (c' :: P) h (pathOk_cons) _ _ _ hm _)

/-- ⭐A witness's kept translation of a `□` view's term is its kept translation, weakened into the
    kept witness's view. -/
theorem pTrXK_box : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (i : ℕ)
    (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType}
    {a : Ann A} (b : Term σ ((ctxOfE (glat s i)).kView none) A a),
    pTrXK hM₀ s t P h i x hx (Term.mono (Ctx.le_boxIn_diaIn _ x) b) =
      ⟨_, Term.mono (Ctx.le_boxIn_diaIn _ (kw s t P h x)) (pTrK hM₀ s t P h i b).2⟩
  | _, _, [], _, _, _, _, _, _, b => by
      change (⟨_, Term.mono _ (Term.mono _ b)⟩ : Σ c, Term σ _ _ c) =
        ⟨_, Term.mono _ (Term.mono _ b)⟩
      rw [Term.mono_mono, Term.mono_mono]
  | _, t, [c], h, i, x, hx, _, _, b => by
      have hθ := ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)
      exact congrArg (Sigma.mk _) (subst_dia_shift_mono (hF := hF) _ hθ hc hx hw b)
  | s, t, c :: c' :: P, h, i, x, hx, _, _, b => by
      have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)
      simp only [pTrXK, pTrK]
      exact (pTrXK_sigma hM₀ _ t (c' :: P) h _ _ (wit_ref hM₀ (born_step h) i hx)
        (congrArg (Sigma.mk _) (subst_dia_shift_mono (hF := hF) _ hθ hc hx hw b))).trans
        (pTrXK_box _ t (c' :: P) h _ _ _ _)

/-- Keeping a witness's view along a path commutes with applying a definable map. -/
theorem pTrXK_applyG {A C : VarType} (g : GFunc σ A C) : ∀ (s t : GW hF M₀) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).kView (some x)) A a),
    pTrXK hM₀ s t P h i x hx (Canon.applyG g u).2 =
      Canon.applyG g (pTrXK hM₀ s t P h i x hx u).2
  | _, _, [], _, _, _, _, _, u => (Canon.applyG_mono g _ u).symm
  | _, t, [c], h, i, x, hx, _, u => by
      have hθ := ok_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ ⟨c, h⟩ i)
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)
      have hok := Subst.ok_dia hθ (Ctx.exists_keep_dia hF hx) hw
      have hcoh := Subst.coh_dia hθ hc (Ctx.exists_keep_dia hF hx)
      exact (sig_subst _ hok hcoh
        (Canon.applyG_shift g (Ctx.shifts_diaIn_keep hF _ x) u).symm).trans
        (Canon.applyG_subst g _ hok hcoh _).symm
  | s, t, c :: c' :: P, h, i, x, hx, _, u => by
      have hθ := ok_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hc := coh_eS_kView (gentOk_box hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
      have hw := hc (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)
      have hok := Subst.ok_dia hθ (Ctx.exists_keep_dia hF hx) hw
      have hcoh := Subst.coh_dia hθ hc (Ctx.exists_keep_dia hF hx)
      refine (pTrXK_sigma hM₀ _ t (c' :: P) h _ _ (wit_ref hM₀ (born_step h) i hx)
        ((sig_subst _ hok hcoh
          (Canon.applyG_shift g (Ctx.shifts_diaIn_keep hF _ x) u).symm).trans
          (Canon.applyG_subst g _ hok hcoh _).symm)).trans ?_
      exact pTrXK_applyG g _ t (c' :: P) h _ _ _ _

theorem pTrXK_pair : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (i : ℕ)
    (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {A C : VarType} {a₁ : Ann A} {a₂ : Ann C}
    (b : Term σ ((ctxOfE (glat s i)).kView (some x)) A a₁)
    (d : Term σ ((ctxOfE (glat s i)).kView (some x)) C a₂),
    pTrXK hM₀ s t P h i x hx (.pair b d) =
      ⟨_, .pair (pTrXK hM₀ s t P h i x hx b).2 (pTrXK hM₀ s t P h i x hx d).2⟩
  | _, _, [], _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, [_], _, _, _, _, _, _, _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _, _, _, _, _, _, _ =>
      pTrXK_pair (stepW s c (born_step h)) t (c' :: P) h _ _ _ _ _

/-! ## Keeping an η-expansion -/

omit [ModalSys.NoArrowWit] [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- Keeping an η-expanded address is the η-expansion of its kept item, inside `□`. -/
theorem applyG_keep_eta {Γ : Ctx} : ∀ {T : VarType} (hk : T.keepable = true) (r : VarSymb)
    (h : Γ.ref r = some T),
    Canon.applyG (GFunc.keep (σ := σ) hF hk) (Term.eta r T h) =
      ⟨_, .boxtm (Term.eta (.step r .keep) T (Ctx.ref_keep_of' hF h hk))⟩
  | .VTypeBox B, _, r, h =>
      sig_boxtm (sig_boxtm ((Term.shift_eta (Ctx.shifts_boxIn_boxIn hF Γ) r.inner B
        (Ctx.ref_inner h)).trans (Term.eta_congr (VarSymb.inner_shift_zero r) B _ _)))
  | .VTypeDia B, _, r, h =>
      sig_boxtm (sig_diatm ((Term.shift_eta (Ctx.shifts_diaIn_keep hF Γ r) r.content B
        (Ctx.ref_diaIn_content h)).trans
          (Term.eta_congr (VarSymb.shift_content_zero r) B _ _)))
  | .Var, hk, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeOne, hk, _, _ => (Bool.false_ne_true hk).elim
  | .VTypeProd _ _, hk, _, _ => (Bool.false_ne_true hk).elim

end GArrow

end V12M
