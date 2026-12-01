import QML.QML_v12m_GCanonPath
import QML.QML_v12m_Completeness

/-!
# QML v12m — the growing tree with arrow witnesses: translating along paths

The path layer of the model for K4 and KD4 with `◇⁰` (docs §12.57, step 4; decided: a parallel
layer along `eSW`, merged at the clean-up).  With arrow witnesses T is off, so paths are
nonempty, and every edge is a `□`-edge (`lkd_none`), whose transfer is along `eSW` at the limit's
item and witness maps (`gltrW`).

* `pTrA`, `pTrWA`: a `□` view's term and formula translated along a path — along the last edge by
  `eSW`, along `c :: P` kept by 4's shift and translated by the first edge's `□`-lift, then along
  `P` (as `pTr`, `pTrW`).
* ⭐`awt`: **the arrow witness at a path's end** — the last edge's witness root for the witness
  kept along the rest (`witA`, which is `wit`, `witA_eq`).
* ⭐`pTrXA`: a `◇_x` body translated along a path into the end's arrow view `optIn (awt …)` —
  kept along all but the last edge (as `pTrXK`), then the `◇` view taken into the `□` view with
  `x` opened (`le_diaIn_boxIn_optIn`) and translated by the last edge (`Subst.optIn`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- With 4 on, arrow witnesses leave T off. -/
theorem ModalSys.T_false_of_arrowWit (hF : ModalSys.Four = true)
    (hwa : ModalSys.arrowWit = true) : ModalSys.T = false := by
  obtain ⟨hO, hk⟩ := ModalSys.arrowWit_iff.mp hwa
  cases hT : ModalSys.T
  · rfl
  · simp [ModalSys.keepOpt, ModalSys.keepOnly, hO, hF, hT] at hk

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀)

/-- With arrow witnesses, paths are nonempty. -/
theorem PathOk.ne_nil_of_arrowWit (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {P : List ℕ} (hP : PathOk P) : P ≠ [] := fun he => by
  subst he
  have := hP.T_of_nil
  rw [ModalSys.T_false_of_arrowWit hF hwa] at this
  cases this

/-- The edge substitution with witnesses sends each witness to a witness root: no optional
    values. -/
instance (Δ : Ctx) (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) : (eSW σ Δ g fw).NoOptVal :=
  ⟨fun _ => Or.inl rfl⟩

include hwa hM₀ in
/-- The edge into `t` from its parent, along `eSW`, is ok at a stage of the parent. -/
theorem okA {s t : GW hF M₀} (h : GCh hF M₀ s t) (i : ℕ) :
    Subst.Ok (ctxOfE (glat s i)).boxIn
      (eSW σ (ctxOfE (glat t (glstg s t i))) (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)) :=
  ok_eSW (gentOk_box hM₀ h i) (gwitOk hM₀ h (lkd_none hM₀ hwa h) i)

include hwa hM₀ in
theorem cohA {s t : GW hF M₀} (h : GCh hF M₀ s t) (i : ℕ) :
    Subst.Coh (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)) (ctxOfE (glat s i)).boxIn
      (eSW σ (ctxOfE (glat t (glstg s t i))) (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)) :=
  coh_eSW (gentOk_box hM₀ h i) (gwitOk hM₀ h (lkd_none hM₀ hwa h) i)

include hwa in
/-- With arrow witnesses, a possible address is a witness of the `□` view. -/
theorem boxIn_wit_of {Γ : Ctx} {x : VarSymb} {X : VarType} (hx : Γ.ref x = some (.VTypeDia X)) :
    Γ.boxIn.wit x = some X :=
  Ctx.boxIn_wit.mpr ⟨(ModalSys.arrowWit_iff.mp hwa).1, (ModalSys.arrowWit_iff.mp hwa).2, hx⟩

/-! ## Translating a `□` view along a path -/

/-- ⭐**A `□` view's term translated along a path**, every edge along `eSW` (`pTr`'s steps). -/
noncomputable def pTrA :
    (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) → PathOk P → (i : ℕ) →
    {A : VarType} → {a : Ann A} → Term σ (ctxOfE (glat s i)).boxIn A a →
      Σ b : Ann A, Term σ (ctxOfE (glat t (pstg s t P h i))) A b
  | _, _, [], _, hP, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, _, _, b =>
      ⟨_, Term.subst (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1))
        (eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1))
        (okA hwa hM₀ ⟨c, h⟩ i) (cohA hwa hM₀ ⟨c, h⟩ i) b⟩
  | s, t, c :: c' :: P, h, _, i, _, _, b =>
      pTrA (stepW s c (born_step h)) t (c' :: P) h pathOk_cons
        (glstg s (stepW s c (born_step h)) i)
        (Term.subst (eIdxW (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1)))
          (eSW σ (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1))).box
          (Subst.ok_box (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
          (Subst.coh_box (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
          (Term.shift (Ctx.shifts_boxIn_boxIn hF _) b))

/-- ⭐**A `□` view's formula translated along a path**, every edge along `eSW` (`pTrW`'s
    steps). -/
noncomputable def pTrWA :
    (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) → PathOk P → (i : ℕ) →
    WFF σ (ctxOfE (glat s i)).boxIn 0 → WFF σ (ctxOfE (glat t (pstg s t P h i))) 0
  | _, _, [], _, hP, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, φ =>
      WFF.subst (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1))
        (eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1))
        (okA hwa hM₀ ⟨c, h⟩ i) (cohA hwa hM₀ ⟨c, h⟩ i) Ctx.NoSlots.slots Ctx.NoSlots.slots φ
  | s, t, c :: c' :: P, h, _, i, φ =>
      pTrWA (stepW s c (born_step h)) t (c' :: P) h pathOk_cons
        (glstg s (stepW s c (born_step h)) i)
        (WFF.subst (eIdxW (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1)))
          (eSW σ (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1))).box
          (Subst.ok_box (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
          (Subst.coh_box (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i))
          Ctx.NoSlots.slots Ctx.NoSlots.slots
          (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) Ctx.NoSlots.slots φ))

/-! ## Witnesses along a path -/

variable (hF M₀) in
/-- The witness an edge keeps `x` as, by the edge's index map with witnesses (it is `wit`,
    `witA_eq`). -/
noncomputable def witA (w : GW hF M₀) (x : VarSymb) : VarSymb :=
  eIdxW (fmapL hF M₀ w.1) (fwitL hF M₀ w.1) (.step x .keep)

theorem witA_eq (w : GW hF M₀) {x : VarSymb} (hx : PPath x.path) :
    witA hF M₀ w x = wit w x :=
  (eIdxW_item _ _ hx rfl (by decide) []).trans (eIdx_item _ hx rfl []).symm

include hM₀ in
/-- The kept witness of a declared possible address is declared at the next world. -/
theorem witA_ref {s : GW hF M₀} {c : ℕ} (hb : GBorn hF M₀ (c :: s.1)) (i : ℕ) {x : VarSymb}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) :
    ∃ Z, (ctxOfE (glat (stepW s c hb) (glstg s (stepW s c hb) i))).ref
      (witA hF M₀ (stepW s c hb) x) = some (.VTypeDia Z) := by
  obtain ⟨X, hX⟩ := hx
  rw [witA_eq _ (reach_ppathC inferInstance hX).1]
  exact wit_ref hM₀ hb i ⟨X, hX⟩

/-- ⭐**The arrow witness at a path's end**: along the last edge, its witness root for the
    witness kept along the rest. -/
noncomputable def awt : (s t : GW hF M₀) → (P : List ℕ) → t.1 = nodeOf s.1 P → VarSymb → VarSymb
  | _, _, [], _, x => x
  | _, t, [_], _, x => eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) x
  | s, t, c :: c' :: P, h, x =>
      awt (stepW s c (born_step h)) t (c' :: P) h (witA hF M₀ (stepW s c (born_step h)) x)

/-- ⭐**A `◇_x` body translated along a path into the end's arrow view**: along `c :: P` kept
    (`four_dia`'s shift) and translated by the first edge's `◇`-lift at `x.keep` (`pTrXK`'s
    steps); along the last edge, the `◇` view into the `□` view with `x` opened
    (`le_diaIn_boxIn_optIn`), then the edge opened at the witness root (`Subst.optIn`). -/
noncomputable def pTrXA :
    (s t : GW hF M₀) → (P : List ℕ) → (h : t.1 = nodeOf s.1 P) → PathOk P → (i : ℕ) →
    (x : VarSymb) → (∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) →
    {A : VarType} → {a : Ann A} → Term σ ((ctxOfE (glat s i)).diaIn x) A a →
      Σ b : Ann A, Term σ ((ctxOfE (glat t (pstg s t P h i))).optIn (awt s t P h x)) A b
  | _, _, [], _, hP, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, x, hx, _, _, u =>
      ⟨_, Term.subst (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1))
        ((eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)).optIn x
          (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) x))
        (Subst.ok_optIn (okA hwa hM₀ ⟨c, h⟩ i) (ModalSys.arrowWit_iff.mp hwa).1
          (boxIn_wit_of hwa hx.choose_spec)
          ((cohA hwa hM₀ ⟨c, h⟩ i).wit (ModalSys.arrowWit_iff.mp hwa).1 x _
            (boxIn_wit_of hwa hx.choose_spec) [] (WitE.lands_nil rfl) (by up_free)) rfl)
        (Subst.coh_optIn (okA hwa hM₀ ⟨c, h⟩ i) (cohA hwa hM₀ ⟨c, h⟩ i)
          (ModalSys.arrowWit_iff.mp hwa).1 (boxIn_wit_of hwa hx.choose_spec) rfl)
        (Term.mono (Ctx.le_diaIn_boxIn_optIn' (ModalSys.arrowWit_iff.mp hwa).1 hx
          (ModalSys.arrowWit_iff.mp hwa).2) u)⟩
  | s, t, c :: c' :: P, h, _, i, x, hx, _, _, u =>
      pTrXA (stepW s c (born_step h)) t (c' :: P) h pathOk_cons
        (glstg s (stepW s c (born_step h)) i)
        (witA hF M₀ (stepW s c (born_step h)) x) (witA_ref hM₀ (born_step h) i hx)
        (Term.subst (eIdxW (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1)))
          ((eSW σ (ctxOfE (glat (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)))
            (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1))).dia (.step x .keep)
            (witA hF M₀ (stepW s c (born_step h)) x))
          (Subst.ok_dia (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (Ctx.exists_keep_dia hF hx)
            ((cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
              (.step x .keep) _ (Ctx.exists_keep_dia hF hx).choose_spec [] (by up_free)))
          (Subst.coh_dia (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (cohA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)
            (Ctx.exists_keep_dia hF hx))
          (Term.shift (Ctx.shifts_diaIn_keep hF _ x) u))

/-! ## Later stages -/

theorem pTrA_sigma (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) {A : VarType} {a a' : Ann A} {u : Term σ (ctxOfE (glat s i)).boxIn A a}
    {u' : Term σ (ctxOfE (glat s i)).boxIn A a'}
    (e : (⟨a, u⟩ : Σ b : Ann A, Term σ (ctxOfE (glat s i)).boxIn A b) = ⟨a', u'⟩) :
    pTrA hwa hM₀ s t P h hP i u = pTrA hwa hM₀ s t P h hP i u' := by
  cases e
  rfl

omit [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- The `□`-lift of an edge substitution with witnesses, weakened, is the lift into the larger
    context. -/
theorem sim_box_eSW_mono {l : List Entry} {Δ Δ' : Ctx} (h : Δ.Le Δ')
    {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ} (hg : EntOk (ctxOfE l).boxIn Δ g) :
    Subst.Sim (ctxOfE l).boxIn.boxIn ((eSW σ Δ g fw).box.mono h.boxIn) ((eSW σ Δ' g fw).box) := by
  refine Subst.sim_of ?_ fun _ z Z hz => ?_
  · intro v T _ hv
    match v with
    | .step u .box =>
        change SubE.Sim T (((eSW σ Δ g fw).at u).unbox.mono h.boxIn)
          ((eSW σ Δ' g fw).at u).unbox
        rw [eSW_at, eSW_at, ← eS_mono_at (k := none) h hg kindOk_none u (Ctx.boxIn_step_box hv),
          Subst.at_mono,
          SubE.unbox_mono]
        exact .refl _
    | .step u .keep =>
        change SubE.Sim T (((eSW σ Δ g fw).at u).keepE.mono h.boxIn)
          ((eSW σ Δ' g fw).at u).keepE
        rw [eSW_at, eSW_at, ← eS_mono_at (k := none) h hg kindOk_none u (Ctx.boxIn_keep hv).2.1,
          Subst.at_mono, SubE.keepE_mono]
        exact .refl _
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv
  · change WitE.Sim Z (WitE.mono h.boxIn ((eSW σ Δ g fw).at z).toWit)
      ((eSW σ Δ' g fw).at z).toWit
    rw [eSW_at, eSW_at, ← eS_mono_at (k := none) h hg kindOk_none z (Ctx.boxIn_wit.mp hz).2.2,
      Subst.at_mono,
      SubE.toWit_mono]
    exact .refl _

/-- ⭐**Translating a later stage is weakening the translation** (`pTr_mono`). -/
theorem pTrA_mono :
    ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P) {i i' : ℕ}
      (hii : i ≤ i') {A : VarType} {a : Ann A} (b : Term σ (ctxOfE (glat s i)).boxIn A a),
      (⟨_, Term.mono (gle hM₀ t (pstg_monotone hM₀ s t P h hii))
          (pTrA hwa hM₀ s t P h hP i b).2⟩ : Σ c, Term σ (ctxOfE (glat t (pstg s t P h i'))) A c) =
        pTrA hwa hM₀ s t P h hP i' (Term.mono (gle hM₀ s hii).boxIn b)
  | _, _, [], _, hP, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, i', hii, _, _, b => by
      change (⟨_, Term.mono _ (Term.subst _ _ _ _ b)⟩ : Σ c, Term σ _ _ c) =
        ⟨_, Term.subst _ _ _ _ (Term.mono _ b)⟩
      rw [Term.mono_subst, Term.subst_mono]
      exact Term.subst_congr _ _ _ _ _ _
        (sim_eSW_mono _ (gentOk_box hM₀ ⟨c, h⟩ i)).ty b
  | s, t, c :: c' :: P, h, _, i, i', hii, _, _, b => by
      have hw := born_step h
      have hg := glstg_monotone hM₀ (t := stepW s c hw) ⟨c, rfl⟩ hii
      refine (pTrA_mono (stepW s c hw) t (c' :: P) h pathOk_cons hg _).trans ?_
      simp only [pTrA]
      refine pTrA_sigma hwa hM₀ _ _ _ _ _ _ ?_
      rw [Term.mono_subst, Term.shift_mono (Ctx.shifts_boxIn_boxIn hF _)
        (Ctx.shifts_boxIn_boxIn hF _) (gle hM₀ s hii).boxIn (gle hM₀ s hii).boxIn.boxIn,
        Term.subst_mono]
      refine Term.subst_congr _ _ _ _ _ _ ?_ _
      exact (sim_box_eSW_mono (gle hM₀ (stepW s c hw) hg)
        (gentOk_box hM₀ (t := stepW s c hw) ⟨c, rfl⟩ i)).ty

/-! ## Formulas along a path -/

theorem size_pTrWA [ModalSys.UpOff]
    : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (φ : WFF σ (ctxOfE (glat s i)).boxIn 0),
    (pTrWA hwa hM₀ s t P h hP i φ).size = φ.size
  | _, _, [], _, hP, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _ => WFF.size_subst _ _ _ _ _ _
  | s, t, c :: c' :: P, h, _, _, φ =>
      (size_pTrWA (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _).trans
        ((WFF.size_subst _ _ _ _ _ _).trans (WFF.size_shift _ _ φ))

/-- ⭐**What is necessary is translated into every descendant**: `four_box`, then the first
    edge's transfer along `eSW`, then the rest of the path. -/
theorem box_mem_pathA : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P)
    (hP : PathOk P) (i : ℕ) (φ : WFF σ (ctxOfE (glat s i)).boxIn 0), .box φ ∈ (gw hM₀ s).M i →
    pTrWA hwa hM₀ s t P h hP i φ ∈ (gw hM₀ t).M (pstg s t P h i)
  | _, _, [], _, hP, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [c], h, _, i, φ, hφ => gltrW hM₀ ⟨c, h⟩ (lkd_none hM₀ hwa ⟨c, h⟩) i φ hφ
  | s, t, c :: c' :: P, h, _, i, φ, hφ => by
      have h4 : WFF.box (.box (WFF.shift (Ctx.shifts_boxIn_boxIn hF _) Ctx.NoSlots.slots φ)) ∈
          (gw hM₀ s).M i :=
        BWorld.mem_of_provable (Δ := [.box φ])
          (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hφ)
          ⟨Proof.four_box hF (Proof.lookup List.mem_cons_self)⟩
      exact box_mem_pathA (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _
        (gltrW hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩
          (lkd_none hM₀ hwa (t := stepW s c (born_step h)) ⟨c, rfl⟩) i _ h4)

theorem pTrWA_neg : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (χ : WFF σ (ctxOfE (glat s i)).boxIn 0),
    pTrWA hwa hM₀ s t P h hP i χ.neg = (pTrWA hwa hM₀ s t P h hP i χ).neg
  | _, _, [], _, hP, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _ => rfl
  | s, t, c :: c' :: P, h, _, _, _ =>
      pTrWA_neg (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _ _

/-- ⭐**The translation of an arrow witness's formula is one**, its body of the same size. -/
theorem pTrWA_arrow [ModalSys.UpOff]
    : ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (hO : ModalSys.Opt = true) (y : VarSymb)
    (hy : ∃ X, (ctxOfE (glat s i)).boxIn.witK .arrow y = some X)
    (ψ : WFF σ ((ctxOfE (glat s i)).boxIn.optIn y) 0),
    ∃ (y' : VarSymb) (hy' : ∃ X, (ctxOfE (glat t (pstg s t P h i))).witK .arrow y' = some X)
      (ψ' : WFF σ ((ctxOfE (glat t (pstg s t P h i))).optIn y') 0),
      pTrWA hwa hM₀ s t P h hP i (.optx hO .arrow y hy ψ) = .optx hO .arrow y' hy' ψ' ∧
        ψ'.size = ψ.size
  | _, _, [], _, hP, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, _, [_], _, _, _, _, _, _, _ => ⟨_, _, _, rfl, WFF.size_subst _ _ _ _ _ _⟩
  | s, t, c :: c' :: P, h, _, i, hO, y, hy, ψ => by
      obtain ⟨X, hX⟩ := id hy
      simp only [pTrWA]
      rw [show WFF.shift (Ctx.shifts_boxIn_boxIn hF _) Ctx.NoSlots.slots (.optx hO .arrow y hy ψ) =
        .optx hO .arrow _ _ _ from rfl]
      rw [WFF.subst_optx_wit _ _ _ _ _ _ hO _ _ _ (by
        exact Subst.NoOptVal.isWit
          (Subst.ok_box (okA hwa hM₀ (t := stepW s c (born_step h)) ⟨c, rfl⟩ i)) hO
          ((Ctx.shifts_boxIn_boxIn hF _).wit y X hX))]
      obtain ⟨y', hy', ψ', e, hs⟩ := pTrWA_arrow (stepW s c (born_step h)) t (c' :: P) h
        pathOk_cons _ hO _ _ _
      exact ⟨y', hy', ψ', e, hs.trans ((WFF.size_subst _ _ _ _ _ _).trans (WFF.size_shift _ _ ψ))⟩

/-! ## `◇` bodies at later stages -/

theorem pTrXA_sigma (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (i : ℕ) (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    {A : VarType} {a a' : Ann A} {u : Term σ ((ctxOfE (glat s i)).diaIn x) A a}
    {u' : Term σ ((ctxOfE (glat s i)).diaIn x) A a'}
    (e : (⟨a, u⟩ : Σ b : Ann A, Term σ ((ctxOfE (glat s i)).diaIn x) A b) = ⟨a', u'⟩) :
    pTrXA hwa hM₀ s t P h hP i x hx u = pTrXA hwa hM₀ s t P h hP i x hx u' := by
  cases e
  rfl

/-- Two substitutions agreeing up to η on a larger context agree on a term of a smaller one. -/
theorem term_subst_congr_le {ι ι' : VarSymb → VarSymb} {Γ Γ' Δ : Ctx} (hle : Γ.Le Γ')
    (θ θ' : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Γ θ') (hc : Subst.Coh ι Γ θ)
    (hc' : Subst.Coh ι' Γ θ') (hs : Subst.SimT Γ' θ θ') {T : VarType} {a : Ann T}
    (b : Term σ Γ T a) :
    (⟨_, Term.subst ι θ hθ hc b⟩ : Σ c, Term σ Δ T c) = ⟨_, Term.subst ι' θ' hθ' hc' b⟩ :=
  Term.subst_congr θ θ' hθ hθ' hc hc' (fun v U hv => hs v U (hle.ref hv)) b

/-- ⭐**A `◇_x` body translated at a later stage is the translation weakened.** -/
theorem pTrXA_mono :
    ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P) {i i' : ℕ}
      (hii : i ≤ i') (x : VarSymb) (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
      {A : VarType} {a : Ann A} (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a),
      (⟨_, Term.mono ((gle hM₀ t (pstg_monotone hM₀ s t P h hii)).optIn _)
          (pTrXA hwa hM₀ s t P h hP i x hx b).2⟩ :
          Σ c, Term σ ((ctxOfE (glat t (pstg s t P h i'))).optIn (awt s t P h x)) A c) =
        pTrXA hwa hM₀ s t P h hP i' x (hx.imp fun _ e => (gle hM₀ s hii).ref e)
          (Term.mono ((gle hM₀ s hii).diaIn x) b)
  | _, _, [], _, hP, _, _, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | s, t, [c], h, _, i, i', hii, x, hx, _, _, b => by
      have hO := (ModalSys.arrowWit_iff.mp hwa).1
      have hwx := boxIn_wit_of hwa hx.choose_spec
      have hg := gle hM₀ t (glstg_monotone hM₀ ⟨c, h⟩ hii)
      have hok := okA hwa hM₀ ⟨c, h⟩ i
      have hcoh := cohA hwa hM₀ ⟨c, h⟩ i
      have hw := hcoh.wit hO x _ hwx [] (WitE.lands_nil rfl) (by up_free)
      change (⟨_, Term.mono _ (Term.subst _ _ _ _ (Term.mono _ b))⟩ : Σ c, Term σ _ _ c) =
        ⟨_, Term.subst _ _ _ _ (Term.mono _ (Term.mono _ b))⟩
      rw [Term.mono_subst, Term.mono_mono, Term.subst_mono, Term.subst_mono]
      refine (term_subst_congr_le
        (Ctx.le_diaIn_boxIn_optIn' hO hx (ModalSys.arrowWit_iff.mp hwa).2) _
        (((eSW σ _ (fmapL hF M₀ t.1) (fwitL hF M₀ t.1)).mono hg).optIn x _) _
        ((Subst.ok_optIn (Subst.ok_mono hok hg) hO hwx hw rfl).restrict
          (Ctx.le_diaIn_boxIn_optIn' hO hx (ModalSys.arrowWit_iff.mp hwa).2)) _
        ((Subst.coh_optIn (Subst.ok_mono hok hg) (Subst.coh_mono hcoh hg) hO hwx rfl).restrict
          (Ctx.le_diaIn_boxIn_optIn' hO hx (ModalSys.arrowWit_iff.mp hwa).2))
        (Subst.sim_optIn_mono _ hg x _).ty b).trans ?_
      exact term_subst_congr_le
        (Ctx.le_diaIn_boxIn_optIn' hO hx (ModalSys.arrowWit_iff.mp hwa).2) _ _ _ _ _ _
        (Subst.sim_optIn (sim_eSW_mono hg (gentOk_box hM₀ ⟨c, h⟩ i)) hO hwx hw).ty b
  | s, t, c :: c' :: P, h, _, i, i', hii, x, hx, _, _, b => by
      have hb := born_step h
      have hg := glstg_monotone hM₀ (t := stepW s c hb) ⟨c, rfl⟩ hii
      refine (pTrXA_mono (stepW s c hb) t (c' :: P) h pathOk_cons hg _ _ _).trans ?_
      simp only [pTrXA]
      refine pTrXA_sigma hwa hM₀ _ _ _ _ _ _ _ _ ?_
      have hle := gle hM₀ (stepW s c hb) hg
      have hok := okA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
      have hcoh := cohA hwa hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i
      obtain ⟨Y, hY⟩ := Ctx.exists_keep_dia hF hx
      have hw := hcoh (.step x .keep) _ hY [] (by up_free)
      have hw' : (((eSW σ _ (fmapL hF M₀ (c :: s.1)) (fwitL hF M₀ (c :: s.1))).mono hle).at
          (.step x .keep)).idxAlong [] = witA hF M₀ (stepW s c hb) x := by
        rw [Subst.at_mono, SubE.idxAlong_mono]
        exact hw
      rw [Term.mono_subst, Term.shift_mono (Ctx.shifts_diaIn_keep hF _ x)
        (Ctx.shifts_diaIn_keep hF _ x) ((gle hM₀ s hii).diaIn x)
        ((gle hM₀ s hii).boxIn.diaIn (.step x .keep)), Term.subst_mono]
      refine (Term.subst_congr _ (((eSW σ _ (fmapL hF M₀ (c :: s.1))
          (fwitL hF M₀ (c :: s.1))).mono hle).dia (.step x .keep) (witA hF M₀ (stepW s c hb) x))
        _ (Subst.ok_dia (Subst.ok_mono hok hle) ⟨Y, hY⟩ hw') _
        (Subst.coh_dia (Subst.ok_mono hok hle) (Subst.coh_mono hcoh hle) ⟨Y, hY⟩)
        (fun v U hv => (Subst.sim_dia_mono _ hle (.step x .keep) _).ty v U hv) _).trans ?_
      exact Term.subst_congr _ _ _ _ _ _
        (Subst.sim_dia (sim_eSW_mono hle (gentOk_box hM₀ (t := stepW s c hb) ⟨c, rfl⟩ i))
          hw').ty _

end GArrow

end V12M
