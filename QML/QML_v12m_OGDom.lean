import QML.QML_v12m_GCanonPath
import QML.QML_v12m_BIdName

/-!
# QML v12m — the `◇⁰` model on the growing tree: raw objects and denotations

The end-state canonical model for 4 with T (docs §12.56, step 2c): no shapes, no `Here`, no
realisation.  As `GCanonDom`, with paths for arrows, and possible objects read by identity
presence:

* **Raw objects** (`OGRDom`): a necessary object has a value along each arrow, a possible object
  an extent and a value along each of its arrows; no tags.
* ⭐`ogden`: the denotation of a term.  `□b` along an arrow is `b` translated along the path
  (`pTr`), denoted at its end.  `◇_x b` has the arrows whose end has the witness kept along them
  (`kw`) identity-present (`OGMem`, by `BWorld.IdPres`); along such an arrow its content is `b`
  translated with the witness kept (`pTrXK`) and read at the end's identity name
  (`BWorld.IdName.readAt`) — the `Opt`-off model's realisation (`grealT`) replaced.
* It commutes with weakening (`ogden_mono`) and does not depend on the stage (`ogden_congr`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) (hM₀ : Theory.IsMCS M₀)

/-- A world as a staged theory. -/
noncomputable abbrev ogw (s : GW hF M₀) : BWorld σ := gnodeWorld hF hM₀ s.1 s.2

/-- ⭐**A path in a witness's canonical extent**: its end has the witness kept along it
    identity-present. -/
abbrev OGMem (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (x : VarSymb) : Prop :=
  BWorld.IdPres hT hO (ogw hM₀ t) (kw s t P h x)

/-- Raw objects of a type at a world: no shapes. -/
def OGRDom : VarType → GW hF M₀ → Type
  | .Var, s => (ogw hM₀ s).D
  | .VTypeOne, _ => PUnit
  | .VTypeProd A C, s => OGRDom A s × OGRDom C s
  | .VTypeBox A, s => (a : GAcc hF M₀ s) → OGRDom A a.1
  | .VTypeDia A, s => Σ E : Set (GAcc hF M₀ s), (a : E) → OGRDom A a.1.1

variable {hT hO hM₀} in
/-- The content of `◇_x b` along a member of its extent: `b` kept along the path (`pTrXK`), read
    at the end's identity name of the kept witness, at a stage past the name. -/
noncomputable def ogContent {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView (some x)) A a) :
    Σ c : Ann A, Term σ (ctxOfE (glat t (max (pstg s t P h i) hm.name.i₀))) A c :=
  hm.name.readAt (le_max_right _ _)
    (Term.mono (((ogw hM₀ t).le (le_max_left _ _)).diaIn _) (pTrXK hM₀ s t P h i x hx b).2)

/-- ⭐The denotation of a term at a world, computed at a stage containing its context. -/
noncomputable def ogden : {A : VarType} → {a : Ann A} → {Γ : Ctx} → (s : GW hF M₀) → (i : ℕ) →
    Γ.Le (ctxOfE (glat s i)) → Term σ Γ A a → OGRDom hM₀ A s
  | _, _, _, s, i, e, .var v hv => (ogw hM₀ s).cls i (.var v (e.ref hv))
  | _, _, _, s, i, e, .func f => (ogw hM₀ s).cls i (Term.mono e (.func f))
  | _, _, _, _, _, _, .unit => PUnit.unit
  | _, _, _, s, i, e, .pair t u => (ogden s i e t, ogden s i e u)
  | _, _, _, s, i, e, .boxtm b => fun a =>
      ogden a.1 (pstg s a.1 (pathOf a.2.down) (pathOf_eq a.2.down) i) (Ctx.Le.refl _)
        (pTr hM₀ s a.1 (pathOf a.2.down) (pathOf_eq a.2.down) (pathOf_ok a.2.down) i
          (Term.mono e.boxIn b)).2
  | _, _, _, s, _, e, .diatm x hx t =>
      ⟨{a | OGMem hT hO hM₀ s a.1 (pathOf a.2.down) (pathOf_eq a.2.down) x}, fun a =>
        ogden a.1.1 _ (Ctx.Le.refl _)
          (ogContent a.2 (hx.imp fun _ h => e.ref h) (Term.mono (e.diaIn x) t)).2⟩
  termination_by structural A => A

variable {hT hO hM₀}

theorem ogden_sigma {A : VarType} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) {p q : Σ b : Ann A, Term σ Γ A b} (h : p = q) :
    ogden hT hO hM₀ s i e p.2 = ogden hT hO hM₀ s i e q.2 := by
  subst h
  rfl

/-- A possible object is determined by its contents along its extent. -/
theorem og_pos_ext {s : GW hF M₀} {A : VarType} {E : Set (GAcc hF M₀ s)}
    {c c' : (a : E) → OGRDom hM₀ A a.1.1} (h : c = c') :
    (⟨E, c⟩ : OGRDom hM₀ (.VTypeDia A) s) = ⟨E, c'⟩ := by
  subst h
  rfl

theorem ogContent_sigma {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType}
    {p q : Σ a : Ann A, Term σ ((ctxOfE (glat s i)).kView (some x)) A a} (e : p = q) :
    ogContent hm hx p.2 = ogContent hm hx q.2 := by
  subst e
  rfl

/-- The denotation commutes with weakening. -/
theorem ogden_mono : ∀ {A : VarType} {a : Ann A} {Γ Γ' : Ctx} (h : Γ.Le Γ')
    (t : Term σ Γ A a) (s : GW hF M₀) (i : ℕ) (e : Γ'.Le (ctxOfE (glat s i))),
    ogden hT hO hM₀ s i e (Term.mono h t) = ogden hT hO hM₀ s i (h.trans e) t
  | _, _, _, _, _, .var _ _, _, _, _ => rfl
  | _, _, _, _, h, .func f, s, i, e => by
      change (ogw hM₀ s).cls i (Term.mono e (Term.mono h (.func f))) =
        (ogw hM₀ s).cls i (Term.mono (h.trans e) (.func f))
      rw [Term.mono_mono]
  | _, _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, h, .pair t u, s, i, e => Prod.ext (ogden_mono h t s i e) (ogden_mono h u s i e)
  | _, _, _, _, h, .boxtm t, s, i, e => funext fun a => by
      change ogden hT hO hM₀ s i e (.boxtm (Term.mono h.boxIn t)) a =
        ogden hT hO hM₀ s i (h.trans e) (.boxtm t) a
      simp only [ogden]
      rw [Term.mono_mono]
  | _, _, _, _, h, .diatm x hx t, s, i, e => by
      change ogden hT hO hM₀ s i e (.diatm x _ (Term.mono (h.diaIn x) t)) = _
      simp only [ogden]
      refine og_pos_ext (funext fun a => ?_)
      rw [Term.mono_mono]
  termination_by structural A => A

/-- Raising the stage of a kept view, read at the name, is weakening. -/
theorem ogContent_mono {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) {i i' : ℕ} (hii : i ≤ i')
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView (some x)) A a) :
    (⟨_, Term.mono (gle hM₀ t (max_le_max (pstg_monotone hM₀ s t P h hii) (le_refl _)))
        (ogContent hm hx b).2⟩ : Σ c, Term σ _ A c) =
      ogContent hm (hx.imp fun _ e => (gle hM₀ s hii).ref e)
        (Term.mono ((gle hM₀ s hii).kView (some x)) b) := by
  have hm' := max_le_max (pstg_monotone hM₀ s t P h hii) (le_refl hm.name.i₀)
  have e := pTrXK_mono hM₀ s t P h hii x hx b
  have rd : ∀ {q q' : Σ c : Ann A, Term σ (((ogw hM₀ t).ctx (max (pstg s t P h i')
        hm.name.i₀)).diaIn (kw s t P h x)) A c}, q = q' →
      hm.name.readAt (le_max_right _ _) q.2 = hm.name.readAt (le_max_right _ _) q'.2 :=
    fun e => by subst e; rfl
  have k2 : (⟨_, Term.mono (((ogw hM₀ t).le hm').diaIn _)
        (Term.mono (((ogw hM₀ t).le (le_max_left (pstg s t P h i) hm.name.i₀)).diaIn _)
          (pTrXK hM₀ s t P h i x hx b).2)⟩ :
        Σ c, Term σ (((ogw hM₀ t).ctx (max (pstg s t P h i') hm.name.i₀)).diaIn
          (kw s t P h x)) A c) =
      ⟨_, Term.mono (((ogw hM₀ t).le (le_max_left (pstg s t P h i') hm.name.i₀)).diaIn _)
        (pTrXK hM₀ s t P h i' x (hx.imp fun _ e => (gle hM₀ s hii).ref e)
          (Term.mono ((gle hM₀ s hii).kView (some x)) b)).2⟩ := by
    rw [← e, Term.mono_mono, Term.mono_mono]
  unfold ogContent
  exact (congrArg (Sigma.mk _) (BWorld.IdName.readAt_mono hm.name (le_max_right _ _)
    (le_max_right _ _) hm' _)).trans (rd k2)

/-- ⭐**The denotation does not depend on the stage it is computed at.** -/
theorem ogden_congr : ∀ {A : VarType} {a : Ann A} {Γ : Ctx} (t : Term σ Γ A a) (s : GW hF M₀)
    (i j : ℕ) (e : Γ.Le (ctxOfE (glat s i))) (e' : Γ.Le (ctxOfE (glat s j))),
    ogden hT hO hM₀ s i e t = ogden hT hO hM₀ s j e' t
  | _, _, _, .var _ _, s, i, j, _, _ =>
      Quotient.sound (BWorld.TEq_of_lift_eq (w := ogw hM₀ s) (le_max_left i j)
        (le_max_right i j) rfl)
  | _, _, _, .func _, s, i, j, _, _ =>
      Quotient.sound (BWorld.TEq_of_lift_eq (w := ogw hM₀ s) (le_max_left i j)
        (le_max_right i j) ((Term.mono_mono _ _ _).trans (Term.mono_mono _ _ _).symm))
  | _, _, _, .unit, _, _, _, _, _ => rfl
  | _, _, _, .pair t u, s, i, j, e, e' =>
      Prod.ext (ogden_congr t s i j e e') (ogden_congr u s i j e e')
  | _, _, Γ, .boxtm t, s, i, j, e, e' => funext fun a => by
      simp only [ogden]
      set P := pathOf a.2.down
      have hP := pathOf_eq a.2.down
      have hne := pathOf_ok a.2.down
      set K := max i j
      have side : ∀ (k : ℕ) (hk : k ≤ K) (ek : Γ.Le (ctxOfE (glat s k))),
          ogden hT hO hM₀ a.1 (pstg s a.1 P hP k) (Ctx.Le.refl _)
              (pTr hM₀ s a.1 P hP hne k (Term.mono ek.boxIn t)).2 =
            ogden hT hO hM₀ a.1 (pstg s a.1 P hP K) (Ctx.Le.refl _)
              (pTr hM₀ s a.1 P hP hne K (Term.mono (ek.trans (gle hM₀ s hk)).boxIn t)).2 := by
        intro k hk ek
        refine (ogden_congr _ a.1 _ (pstg s a.1 P hP K) (Ctx.Le.refl _)
          (gle hM₀ a.1 (pstg_monotone hM₀ s a.1 P hP hk))).trans ?_
        refine ((ogden_mono (gle hM₀ a.1 (pstg_monotone hM₀ s a.1 P hP hk)) _ a.1 _
          (Ctx.Le.refl _)).symm).trans ?_
        refine ogden_sigma _ ((pTr_mono hM₀ s a.1 P hP hne hk _).trans ?_)
        rw [Term.mono_mono]
      exact (side i (le_max_left _ _) e).trans (side j (le_max_right _ _) e').symm
  | _, _, Γ, .diatm x hx t, s, i, j, e, e' =>
      og_pos_ext (funext fun a => by
        set P := pathOf a.1.2.down
        have hP := pathOf_eq a.1.2.down
        set K := max i j
        have side : ∀ (k : ℕ) (hk : k ≤ K) (ek : Γ.Le (ctxOfE (glat s k))),
            ogden hT hO hM₀ a.1.1 _ (Ctx.Le.refl _)
                (ogContent a.2 (hx.imp fun _ h => ek.ref h) (Term.mono (ek.diaIn x) t)).2 =
              ogden hT hO hM₀ a.1.1 _ (Ctx.Le.refl _)
                (ogContent a.2 (hx.imp fun _ h => (ek.trans (gle hM₀ s hk)).ref h)
                  (Term.mono ((ek.trans (gle hM₀ s hk)).diaIn x) t)).2 := by
          intro k hk ek
          have hm' := max_le_max (pstg_monotone hM₀ s a.1.1 P hP hk) (le_refl a.2.name.i₀)
          refine (ogden_congr _ a.1.1 _ _ (Ctx.Le.refl _) (gle hM₀ a.1.1 hm')).trans ?_
          refine ((ogden_mono (gle hM₀ a.1.1 hm') _ a.1.1 _ (Ctx.Le.refl _)).symm).trans ?_
          refine ogden_sigma _ ((ogContent_mono a.2 hk _ _).trans ?_)
          rw [Term.mono_mono]
        exact (side i (le_max_left _ _) e).trans (side j (le_max_right _ _) e').symm)
  termination_by structural A => A

/-! ## Definable objects -/

variable (hT hO hM₀) in
/-- ⭐The raw objects denoted by terms. -/
def OGDefinable (A : VarType) (s : GW hF M₀) (o : OGRDom hM₀ A s) : Prop :=
  ∃ (i : ℕ) (a : Ann A) (t : Term σ (ctxOfE (glat s i)) A a),
    ogden hT hO hM₀ s i (Ctx.Le.refl _) t = o

theorem ogdefinable_den {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (t : Term σ Γ A a) :
    OGDefinable hT hO hM₀ A s (ogden hT hO hM₀ s i e t) :=
  ⟨i, a, Term.mono e t, by rw [ogden_mono]⟩

end GArrow

end V12M
