import QML.QML_v12m_GPathA
import QML.QML_v12m_BArrName

/-!
# QML v12m — the model for K4 and KD4 with `◇⁰`: raw objects and denotations

The canonical model for 4 with arrow witnesses (docs §12.57, step 4), as `OGDom` with the arrow
witness where `OGDom` has the identity witness.  Paths are nonempty (T is off), every edge is a
`□`-edge, translated along `eSW` (`QML_v12m_GPathA`).

* **Raw objects** (`OARDom`): a necessary object has a value along each arrow, a possible object
  an extent and a value along each of its arrows; no tags.
* ⭐`oaden`: the denotation of a term.  `□b` along an arrow is `b` translated along the path
  (`pTrA`), denoted at its end.  `◇_x b` has the arrows whose end has the arrow witness
  (`awt`) present (`OAMem`, by `BWorld.ArrPres`); along such an arrow its content is `b`
  translated into the end's arrow view (`pTrXA`) and read at the end's arrow name
  (`BWorld.ArrName.readAt`).
* It commutes with weakening (`oaden_mono`) and does not depend on the stage (`oaden_congr`).
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀)

/-- With arrow witnesses `Opt` is on. -/
theorem oaO (hwa : ModalSys.arrowWit = true) : ModalSys.Opt = true :=
  (ModalSys.arrowWit_iff.mp hwa).1

/-- ⭐**A path in a possible object's canonical extent**: its end has the arrow witness present. -/
abbrev OAMem (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (x : VarSymb) : Prop :=
  BWorld.ArrPres (oaO hwa) (gw hM₀ t) (awt s t P h x)

/-- Raw objects of a type at a world: no shapes. -/
def OARDom : VarType → GW hF M₀ → Type
  | .Var, s => (gw hM₀ s).D
  | .VTypeOne, _ => PUnit
  | .VTypeProd A C, s => OARDom A s × OARDom C s
  | .VTypeBox A, s => (a : GAcc hF M₀ s) → OARDom A a.1
  | .VTypeDia A, s => Σ E : Set (GAcc hF M₀ s), (a : E) → OARDom A a.1.1

variable {hM₀} in
/-- The content of `◇_x b` along a member of its extent: `b` translated into the end's arrow
    view (`pTrXA`), read at the end's arrow name, at a stage past the name. -/
noncomputable def oaContent {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P}
    {x : VarSymb} (hm : OAMem hwa hM₀ s t P h x) (hP : PathOk P) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    Σ c : Ann A, Term σ (ctxOfE (glat t (max (pstg s t P h i) hm.name.i₀))) A c :=
  hm.name.readAt (le_max_right _ _)
    (Term.mono (((gw hM₀ t).le (le_max_left _ _)).optIn _) (pTrXA hwa hM₀ s t P h hP i x hx b).2)

/-- ⭐The denotation of a term at a world, computed at a stage containing its context. -/
noncomputable def oaden : {A : VarType} → {a : Ann A} → {Γ : Ctx} → (s : GW hF M₀) → (i : ℕ) →
    Γ.Le (ctxOfE (glat s i)) → Term σ Γ A a → OARDom hM₀ A s
  | _, _, _, s, i, e, .var v hv => (gw hM₀ s).cls i (.var v (e.ref hv))
  | _, _, _, s, i, e, .func f => (gw hM₀ s).cls i (Term.mono e (.func f))
  | _, _, _, _, _, _, .unit => PUnit.unit
  | _, _, _, s, i, e, .pair t u => (oaden s i e t, oaden s i e u)
  | _, _, _, s, i, e, .boxtm b => fun a =>
      oaden a.1 (pstg s a.1 (pathOf a.2.down) (pathOf_eq a.2.down) i) (Ctx.Le.refl _)
        (pTrA hwa hM₀ s a.1 (pathOf a.2.down) (pathOf_eq a.2.down) (pathOf_ok a.2.down) i
          (Term.mono e.boxIn b)).2
  | _, _, _, s, _, e, .diatm x hx t =>
      ⟨{a | OAMem hwa hM₀ s a.1 (pathOf a.2.down) (pathOf_eq a.2.down) x}, fun a =>
        oaden a.1.1 _ (Ctx.Le.refl _)
          (oaContent hwa a.2 (pathOf_ok a.1.2.down) (hx.imp fun _ h => e.ref h)
            (Term.mono (e.diaIn x) t)).2⟩
  termination_by structural A => A

variable {hwa hM₀}

theorem oaden_sigma {A : VarType} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) {p q : Σ b : Ann A, Term σ Γ A b} (h : p = q) :
    oaden hwa hM₀ s i e p.2 = oaden hwa hM₀ s i e q.2 := by
  subst h
  rfl

/-- A possible object is determined by its contents along its extent. -/
theorem oa_pos_ext {s : GW hF M₀} {A : VarType} {E : Set (GAcc hF M₀ s)}
    {c c' : (a : E) → OARDom hM₀ A a.1.1} (h : c = c') :
    (⟨E, c⟩ : OARDom hM₀ (.VTypeDia A) s) = ⟨E, c'⟩ := by
  subst h
  rfl

theorem oaContent_sigma {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OAMem hwa hM₀ s t P h x) (hP : PathOk P) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType}
    {p q : Σ a : Ann A, Term σ ((ctxOfE (glat s i)).diaIn x) A a} (e : p = q) :
    oaContent hwa hm hP hx p.2 = oaContent hwa hm hP hx q.2 := by
  subst e
  rfl

/-- The denotation commutes with weakening. -/
theorem oaden_mono : ∀ {A : VarType} {a : Ann A} {Γ Γ' : Ctx} (h : Γ.Le Γ')
    (t : Term σ Γ A a) (s : GW hF M₀) (i : ℕ) (e : Γ'.Le (ctxOfE (glat s i))),
    oaden hwa hM₀ s i e (Term.mono h t) = oaden hwa hM₀ s i (h.trans e) t
  | _, _, _, _, _, .var _ _, _, _, _ => rfl
  | _, _, _, _, h, .func f, s, i, e => by
      change (gw hM₀ s).cls i (Term.mono e (Term.mono h (.func f))) =
        (gw hM₀ s).cls i (Term.mono (h.trans e) (.func f))
      rw [Term.mono_mono]
  | _, _, _, _, _, .unit, _, _, _ => rfl
  | _, _, _, _, h, .pair t u, s, i, e => Prod.ext (oaden_mono h t s i e) (oaden_mono h u s i e)
  | _, _, _, _, h, .boxtm t, s, i, e => funext fun a => by
      change oaden hwa hM₀ s i e (.boxtm (Term.mono h.boxIn t)) a =
        oaden hwa hM₀ s i (h.trans e) (.boxtm t) a
      simp only [oaden]
      rw [Term.mono_mono]
  | _, _, _, _, h, .diatm x hx t, s, i, e => by
      change oaden hwa hM₀ s i e (.diatm x _ (Term.mono (h.diaIn x) t)) = _
      simp only [oaden]
      refine oa_pos_ext (funext fun a => ?_)
      rw [Term.mono_mono]
  termination_by structural A => A

/-- Raising the stage of a translated body, read at the name, is weakening. -/
theorem oaContent_mono {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OAMem hwa hM₀ s t P h x) (hP : PathOk P) {i i' : ℕ} (hii : i ≤ i')
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    (⟨_, Term.mono (gle hM₀ t (max_le_max (pstg_monotone hM₀ s t P h hii) (le_refl _)))
        (oaContent hwa hm hP hx b).2⟩ : Σ c : Ann A, Term σ _ A c) =
      oaContent hwa hm hP (hx.imp fun _ e => (gle hM₀ s hii).ref e)
        (Term.mono ((gle hM₀ s hii).diaIn x) b) := by
  have hm' := max_le_max (pstg_monotone hM₀ s t P h hii) (le_refl hm.name.i₀)
  have e := pTrXA_mono hwa hM₀ s t P h hP hii x hx b
  have rd : ∀ {q q' : Σ c : Ann A, Term σ (((gw hM₀ t).ctx (max (pstg s t P h i')
        hm.name.i₀)).optIn (awt s t P h x)) A c}, q = q' →
      hm.name.readAt (le_max_right _ _) q.2 = hm.name.readAt (le_max_right _ _) q'.2 :=
    fun e => by subst e; rfl
  have k2 : (⟨_, Term.mono (((gw hM₀ t).le hm').optIn _)
        (Term.mono (((gw hM₀ t).le (le_max_left (pstg s t P h i) hm.name.i₀)).optIn _)
          (pTrXA hwa hM₀ s t P h hP i x hx b).2)⟩ :
        Σ c, Term σ (((gw hM₀ t).ctx (max (pstg s t P h i') hm.name.i₀)).optIn
          (awt s t P h x)) A c) =
      ⟨_, Term.mono (((gw hM₀ t).le (le_max_left (pstg s t P h i') hm.name.i₀)).optIn _)
        (pTrXA hwa hM₀ s t P h hP i' x (hx.imp fun _ e => (gle hM₀ s hii).ref e)
          (Term.mono ((gle hM₀ s hii).diaIn x) b)).2⟩ := by
    rw [← e, Term.mono_mono, Term.mono_mono]
  unfold oaContent
  exact (congrArg (Sigma.mk _) (BWorld.ArrName.readAt_mono hm.name (le_max_right _ _)
    (le_max_right _ _) hm' _)).trans (rd k2)

/-- ⭐**The denotation does not depend on the stage it is computed at.** -/
theorem oaden_congr : ∀ {A : VarType} {a : Ann A} {Γ : Ctx} (t : Term σ Γ A a) (s : GW hF M₀)
    (i j : ℕ) (e : Γ.Le (ctxOfE (glat s i))) (e' : Γ.Le (ctxOfE (glat s j))),
    oaden hwa hM₀ s i e t = oaden hwa hM₀ s j e' t
  | _, _, _, .var _ _, s, i, j, _, _ =>
      Quotient.sound (BWorld.TEq_of_lift_eq (w := gw hM₀ s) (le_max_left i j)
        (le_max_right i j) rfl)
  | _, _, _, .func _, s, i, j, _, _ =>
      Quotient.sound (BWorld.TEq_of_lift_eq (w := gw hM₀ s) (le_max_left i j)
        (le_max_right i j) ((Term.mono_mono _ _ _).trans (Term.mono_mono _ _ _).symm))
  | _, _, _, .unit, _, _, _, _, _ => rfl
  | _, _, _, .pair t u, s, i, j, e, e' =>
      Prod.ext (oaden_congr t s i j e e') (oaden_congr u s i j e e')
  | _, _, Γ, .boxtm t, s, i, j, e, e' => funext fun a => by
      simp only [oaden]
      set P := pathOf a.2.down
      have hP := pathOf_eq a.2.down
      have hne := pathOf_ok a.2.down
      set K := max i j
      have side : ∀ (k : ℕ) (hk : k ≤ K) (ek : Γ.Le (ctxOfE (glat s k))),
          oaden hwa hM₀ a.1 (pstg s a.1 P hP k) (Ctx.Le.refl _)
              (pTrA hwa hM₀ s a.1 P hP hne k (Term.mono ek.boxIn t)).2 =
            oaden hwa hM₀ a.1 (pstg s a.1 P hP K) (Ctx.Le.refl _)
              (pTrA hwa hM₀ s a.1 P hP hne K (Term.mono (ek.trans (gle hM₀ s hk)).boxIn t)).2 := by
        intro k hk ek
        refine (oaden_congr _ a.1 _ (pstg s a.1 P hP K) (Ctx.Le.refl _)
          (gle hM₀ a.1 (pstg_monotone hM₀ s a.1 P hP hk))).trans ?_
        refine ((oaden_mono (gle hM₀ a.1 (pstg_monotone hM₀ s a.1 P hP hk)) _ a.1 _
          (Ctx.Le.refl _)).symm).trans ?_
        refine oaden_sigma _ ((pTrA_mono hwa hM₀ s a.1 P hP hne hk _).trans ?_)
        rw [Term.mono_mono]
      exact (side i (le_max_left _ _) e).trans (side j (le_max_right _ _) e').symm
  | _, _, Γ, .diatm x hx t, s, i, j, e, e' =>
      oa_pos_ext (funext fun a => by
        set P := pathOf a.1.2.down
        have hP := pathOf_eq a.1.2.down
        have hne := pathOf_ok a.1.2.down
        set K := max i j
        have side : ∀ (k : ℕ) (hk : k ≤ K) (ek : Γ.Le (ctxOfE (glat s k))),
            oaden hwa hM₀ a.1.1 _ (Ctx.Le.refl _)
                (oaContent hwa a.2 hne (hx.imp fun _ h => ek.ref h) (Term.mono (ek.diaIn x) t)).2 =
              oaden hwa hM₀ a.1.1 _ (Ctx.Le.refl _)
                (oaContent hwa a.2 hne (hx.imp fun _ h => (ek.trans (gle hM₀ s hk)).ref h)
                  (Term.mono ((ek.trans (gle hM₀ s hk)).diaIn x) t)).2 := by
          intro k hk ek
          have hm' := max_le_max (pstg_monotone hM₀ s a.1.1 P hP hk) (le_refl a.2.name.i₀)
          refine (oaden_congr _ a.1.1 _ _ (Ctx.Le.refl _) (gle hM₀ a.1.1 hm')).trans ?_
          refine ((oaden_mono (gle hM₀ a.1.1 hm') _ a.1.1 _ (Ctx.Le.refl _)).symm).trans ?_
          refine oaden_sigma _ ((oaContent_mono a.2 hne hk _ _).trans ?_)
          rw [Term.mono_mono]
        exact (side i (le_max_left _ _) e).trans (side j (le_max_right _ _) e').symm)
  termination_by structural A => A

/-! ## Definable objects -/

variable (hwa hM₀) in
/-- ⭐The raw objects denoted by terms. -/
def OADefinable (A : VarType) (s : GW hF M₀) (o : OARDom hM₀ A s) : Prop :=
  ∃ (i : ℕ) (a : Ann A) (t : Term σ (ctxOfE (glat s i)) A a),
    oaden hwa hM₀ s i (Ctx.Le.refl _) t = o

theorem oadefinable_den {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (t : Term σ Γ A a) :
    OADefinable hwa hM₀ A s (oaden hwa hM₀ s i e t) :=
  ⟨i, a, Term.mono e t, by rw [oaden_mono]⟩

end GArrow

end V12M
