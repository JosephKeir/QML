import QML.QML_v12m_OADom
import QML.QML_v12m_GCanonAlgA
import QML.QML_v12m_ReadNamesDFunc

/-!
# QML v12m — the model for K4 and KD4 with `◇⁰`: the function algebra

As `OGFunc`, with arrow witnesses: a possible term's content is read along the arrows whose end has
the arrow witness present, at the end's arrow name.  T is off, so paths are nonempty and there is
no `extract`.

* `oaden_boxtm_path`, `oaden_diatm_mem`, `oaden_diatm_cont`: denotations along a given path.
* ⭐`oaden_dup`: `□□` of the shifted body reads, two arrows on, what `□` of the body reads along
  the composite.
* `oakeep`: a possible object kept along an arrow; ⭐`oaden_dkeep`: `dkeep` along paths.
* ⭐`oaden_readAt_box`: a term that does not mention the arrow content, read at the name, denotes
  itself; so `strength`'s necessary part is its translation (`oaContent_box`).
* ⭐`oaden_applyG`: denoting a map applied is applying the map to the denotation.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hwa : ModalSys.arrowWit = true} {hM₀ : Theory.IsMCS M₀}

/-! ## Possible objects: extents and contents -/

/-- A raw possible object's extent. -/
abbrev OARDom.E {A : VarType} {s : GW hF M₀} (o : OARDom hM₀ (.VTypeDia A) s) :
    Set (GAcc hF M₀ s) :=
  Sigma.fst (β := fun E : Set (GAcc hF M₀ s) => (a : E) → OARDom hM₀ A a.1.1) o

/-- A raw possible object's contents along its extent. -/
abbrev OARDom.c {A : VarType} {s : GW hF M₀} (o : OARDom hM₀ (.VTypeDia A) s) :
    (a : o.E) → OARDom hM₀ A a.1.1 :=
  Sigma.snd (β := fun E : Set (GAcc hF M₀ s) => (a : E) → OARDom hM₀ A a.1.1) o

/-- Two possible objects with one extent and equal contents along it are equal. -/
theorem oa_pos_ext_E {A : VarType} {s : GW hF M₀} {p q : OARDom hM₀ (.VTypeDia A) s}
    (hE : p.E = q.E) (hc : ∀ b (hp : b ∈ p.E) (hq : b ∈ q.E), p.c ⟨b, hp⟩ = q.c ⟨b, hq⟩) :
    p = q := by
  obtain ⟨E, c⟩ := p
  obtain ⟨E', c'⟩ := q
  change E = E' at hE
  subst hE
  exact oa_pos_ext (funext fun b => hc b.1 b.2 b.2)

/-! ## Denotations along a given path -/

theorem oaden_boxtm_path {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (b : Term σ Γ.boxIn A a) (t : GW hF M₀) (hR : GR s t)
    (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P) :
    oaden hwa hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩ =
      oaden hwa hM₀ t (pstg s t P h i) (Ctx.Le.refl _)
        (pTrA hwa hM₀ s t P h hP i (Term.mono e.boxIn b)).2 := by
  obtain rfl := pathOf_of hR h
  rfl

theorem oaden_diatm_mem {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (b : Term σ (Γ.diaIn x) A a) (t : GW hF M₀) (hR : GR s t) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) :
    (⟨t, ⟨hR⟩⟩ : GAcc hF M₀ s) ∈ (oaden hwa hM₀ s i e (.diatm x hx b)).E ↔
      OAMem hwa hM₀ s t P h x := by
  obtain rfl := pathOf_of hR h
  exact Iff.rfl

/-- Along a member of its extent, a possible term's content is its body translated into the
    end's arrow view, read at the end's arrow name. -/
theorem oaden_diatm_cont {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (b : Term σ (Γ.diaIn x) A a) (t : GW hF M₀) (hR : GR s t) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) (hP : PathOk P)
    (hm : (⟨t, ⟨hR⟩⟩ : GAcc hF M₀ s) ∈ (oaden hwa hM₀ s i e (.diatm x hx b)).E) :
    (oaden hwa hM₀ s i e (.diatm x hx b)).c ⟨_, hm⟩ =
      oaden hwa hM₀ t _ (Ctx.Le.refl _)
        (oaContent hwa ((oaden_diatm_mem e x hx b t hR P h).mp hm) hP
          (hx.imp fun _ h => e.ref h) (Term.mono (e.diaIn x) b)).2 := by
  obtain rfl := pathOf_of hR h
  rfl

/-! ## The first edge, kept -/

/-- Along two or more edges, a necessary term is its first edge's kept translation along the
    rest. -/
theorem oaden_boxtm_cons {A : VarType} {a : Ann A} {s : GW hF M₀} {i : ℕ}
    (b : Term σ (ctxOfE (glat s i)).boxIn A a) (t : GW hF M₀) (hR : GR s t) (c c' : ℕ)
    (P : List ℕ) (h : t.1 = nodeOf s.1 (c :: c' :: P)) :
    oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm b) ⟨t, ⟨hR⟩⟩ =
      oaden hwa hM₀ (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)
        (Ctx.Le.refl _) (.boxtm (eTrKA hwa hM₀ s c (born_step h) i b).2)
        ⟨t, ⟨(⟨c' :: P, pathOk_cons, h⟩ : GR (stepW s c (born_step h)) t)⟩⟩ := by
  rw [oaden_boxtm_path (Ctx.Le.refl _) b t hR (c :: c' :: P) h pathOk_cons,
    oaden_boxtm_path (Ctx.Le.refl _) _ t _ (c' :: P) h pathOk_cons,
    Term.mono_refl, Term.mono_refl]
  rfl

/-! ## `dup` -/

/-- ⭐**`dup` along paths**: `□□` of the shifted body reads, two arrows on, what `□` of the body
    reads along the composite. -/
theorem oaden_dup : ∀ (P : List ℕ) (s v : GW hF M₀) (_ : v.1 = nodeOf s.1 P)
    (_ : PathOk P)
    (i : ℕ) {A : VarType} {a : Ann A} (b : Term σ (ctxOfE (glat s i)).boxIn A a)
    (hR : GR s v) (u : GAcc hF M₀ v),
    oaden hwa hM₀ s i (Ctx.Le.refl _)
        (.boxtm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) b)))
        ⟨v, ⟨hR⟩⟩ u =
      oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm b) ⟨u.1, ⟨gtrans hR u.2.down⟩⟩
  | [], _, _, _, hP, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | [c], s, ⟨v, hv⟩, h, _, i, _, _, b, hR, ⟨u, ⟨hu⟩⟩ => by
      change v = c :: s.1 at h
      subst h
      obtain ⟨Q, hQ, hq⟩ := hu
      rcases Q with _ | ⟨c', Q'⟩
      · exact absurd rfl (hQ.ne_nil_of_arrowWit hF hwa)
      rw [oaden_boxtm_path (Ctx.Le.refl _) _ ⟨c :: s.1, hv⟩ hR [c] rfl pathOk_cons,
        oaden_boxtm_cons b u _ c c' Q' hq, Term.mono_refl]
      rfl
  | c :: c₂ :: P, s, v, h, _, i, _, _, b, hR, ⟨u, ⟨hu⟩⟩ => by
      have hR' : GR (stepW s c (born_step h)) v := ⟨c₂ :: P, pathOk_cons, h⟩
      rw [oaden_boxtm_cons _ v hR c c₂ P h]
      refine (congrFun (congrFun (oaden_sigma (Ctx.Le.refl _)
        (eTrKA_dup hwa hM₀ s c (born_step h) i b)) ⟨v, ⟨hR'⟩⟩) ⟨u, ⟨hu⟩⟩).trans ?_
      refine (oaden_dup (c₂ :: P) (stepW s c (born_step h)) v h pathOk_cons _
        (eTrKA hwa hM₀ s c (born_step h) i b).2 hR' ⟨u, ⟨hu⟩⟩).trans ?_
      obtain ⟨Q, -, hq⟩ := hu
      have hu' : u.1 = nodeOf s.1 (c :: c₂ :: (P ++ Q)) := by
        rw [hq, h, ← nodeOf_append]
        rfl
      exact (oaden_boxtm_cons b u _ c c₂ (P ++ Q) hu').symm

/-! ## Keeping possible objects -/

variable (hM₀) in
/-- ⭐A possible object kept along an arrow: the arrows on from there whose composite is in its
    extent, with the same contents.  No shape. -/
noncomputable def oakeep {A : VarType} {s : GW hF M₀} (o : OARDom hM₀ (.VTypeDia A) s)
    (v : GAcc hF M₀ s) : OARDom hM₀ (.VTypeDia A) v.1 :=
  ⟨{b | (⟨b.1, ⟨gtrans v.2.down b.2.down⟩⟩ : GAcc hF M₀ s) ∈ o.E},
    fun b => o.c ⟨⟨b.1.1, ⟨gtrans v.2.down b.1.2.down⟩⟩, b.2⟩⟩

/-- Keeping along an arrow of two or more edges is keeping the first edge's kept translation
    along the rest. -/
theorem oakeep_cons {A : VarType} {a : Ann A} {s : GW hF M₀} {i : ℕ} (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a) (v : GW hF M₀) (hR : GR s v) (c c₂ : ℕ)
    (P : List ℕ) (h : v.1 = nodeOf s.1 (c :: c₂ :: P)) :
    oakeep hM₀ (oaden hwa hM₀ s i (Ctx.Le.refl _) (.diatm x hx b)) ⟨v, ⟨hR⟩⟩ =
      oakeep hM₀ (oaden hwa hM₀ (stepW s c (born_step h))
          (glstg s (stepW s c (born_step h)) i)
          (Ctx.Le.refl _) (.diatm (witA hF M₀ (stepW s c (born_step h)) x)
            (witA_ref hM₀ (born_step h) i hx) (eTrKXA hwa hM₀ s c (born_step h) i x hx b).2))
        ⟨v, ⟨(⟨c₂ :: P, pathOk_cons, h⟩ : GR (stepW s c (born_step h)) v)⟩⟩ := by
  refine oa_pos_ext_E (Set.ext fun ⟨t, ⟨ht⟩⟩ => ?_) (fun ⟨t, ⟨ht⟩⟩ hp hq => ?_)
  · obtain ⟨Q, -, hq⟩ := ht
    have ht' : t.1 = nodeOf s.1 (c :: c₂ :: (P ++ Q)) := by
      rw [hq, h, ← nodeOf_append]
      rfl
    dsimp only [oakeep, OARDom.E, Set.mem_setOf_eq]
    exact (oaden_diatm_mem _ _ _ _ t _ _ ht').trans
      (oaden_diatm_mem _ _ _ _ t _ (c₂ :: (P ++ Q)) ht').symm
  · obtain ⟨Q, -, hq'⟩ := ht
    have ht' : t.1 = nodeOf s.1 (c :: c₂ :: (P ++ Q)) := by
      rw [hq', h, ← nodeOf_append]
      rfl
    dsimp only [oakeep, OARDom.E, OARDom.c, Set.mem_setOf_eq] at hp hq ⊢
    refine (oaden_diatm_cont _ _ _ _ t _ _ ht' pathOk_cons hp).trans (Eq.trans ?_
      (oaden_diatm_cont _ _ _ _ t _ (c₂ :: (P ++ Q)) ht' pathOk_cons hq).symm)
    rw [Term.mono_refl, Term.mono_refl]
    rfl

/-- ⭐**`dkeep` along paths**: `□◇_{x.keep}` of the shifted body is, along each arrow, the possible
    object kept along it. -/
theorem oaden_dkeep : ∀ (P : List ℕ) (s v : GW hF M₀) (_ : v.1 = nodeOf s.1 P)
    (_ : PathOk P)
    (i : ℕ) {A : VarType} {a : Ann A} (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a) (hR : GR s v),
    oaden hwa hM₀ s i (Ctx.Le.refl _)
        (.boxtm (.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x) u))) ⟨v, ⟨hR⟩⟩ =
      oakeep hM₀ (oaden hwa hM₀ s i (Ctx.Le.refl _) (.diatm x hx u)) ⟨v, ⟨hR⟩⟩
  | [], _, _, _, hP, _, _, _, _, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | [c], s, ⟨v, hv⟩, h, _, i, _, _, x, hx, u, hR => by
      change v = c :: s.1 at h
      subst h
      rw [oaden_boxtm_path (Ctx.Le.refl _) _ ⟨c :: s.1, hv⟩ hR [c] rfl pathOk_cons,
        Term.mono_refl]
      change oaden hwa hM₀ (stepW s c hv) _ (Ctx.Le.refl _)
        (.diatm (witA hF M₀ (stepW s c hv) x)
        (witA_ref hM₀ hv i hx) (eTrKXA hwa hM₀ s c hv i x hx u).2) = _
      refine oa_pos_ext_E (Set.ext fun ⟨t, ⟨ht⟩⟩ => ?_) (fun ⟨t, ⟨ht⟩⟩ hp hq => ?_)
      · obtain ⟨Q, hQ, hq⟩ := ht
        rcases Q with _ | ⟨c', Q'⟩
        · exact absurd rfl (hQ.ne_nil_of_arrowWit hF hwa)
        exact (oaden_diatm_mem _ _ _ _ t _ (c' :: Q') hq).trans
          (oaden_diatm_mem (hwa := hwa) (hM₀ := hM₀) (Ctx.Le.refl _) x hx u t
            (gtrans hR ⟨_, hQ, hq⟩)
            (c :: c' :: Q') hq).symm
      · obtain ⟨Q, hQ, hq'⟩ := ht
        dsimp only [oakeep, OARDom.E, OARDom.c]
        have hq₂ : (⟨t, ⟨gtrans hR ⟨_, hQ, hq'⟩⟩⟩ : GAcc hF M₀ s) ∈
            (oaden hwa hM₀ s i (Ctx.Le.refl _) (.diatm x hx u)).E := hq
        rcases Q with _ | ⟨c', Q'⟩
        · exact absurd rfl (hQ.ne_nil_of_arrowWit hF hwa)
        refine (oaden_diatm_cont _ _ _ _ t _ (c' :: Q') hq' pathOk_cons hp).trans (Eq.trans ?_
          (oaden_diatm_cont _ _ _ _ t _ (c :: c' :: Q') hq' pathOk_cons hq₂).symm)
        rw [Term.mono_refl, Term.mono_refl]
        rfl
  | c :: c₂ :: P, s, v, h, _, i, _, _, x, hx, u, hR => by
      have hR' : GR (stepW s c (born_step h)) v := ⟨c₂ :: P, pathOk_cons, h⟩
      rw [oaden_boxtm_cons _ v hR c c₂ P h]
      refine (congrFun (oaden_sigma (Ctx.Le.refl _)
        (eTrKA_dkeep hwa hM₀ s c (born_step h) i x hx u)) ⟨v, ⟨hR'⟩⟩).trans ?_
      refine (oaden_dkeep (c₂ :: P) (stepW s c (born_step h)) v h pathOk_cons _ _
        (witA_ref hM₀ (born_step h) i hx) (eTrKXA hwa hM₀ s c (born_step h) i x hx u).2
        hR').trans ?_
      exact (oakeep_cons x hx u v hR c c₂ P h).symm

/-! ## Reading at a name and the function algebra -/

/-- Applying a definable map commutes with reading at an arrow name. -/
theorem ArrName.readAt_applyG (hnT : ModalSys.T = false) {w : BWorld σ} {x : VarSymb}
    (d : BWorld.ArrName (oaO hwa) w x) {j : ℕ} (hj : d.i₀ ≤ j) {A B : VarType}
    (g : GFunc σ A B) {a : Ann A} (t : Term σ ((w.ctx j).optIn x) A a)
    (hU : ModalSys.upOn = false := by up_false) :
    d.readAt hj (Canon.applyG g t).2 hU = Canon.applyG g (d.readAt hj t hU).2 := by
  simp only [BWorld.ArrName.readAt]
  rw [applyG_readNamesD (oaO hwa) hnT]

/-- The arrow witness at a path's end is a witness there. -/
theorem awt_wit (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀) :
    ∀ (s t : GW hF M₀) (P : List ℕ) (h : t.1 = nodeOf s.1 P) (_ : PathOk P)
    (i : ℕ) {x : VarSymb}, (∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) →
    ∃ Z, (ctxOfE (glat t (pstg s t P h i))).wit (awt s t P h x) = some Z
  | _, _, [], _, hP, _, _, _ => absurd rfl (hP.ne_nil_of_arrowWit hF hwa)
  | _, t, [c], h, _, i, x, ⟨X, hX⟩ => by
      have hO := oaO hwa
      have hwx := boxIn_wit_of hwa hX
      have e := (cohA hwa hM₀ ⟨c, h⟩ i).wit hO x X hwx [] (WitE.lands_nil rfl) (by up_free)
      have e' : VarSymb.root (.free (fwitL hF M₀ t.1 x)) =
          eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) x := e
      refine ⟨X, ?_⟩
      change (ctxOfE (glat t (glstg _ t i))).wit
        (eIdxW (fmapL hF M₀ t.1) (fwitL hF M₀ t.1) x) = some X
      rw [← e']
      exact gwitOk hM₀ ⟨c, h⟩ (lkd_none hM₀ hwa ⟨c, h⟩) i x X hwx
  | s, t, c :: c' :: P, h, _, i, _, hx =>
      awt_wit hwa hM₀ (stepW s c (born_step h)) t (c' :: P) h pathOk_cons _
        (witA_ref hM₀ (born_step h) i hx)

/-- ⭐**A term that does not mention the arrow content, read at the name, denotes itself**: a
    world's language declares no content at its top, so reading at the name renames nothing. -/
theorem oaden_readAt_box {t : GW hF M₀} {y : VarSymb}
    (d : BWorld.ArrName (oaO hwa) (gw hM₀ t) y) {K : ℕ} (hK : d.i₀ ≤ K) {Γ : Ctx}
    (e : Γ.Le (ctxOfE (glat t K))) (hy : ∃ X, Γ.wit y = some X) {A : VarType} {a : Ann A}
    (b : Term σ Γ A a) (L : (Γ.optIn y).Le ((ctxOfE (glat t K)).optIn y)) :
    oaden hwa hM₀ t K (Ctx.Le.refl _)
        (d.readAt hK (Term.mono L (Term.mono (Ctx.le_optIn Γ y) b))).2 =
      oaden hwa hM₀ t K e b := by
  have hna : Γ.RefFixD (TCanon.nameAt y d.c) 0 := fun v T hv =>
    Ctx.RefFixD.of_noTopDia (Ctx.Flat.noTopDia inferInstance) v T (e.ref hv)
  have R₀ : Ctx.ReadsNamesD (TCanon.nameAt y d.c) 0 Γ (ctxOfE (glat t K)) := by
    refine Ctx.ReadsNamesD.of_raw (fun v T hlp hv => ?_) (fun z X hz => e.wit z X hz)
      (fun _ z n hzn => ?_)
    · have hr : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
      rw [hna v T hr]
      exact e.ref hr
    · obtain ⟨rfl, rfl⟩ := TCanon.nameAt_eq hzn
      obtain ⟨X, hX⟩ := hy
      have h₁ : ((gw hM₀ t).ctx K).wit _ = _ := e.wit _ _ hX
      rw [d.decl hK] at h₁
      cases h₁
      exact ⟨_, hX, d.declName hK⟩
  simp only [BWorld.ArrName.readAt]
  rw [Term.mono_mono, Term.readNamesD_mono R₀ _ _ (Ctx.Le.refl _), oaden_mono]
  exact (oaden_sigma _ (Term.readNamesD_noDia R₀ e hna _)).trans (oaden_mono _ _ _ _ _)

/-- Translated and read at the name, a possible term's content commutes with applying a map. -/
theorem oaContent_applyG {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OAMem hwa hM₀ s t P h x) (hP : PathOk P) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A C : VarType}
    (g : GFunc σ A C) {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    oaContent hwa hm hP hx (Canon.applyG g u).2 =
      Canon.applyG g (oaContent hwa hm hP hx u).2 := by
  unfold oaContent
  rw [pTrXA_applyG, ← ArrName.readAt_applyG (hwa := hwa) (ModalSys.T_false_of_arrowWit hF hwa),
    Canon.applyG_mono]

/-- Translated and read at the name, a pair's content is the pair of contents. -/
theorem oaContent_pair {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OAMem hwa hM₀ s t P h x) (hP : PathOk P) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A C : VarType} {a₁ : Ann A}
    {a₂ : Ann C} (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a₁)
    (d : Term σ ((ctxOfE (glat s i)).diaIn x) C a₂) :
    oaContent hwa hm hP hx (.pair b d) =
      ⟨_, .pair (oaContent hwa hm hP hx b).2 (oaContent hwa hm hP hx d).2⟩ := by
  unfold oaContent
  rw [pTrXA_pair]
  rfl

/-- The necessary part of a `strength` pair, translated and read at the name, denotes the
    necessary term along the path. -/
theorem oaContent_box {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} (hP : PathOk P)
    {x : VarSymb} (hm : OAMem hwa hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ (ctxOfE (glat s i)).boxIn A a) :
    oaden hwa hM₀ t _ (Ctx.Le.refl _)
        (oaContent hwa hm hP hx (Term.mono (Ctx.le_boxIn_diaIn _ x) b)).2 =
      oaden hwa hM₀ t (pstg s t P h i) (Ctx.Le.refl _) (pTrA hwa hM₀ s t P h hP i b).2 := by
  unfold oaContent
  rw [pTrXA_box]
  have hK := le_max_left (pstg s t P h i) hm.name.i₀
  refine (oaden_readAt_box hm.name (le_max_right _ _) (gle hM₀ t hK)
    (awt_wit hwa hM₀ s t P h hP i hx) _ _).trans ?_
  exact oaden_congr _ _ _ _ _ _

/-! ## The function algebra on raw objects -/

variable (hwa hM₀) in
/-- ⭐The function algebra on raw objects.  `dup` reads a necessary object along the composite
    arrow; `dkeep` keeps a possible object (`oakeep`); `extract` needs T, which is off. -/
noncomputable def oarawEval :
    {A C : VarType} → GFunc σ A C → (s : GW hF M₀) → OARDom hM₀ A s → OARDom hM₀ C s
  | _, _, .id _, _, o => o
  | _, _, .comp g f, s, o => oarawEval g s (oarawEval f s o)
  | _, _, .fst, _, o => o.1
  | _, _, .snd, _, o => o.2
  | _, _, .pair f g, s, o => (oarawEval f s o, oarawEval g s o)
  | _, _, .unit _, _, _ => PUnit.unit
  | _, _, .func f args, s, o => (gw hM₀ s).canonFunc f (fun k => oarawEval (args k) s o)
  | _, _, .boxMap f, _, o => fun a => oarawEval f a.1 (o a)
  | _, _, .boxPair _ _, _, o => fun a => (o.1 a, o.2 a)
  | _, _, .boxUnit, _, _ => fun _ => PUnit.unit
  | _, _, .diaMap f, _, o => ⟨o.E, fun a => oarawEval f a.1.1 (o.c a)⟩
  | _, _, .strength _ _, _, o => ⟨o.2.E, fun a => (o.1 a.1, o.2.c a)⟩
  | _, _, .extract hT', _, _ =>
      absurd hT' (by rw [ModalSys.T_false_of_arrowWit hF hwa]; decide)
  | _, _, .dup _, _, o => fun v u => o ⟨u.1, ⟨gtrans v.2.down u.2.down⟩⟩
  | _, _, .dkeep _, _, o => fun v => oakeep hM₀ o v

theorem oaden_varTerm {Γ : Ctx} (s : GW hF M₀) (i : ℕ) (e : Γ.Le (ctxOfE (glat s i))) :
    ∀ p : (Σ b : Ann .Var, Term σ Γ .Var b),
      oaden hwa hM₀ s i e (Canon.varTerm p) = oaden hwa hM₀ s i e p.2
  | ⟨.var, _⟩ => rfl

theorem oaden_var_mono {Γ : Ctx} {s : GW hF M₀} {i : ℕ} (e : Γ.Le (ctxOfE (glat s i))) :
    ∀ u : Term σ Γ .Var .var, oaden hwa hM₀ s i e u = (gw hM₀ s).cls i (Term.mono e u)
  | .var _ _ => rfl
  | .func _ => rfl

/-- ⭐**Denoting a map applied to a term is applying the map to the denotation.** -/
theorem oaden_applyG :
    ∀ {A C : VarType} (g : GFunc σ A C) {Γ : Ctx} {a : Ann A} (t : Term σ Γ A a)
      (s : GW hF M₀) (i : ℕ) (e : Γ.Le (ctxOfE (glat s i))),
    oaden hwa hM₀ s i e (Canon.applyG g t).2 = oarawEval hwa hM₀ g s (oaden hwa hM₀ s i e t)
  | _, _, .id _, _, _, _, _, _, _ => rfl
  | _, _, .comp g f, _, _, t, s, i, e =>
      (oaden_applyG g _ s i e).trans
        (congrArg (oarawEval hwa hM₀ g s) (oaden_applyG f t s i e))
  | _, _, .fst, _, _, .pair _ _, _, _, _ => rfl
  | _, _, .snd, _, _, .pair _ _, _, _, _ => rfl
  | _, _, .pair f g, _, _, t, s, i, e =>
      Prod.ext (oaden_applyG f t s i e) (oaden_applyG g t s i e)
  | _, _, .unit _, _, _, _, _, _, _ => rfl
  | _, _, .func f args, _, _, t, s, i, e => by
      change oaden hwa hM₀ s i e (.func _) =
        (gw hM₀ s).canonFunc f (fun k => oarawEval hwa hM₀ (args k) s (oaden hwa hM₀ s i e t))
      have hk : (fun k => oarawEval hwa hM₀ (args k) s (oaden hwa hM₀ s i e t)) =
          fun k => (gw hM₀ s).cls i (Term.mono e (Canon.varTerm (Canon.applyG (args k) t))) := by
        funext k
        rw [← oaden_applyG (args k) t s i e, ← oaden_varTerm, oaden_var_mono]
      rw [hk, BWorld.canonFunc_cls, oaden_var_mono, Term.mono_fill, Spine.mono_ofFn]
      rfl
  | _, _, .boxMap f, _, _, .boxtm b, s, i, e => funext fun a => by
      obtain ⟨t, ⟨hR⟩⟩ := a
      change oaden hwa hM₀ s i e (.boxtm (Canon.applyG f b).2) ⟨t, ⟨hR⟩⟩ =
        oarawEval hwa hM₀ f t (oaden hwa hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩)
      rw [oaden_boxtm_path e _ t hR _ (pathOf_eq hR) (pathOf_ok hR),
        oaden_boxtm_path e b t hR _ (pathOf_eq hR) (pathOf_ok hR)]
      refine (oaden_sigma (Ctx.Le.refl _)
        ((pTrA_sigma hwa hM₀ _ _ _ _ _ _ (Canon.applyG_mono f e.boxIn b).symm).trans
          (pTrA_applyG hwa hM₀ f _ _ _ _ _ _ _))).trans ?_
      exact oaden_applyG f _ t _ (Ctx.Le.refl _)
  | _, _, .boxPair _ _, _, _, .pair (.boxtm b) (.boxtm c), s, i, e => funext fun a => by
      obtain ⟨t, ⟨hR⟩⟩ := a
      change oaden hwa hM₀ s i e (.boxtm (.pair b c)) ⟨t, ⟨hR⟩⟩ =
        (oaden hwa hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩, oaden hwa hM₀ s i e (.boxtm c) ⟨t, ⟨hR⟩⟩)
      rw [oaden_boxtm_path e _ t hR _ (pathOf_eq hR) (pathOf_ok hR),
        oaden_boxtm_path e b t hR _ (pathOf_eq hR) (pathOf_ok hR),
        oaden_boxtm_path e c t hR _ (pathOf_eq hR) (pathOf_ok hR)]
      exact oaden_sigma (Ctx.Le.refl _) (pTrA_pair hwa hM₀ _ _ _ _ _ _ _ _)
  | _, _, .boxUnit, _, _, .unit, _, _, _ => funext fun _ => rfl
  | _, _, .diaMap f, Γ, _, .diatm x hx c, s, i, e =>
      oa_pos_ext (funext fun a => by
        obtain ⟨⟨t, ⟨hR⟩⟩, hm⟩ := a
        change oaden hwa hM₀ t _ (Ctx.Le.refl _)
            (oaContent hwa hm _ _ (Term.mono (e.diaIn x) (Canon.applyG f c).2)).2 =
          oarawEval hwa hM₀ f t (oaden hwa hM₀ t _ (Ctx.Le.refl _)
            (oaContent hwa hm _ _ (Term.mono (e.diaIn x) c)).2)
        refine (oaden_sigma _ ((oaContent_sigma _ _ _
          (Canon.applyG_mono f (e.diaIn x) c).symm).trans
            (oaContent_applyG _ _ _ f _))).trans ?_
        exact oaden_applyG f _ t _ (Ctx.Le.refl _))
  | _, _, .strength _ _, Γ, _, .pair (.boxtm b) (.diatm x hx c), s, i, e =>
      oa_pos_ext (funext fun a => by
        obtain ⟨⟨t, ⟨hR⟩⟩, hm⟩ := a
        have hb : Term.mono (e.diaIn x) (Term.mono (Ctx.le_boxIn_diaIn Γ x) b) =
            Term.mono (Ctx.le_boxIn_diaIn _ x) (Term.mono e.boxIn b) := by
          rw [Term.mono_mono, Term.mono_mono]
        change oaden hwa hM₀ t _ (Ctx.Le.refl _)
            (oaContent hwa hm _ _ (Term.pair (Term.mono (e.diaIn x)
              (Term.mono (Ctx.le_boxIn_diaIn Γ x) b)) (Term.mono (e.diaIn x) c))).2 =
          (oaden hwa hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩,
            oaden hwa hM₀ t _ (Ctx.Le.refl _) (oaContent hwa hm _ _ (Term.mono (e.diaIn x) c)).2)
        rw [oaContent_pair]
        refine Prod.ext ?_ rfl
        change oaden hwa hM₀ t _ (Ctx.Le.refl _)
            (oaContent hwa hm _ _
              (Term.mono (e.diaIn x) (Term.mono (Ctx.le_boxIn_diaIn Γ x) b))).2 = _
        rw [hb, oaContent_box (pathOf_ok hR),
          oaden_boxtm_path e b t hR _ (pathOf_eq hR) (pathOf_ok hR)])
  | _, _, .extract hT', _, _, _, _, _, _ =>
      absurd hT' (by rw [ModalSys.T_false_of_arrowWit hF hwa]; decide)
  | _, _, .dup _, Γ, _, .boxtm b, s, i, e => funext fun v => funext fun u => by
      obtain ⟨v, ⟨hR⟩⟩ := v
      refine (congrFun (congrFun (oaden_mono e
        (.boxtm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b))) s i (Ctx.Le.refl _))
          ⟨v, ⟨hR⟩⟩) u).symm.trans ?_
      refine Eq.trans ?_ (congrFun (oaden_mono e (.boxtm b) s i (Ctx.Le.refl _))
        ⟨u.1, ⟨gtrans hR u.2.down⟩⟩)
      change oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm (.boxtm (Term.mono e.boxIn.boxIn
          (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b)))) ⟨v, ⟨hR⟩⟩ u =
        oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm (Term.mono e.boxIn b))
          ⟨u.1, ⟨gtrans hR u.2.down⟩⟩
      rw [← Term.shift_mono (Ctx.shifts_boxIn_boxIn hF Γ) (Ctx.shifts_boxIn_boxIn hF _) e.boxIn
        e.boxIn.boxIn b]
      exact oaden_dup (pathOf hR) s v (pathOf_eq hR) (pathOf_ok hR) i _ hR u
  | _, _, .dkeep _, Γ, _, .diatm x hx c, s, i, e => funext fun v => by
      obtain ⟨v, ⟨hR⟩⟩ := v
      refine (congrFun (oaden_mono e
        (.boxtm (.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
          (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) c))) s i (Ctx.Le.refl _))
          ⟨v, ⟨hR⟩⟩).symm.trans ?_
      refine Eq.trans ?_ (congrArg (fun o => oakeep hM₀ o ⟨v, ⟨hR⟩⟩)
        (oaden_mono e (.diatm x hx c) s i (Ctx.Le.refl _)))
      change oaden hwa hM₀ s i (Ctx.Le.refl _) (.boxtm (.diatm (.step x .keep) _
          (Term.mono (e.boxIn.diaIn (.step x .keep))
            (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) c)))) ⟨v, ⟨hR⟩⟩ =
        oakeep hM₀ (oaden hwa hM₀ s i (Ctx.Le.refl _) (.diatm x _ (Term.mono (e.diaIn x) c)))
          ⟨v, ⟨hR⟩⟩
      rw [← Term.shift_mono (Ctx.shifts_diaIn_keep hF Γ x) (Ctx.shifts_diaIn_keep hF _ x)
        (e.diaIn x) (e.boxIn.diaIn (.step x .keep)) c]
      exact oaden_dkeep (pathOf hR) s v (pathOf_eq hR) (pathOf_ok hR) i x _ _ hR

/-- ⭐Definable objects are closed under the function algebra. -/
theorem oadefinable_rawEval {A C : VarType} (g : GFunc σ A C) {s : GW hF M₀}
    {o : OARDom hM₀ A s} (h : OADefinable hwa hM₀ A s o) :
    OADefinable hwa hM₀ C s (oarawEval hwa hM₀ g s o) := by
  obtain ⟨i, a, t, rfl⟩ := h
  exact ⟨i, _, (Canon.applyG g t).2, oaden_applyG g t s i _⟩

end GArrow

end V12M
