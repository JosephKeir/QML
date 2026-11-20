import QML.QML_v12m_OGDom
import QML.QML_v12m_GCanonAlg
import QML.QML_v12m_ReadNamesFunc

/-!
# QML v12m — the `◇⁰` model on the growing tree: the function algebra

As `GCanonFunc` (the `Opt`-off model's), under T: the arrows a possible term's content is read
along are those whose end has the kept witness identity-present, and the content is read at the
identity name — so every "realised or not" branch there is one case here.

* `ogden_boxtm_path`, `ogden_diatm_mem`, `ogden_diatm_cont`: denotations along a given path.
* ⭐`ogden_dup`: `□□` of the shifted body reads, two arrows on, what `□` of the body reads along
  the composite.
* `ogkeep`: a possible object kept along an arrow; ⭐`ogden_dkeep`: `dkeep` along paths.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable {hT : ModalSys.T = true} {hO : ModalSys.Opt = true} {hM₀ : Theory.IsMCS M₀}

/-! ## Possible objects: extents and contents -/

/-- A raw possible object's extent. -/
abbrev OGRDom.E {A : VarType} {s : GW hF M₀} (o : OGRDom hM₀ (.VTypeDia A) s) :
    Set (GAcc hF M₀ s) :=
  Sigma.fst (β := fun E : Set (GAcc hF M₀ s) => (a : E) → OGRDom hM₀ A a.1.1) o

/-- A raw possible object's contents along its extent. -/
abbrev OGRDom.c {A : VarType} {s : GW hF M₀} (o : OGRDom hM₀ (.VTypeDia A) s) :
    (a : o.E) → OGRDom hM₀ A a.1.1 :=
  Sigma.snd (β := fun E : Set (GAcc hF M₀ s) => (a : E) → OGRDom hM₀ A a.1.1) o

/-- Two possible objects with one extent and equal contents along it are equal. -/
theorem og_pos_ext_E {A : VarType} {s : GW hF M₀} {p q : OGRDom hM₀ (.VTypeDia A) s}
    (hE : p.E = q.E) (hc : ∀ b (hp : b ∈ p.E) (hq : b ∈ q.E), p.c ⟨b, hp⟩ = q.c ⟨b, hq⟩) :
    p = q := by
  obtain ⟨E, c⟩ := p
  obtain ⟨E', c'⟩ := q
  change E = E' at hE
  subst hE
  exact og_pos_ext (funext fun b => hc b.1 b.2 b.2)

/-! ## Denotations along a given path -/

theorem ogden_boxtm_path {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (b : Term σ Γ.boxIn A a) (t : GW hF M₀) (hR : GR s t)
    (P : List ℕ) (h : t.1 = nodeOf s.1 P) (hP : PathOk P) :
    ogden hT hO hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩ =
      ogden hT hO hM₀ t (pstg s t P h i) (Ctx.Le.refl _)
        (pTr hM₀ s t P h hP i (Term.mono e.boxIn b)).2 := by
  obtain rfl := pathOf_of hR h
  rfl

theorem ogden_diatm_mem {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (b : Term σ (Γ.diaIn x) A a) (t : GW hF M₀) (hR : GR s t) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P) :
    (⟨t, ⟨hR⟩⟩ : GAcc hF M₀ s) ∈ (ogden hT hO hM₀ s i e (.diatm x hx b)).E ↔
      OGMem hT hO hM₀ s t P h x := by
  obtain rfl := pathOf_of hR h
  exact Iff.rfl

/-- Along a member of its extent, a possible term's content is its body kept along the path,
    read at the end's identity name. -/
theorem ogden_diatm_cont {A : VarType} {a : Ann A} {Γ : Ctx} {s : GW hF M₀} {i : ℕ}
    (e : Γ.Le (ctxOfE (glat s i))) (x : VarSymb) (hx : ∃ X, Γ.ref x = some (.VTypeDia X))
    (b : Term σ (Γ.diaIn x) A a) (t : GW hF M₀) (hR : GR s t) (P : List ℕ)
    (h : t.1 = nodeOf s.1 P)
    (hm : (⟨t, ⟨hR⟩⟩ : GAcc hF M₀ s) ∈ (ogden hT hO hM₀ s i e (.diatm x hx b)).E) :
    (ogden hT hO hM₀ s i e (.diatm x hx b)).c ⟨_, hm⟩ =
      ogden hT hO hM₀ t _ (Ctx.Le.refl _)
        (ogContent ((ogden_diatm_mem e x hx b t hR P h).mp hm) (hx.imp fun _ h => e.ref h)
          (Term.mono (e.diaIn x) b)).2 := by
  obtain rfl := pathOf_of hR h
  rfl

/-! ## The first edge, kept -/

/-- Along two or more edges, a necessary term is its first edge's kept translation along the
    rest. -/
theorem ogden_boxtm_cons {A : VarType} {a : Ann A} {s : GW hF M₀} {i : ℕ}
    (b : Term σ ((ctxOfE (glat s i)).kView none) A a) (t : GW hF M₀) (hR : GR s t) (c c' : ℕ)
    (P : List ℕ) (h : t.1 = nodeOf s.1 (c :: c' :: P)) :
    ogden hT hO hM₀ s i (Ctx.Le.refl _) (.boxtm b) ⟨t, ⟨hR⟩⟩ =
      ogden hT hO hM₀ (stepW s c (born_step h)) (glstg s (stepW s c (born_step h)) i)
        (Ctx.Le.refl _) (.boxtm (eTrK hM₀ s c (born_step h) i b).2)
        ⟨t, ⟨(⟨c' :: P, pathOk_cons, h⟩ : GR (stepW s c (born_step h)) t)⟩⟩ := by
  rw [ogden_boxtm_path (Ctx.Le.refl _) b t hR (c :: c' :: P) h (pathOk_cons),
    ogden_boxtm_path (Ctx.Le.refl _) _ t _ (c' :: P) h (pathOk_cons),
    Term.mono_refl, Term.mono_refl]
  rfl

/-! ## `dup` -/

/-- ⭐**`dup` along paths**: `□□` of the shifted body reads, two arrows on, what `□` of the body
    reads along the composite. -/
theorem ogden_dup : ∀ (P : List ℕ) (s v : GW hF M₀) (_ : v.1 = nodeOf s.1 P)
    (_ : PathOk P)
    (i : ℕ) {A : VarType} {a : Ann A} (b : Term σ ((ctxOfE (glat s i)).kView none) A a)
    (hR : GR s v) (u : GAcc hF M₀ v),
    ogden hT hO hM₀ s i (Ctx.Le.refl _)
        (.boxtm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat s i))) b)))
        ⟨v, ⟨hR⟩⟩ u =
      ogden hT hO hM₀ s i (Ctx.Le.refl _) (.boxtm b) ⟨u.1, ⟨gtrans hR u.2.down⟩⟩
  | [], s, v, h, hP, i, _, _, b, hR, ⟨u, ⟨hu⟩⟩ => by
      have hT := hP.T_of_nil
      obtain rfl : v = s := gw_eq h
      rw [ogden_boxtm_path (Ctx.Le.refl _) _ v hR [] h hP, Term.mono_refl]
      have hsh := sig_boxtm (Term.collapse_shift_self (m := 0)
        (Ctx.shifts_boxIn_boxIn hF (ctxOfE (glat v i)))
        (Ctx.collapses_boxIn_self hT (ctxOfE (glat v i))).boxIn (Ctx.Le.refl _) b)
      rw [Term.mono_refl] at hsh
      change ogden _ _ hM₀ v i (Ctx.Le.refl _) (Term.mono (glat_le_of_eq h i)
        (Term.collapse (Ctx.collapses_boxIn_self hT _) (Term.boxtm _))) ⟨u, ⟨hu⟩⟩ = _
      rw [ogden_mono]
      exact (congrFun (ogden_sigma _ hsh) _).trans (congrFun (ogden_congr _ _ _ _ _ _) _)
  | [c], s, ⟨v, hv⟩, h, _, i, _, _, b, hR, ⟨u, ⟨hu⟩⟩ => by
      change v = c :: s.1 at h
      subst h
      obtain ⟨Q, hQ, hq⟩ := hu
      rcases Q with _ | ⟨c', Q'⟩
      · have hT := hQ.T_of_nil
        obtain rfl : u = ⟨c :: s.1, hv⟩ := gw_eq hq
        rw [ogden_boxtm_path (Ctx.Le.refl _) _ ⟨c :: s.1, hv⟩ hR [c] rfl (pathOk_cons),
          Term.mono_refl]
        change ogden _ _ hM₀ ⟨c :: s.1, hv⟩ (glstg s ⟨c :: s.1, hv⟩ i) (Ctx.Le.refl _)
          (.boxtm (pTrK hM₀ s ⟨c :: s.1, hv⟩ [c] rfl i b).2) ⟨⟨c :: s.1, hv⟩, ⟨⟨[], hQ, hq⟩⟩⟩ =
          _
        rw [ogden_boxtm_path (Ctx.Le.refl _) _ ⟨c :: s.1, hv⟩ _ [] hq hQ, Term.mono_refl,
          ogden_boxtm_path (Ctx.Le.refl _) b ⟨c :: s.1, hv⟩ _ [c] rfl pathOk_cons,
          Term.mono_refl]
        change ogden _ _ hM₀ _ _ (Ctx.Le.refl _) (Term.mono (glat_le_of_eq hq _)
          (Term.collapse _ (pTrK hM₀ s ⟨c :: s.1, hv⟩ [c] rfl i b).2)) = _
        rw [ogden_mono]
        exact (ogden_sigma _ (collapse_pTrK hT s _ [c] rfl pathOk_cons i b)).trans
          (ogden_congr _ _ _ _ _ _)
      rw [ogden_boxtm_path (Ctx.Le.refl _) _ ⟨c :: s.1, hv⟩ hR [c] rfl (pathOk_cons),
        ogden_boxtm_cons b u _ c c' Q' hq, Term.mono_refl]
      rfl
  | c :: c₂ :: P, s, v, h, _, i, _, _, b, hR, ⟨u, ⟨hu⟩⟩ => by
      have hR' : GR (stepW s c (born_step h)) v := ⟨c₂ :: P, pathOk_cons, h⟩
      rw [ogden_boxtm_cons _ v hR c c₂ P h]
      refine (congrFun (congrFun (ogden_sigma (Ctx.Le.refl _)
        (eTrK_dup s c (born_step h) i b)) ⟨v, ⟨hR'⟩⟩) ⟨u, ⟨hu⟩⟩).trans ?_
      refine (ogden_dup (c₂ :: P) (stepW s c (born_step h)) v h (pathOk_cons) _
        (eTrK hM₀ s c (born_step h) i b).2 hR' ⟨u, ⟨hu⟩⟩).trans ?_
      obtain ⟨Q, -, hq⟩ := hu
      have hu' : u.1 = nodeOf s.1 (c :: c₂ :: (P ++ Q)) := by
        rw [hq, h, ← nodeOf_append]
        rfl
      exact (ogden_boxtm_cons b u _ c c₂ (P ++ Q) hu').symm

/-! ## Keeping possible objects -/

variable (hM₀) in
/-- ⭐A possible object kept along an arrow: the arrows on from there whose composite is in its
    extent, with the same contents.  No shape. -/
noncomputable def ogkeep {A : VarType} {s : GW hF M₀} (o : OGRDom hM₀ (.VTypeDia A) s)
    (v : GAcc hF M₀ s) : OGRDom hM₀ (.VTypeDia A) v.1 :=
  ⟨{b | (⟨b.1, ⟨gtrans v.2.down b.2.down⟩⟩ : GAcc hF M₀ s) ∈ o.E},
    fun b => o.c ⟨⟨b.1.1, ⟨gtrans v.2.down b.1.2.down⟩⟩, b.2⟩⟩

/-- Keeping along the world's own arrow is the object itself. -/
theorem ogkeep_refl {A : VarType} {s : GW hF M₀} (o : OGRDom hM₀ (.VTypeDia A) s)
    (hR : GR s s) : ogkeep hM₀ o ⟨s, ⟨hR⟩⟩ = o :=
  og_pos_ext_E (Set.ext fun ⟨_, ⟨_⟩⟩ => Iff.rfl) (fun ⟨_, ⟨_⟩⟩ _ _ => rfl)

/-- Keeping along an arrow of two or more edges is keeping the first edge's kept translation
    along the rest. -/
theorem ogkeep_cons {A : VarType} {a : Ann A} {s : GW hF M₀} {i : ℕ} (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a) (v : GW hF M₀) (hR : GR s v) (c c₂ : ℕ)
    (P : List ℕ) (h : v.1 = nodeOf s.1 (c :: c₂ :: P)) :
    ogkeep hM₀ (ogden hT hO hM₀ s i (Ctx.Le.refl _) (.diatm x hx b)) ⟨v, ⟨hR⟩⟩ =
      ogkeep hM₀ (ogden hT hO hM₀ (stepW s c (born_step h))
          (glstg s (stepW s c (born_step h)) i)
          (Ctx.Le.refl _) (.diatm (wit (stepW s c (born_step h)) x)
            (wit_ref hM₀ (born_step h) i hx) (eTrKX hM₀ s c (born_step h) i x hx b).2))
        ⟨v, ⟨(⟨c₂ :: P, pathOk_cons, h⟩ : GR (stepW s c (born_step h)) v)⟩⟩ := by
  refine og_pos_ext_E (Set.ext fun ⟨t, ⟨ht⟩⟩ => ?_) (fun ⟨t, ⟨ht⟩⟩ hp hq => ?_)
  · obtain ⟨Q, -, hq⟩ := ht
    have ht' : t.1 = nodeOf s.1 (c :: c₂ :: (P ++ Q)) := by
      rw [hq, h, ← nodeOf_append]
      rfl
    dsimp only [ogkeep, OGRDom.E, Set.mem_setOf_eq]
    exact (ogden_diatm_mem _ _ _ _ t _ _ ht').trans
      (ogden_diatm_mem _ _ _ _ t _ (c₂ :: (P ++ Q)) ht').symm
  · obtain ⟨Q, -, hq'⟩ := ht
    have ht' : t.1 = nodeOf s.1 (c :: c₂ :: (P ++ Q)) := by
      rw [hq', h, ← nodeOf_append]
      rfl
    dsimp only [ogkeep, OGRDom.E, OGRDom.c, Set.mem_setOf_eq] at hp hq ⊢
    refine (ogden_diatm_cont _ _ _ _ t _ _ ht' hp).trans (Eq.trans ?_
      (ogden_diatm_cont _ _ _ _ t _ (c₂ :: (P ++ Q)) ht' hq).symm)
    rw [Term.mono_refl, Term.mono_refl]
    rfl

/-- ⭐**`dkeep` along paths**: `□◇_{x.keep}` of the shifted body is, along each arrow, the possible
    object kept along it. -/
theorem ogden_dkeep : ∀ (P : List ℕ) (s v : GW hF M₀) (_ : v.1 = nodeOf s.1 P)
    (_ : PathOk P)
    (i : ℕ) {A : VarType} {a : Ann A} (x : VarSymb)
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X))
    (u : Term σ ((ctxOfE (glat s i)).diaIn x) A a) (hR : GR s v),
    ogden hT hO hM₀ s i (Ctx.Le.refl _)
        (.boxtm (.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE (glat s i)) x) u))) ⟨v, ⟨hR⟩⟩ =
      ogkeep hM₀ (ogden hT hO hM₀ s i (Ctx.Le.refl _) (.diatm x hx u)) ⟨v, ⟨hR⟩⟩
  | [], s, v, h, hP, i, _, _, x, hx, u, hR => by
      have hT := hP.T_of_nil
      obtain rfl : v = s := gw_eq h
      rw [ogkeep_refl, ogden_boxtm_path (Ctx.Le.refl _) _ v hR [] h hP, Term.mono_refl]
      have hsh := sig_diatm (hx := hx) (hx' := hx)
        ((Term.collapse_shift_self (m := 0) (Ctx.shifts_diaIn_keep hF (ctxOfE (glat v i)) x)
          ((Ctx.collapses_boxIn_self hT (ctxOfE (glat v i))).diaIn (.step x .keep))
          (Ctx.Le.refl _) u).trans (congrArg (Sigma.mk _) (Term.mono_refl _ u)))
      change ogden _ _ hM₀ v i (Ctx.Le.refl _) (Term.mono (glat_le_of_eq h i)
        (Term.collapse (Ctx.collapses_boxIn_self hT _) (Term.diatm _ _ _))) = _
      rw [ogden_mono]
      exact (ogden_sigma _ hsh).trans (ogden_congr _ _ _ _ _ _)
  | [c], s, ⟨v, hv⟩, h, _, i, _, _, x, hx, u, hR => by
      change v = c :: s.1 at h
      subst h
      rw [ogden_boxtm_path (Ctx.Le.refl _) _ ⟨c :: s.1, hv⟩ hR [c] rfl (pathOk_cons),
        Term.mono_refl]
      change ogden _ _ hM₀ (stepW s c hv) _ (Ctx.Le.refl _) (.diatm (wit (stepW s c hv) x)
        (wit_ref hM₀ hv i hx) (eTrKX hM₀ s c hv i x hx u).2) = _
      refine og_pos_ext_E (Set.ext fun ⟨t, ⟨ht⟩⟩ => ?_) (fun ⟨t, ⟨ht⟩⟩ hp hq => ?_)
      · obtain ⟨Q, hQ, hq⟩ := ht
        rcases Q with _ | ⟨c', Q'⟩
        · obtain rfl : t = stepW s c hv := gw_eq hq
          exact (ogden_diatm_mem _ _ _ _ _ _ [] hq).trans
            (ogden_diatm_mem (hM₀ := hM₀) (Ctx.Le.refl _) x hx u _ (gtrans hR ⟨_, hQ, hq⟩)
              [c] rfl).symm
        exact (ogden_diatm_mem _ _ _ _ t _ (c' :: Q') hq).trans
          (ogden_diatm_mem (hM₀ := hM₀) (Ctx.Le.refl _) x hx u t (gtrans hR ⟨_, hQ, hq⟩)
            (c :: c' :: Q') hq).symm
      · obtain ⟨Q, hQ, hq'⟩ := ht
        dsimp only [ogkeep, OGRDom.E, OGRDom.c]
        have hq₂ : (⟨t, ⟨gtrans hR ⟨_, hQ, hq'⟩⟩⟩ : GAcc hF M₀ s) ∈
            (ogden hT hO hM₀ s i (Ctx.Le.refl _) (.diatm x hx u)).E := hq
        rcases Q with _ | ⟨c', Q'⟩
        · obtain rfl : t = stepW s c hv := gw_eq hq'
          refine (ogden_diatm_cont _ _ _ _ _ _ [] hq' hp).trans (Eq.trans ?_
            (ogden_diatm_cont _ _ _ _ _ _ [c] rfl hq₂).symm)
          unfold ogContent
          rw [pTrXK_nil, Term.mono_refl, Term.mono_refl]
          rfl
        refine (ogden_diatm_cont _ _ _ _ t _ (c' :: Q') hq' hp).trans (Eq.trans ?_
          (ogden_diatm_cont _ _ _ _ t _ (c :: c' :: Q') hq' hq₂).symm)
        rw [Term.mono_refl, Term.mono_refl]
        rfl
  | c :: c₂ :: P, s, v, h, _, i, _, _, x, hx, u, hR => by
      have hR' : GR (stepW s c (born_step h)) v := ⟨c₂ :: P, pathOk_cons, h⟩
      rw [ogden_boxtm_cons _ v hR c c₂ P h]
      refine (congrFun (ogden_sigma (Ctx.Le.refl _)
        (eTrK_dkeep s c (born_step h) i x hx u)) ⟨v, ⟨hR'⟩⟩).trans ?_
      refine (ogden_dkeep (c₂ :: P) (stepW s c (born_step h)) v h (pathOk_cons) _ _
        (wit_ref hM₀ (born_step h) i hx) (eTrKX hM₀ s c (born_step h) i x hx u).2 hR').trans ?_
      exact (ogkeep_cons x hx u v hR c c₂ P h).symm


/-! ## Reading at a name and the function algebra -/

/-- Applying a definable map commutes with reading at an identity name (M2's
    `selfTerm_applyG`). -/
theorem IdName.readAt_applyG {w : BWorld σ} {x : VarSymb} (d : BWorld.IdName hT hO w x)
    {j : ℕ} (hj : d.i₀ ≤ j) {A B : VarType} (g : GFunc σ A B) {a : Ann A}
    (t : Term σ ((w.ctx j).diaIn x) A a) :
    d.readAt hj (Canon.applyG g t).2 = Canon.applyG g (d.readAt hj t).2 := by
  simp only [BWorld.IdName.readAt]
  rw [applyG_readNames hO, Canon.applyG_collapse]

/-- ⭐**A necessary body moved into a `◇` view and read at the identity name denotes its
    collapse**: reading at the name leaves it alone (a world's language has no `at` step; M2's
    `rdenO_selfTerm_boxIn`). -/
theorem ogden_readAt_boxIn {t : GW hF M₀} {y : VarSymb}
    (d : BWorld.IdName hT hO (ogw hM₀ t) y) {K : ℕ} (hK : d.i₀ ≤ K) {Γ : Ctx}
    (e : Γ.Le (ctxOfE (glat t K))) (hy : ∃ X, Γ.ref y = some (.VTypeDia X)) {A : VarType}
    {a : Ann A} (b : Term σ Γ.boxIn A a) (L : (Γ.diaIn y).Le ((ctxOfE (glat t K)).diaIn y)) :
    ogden hT hO hM₀ t K (Ctx.Le.refl _)
        (d.readAt hK (Term.mono L (Term.mono (Ctx.le_boxIn_diaIn Γ y) b))).2 =
      ogden hT hO hM₀ t K e (Term.collapse (Ctx.collapses_boxIn_self hT Γ) b) := by
  have hna : Γ.RefFix (TCanon.nameAt y d.c) 0 :=
    fun v T hv => Ctx.RefFix.of_noTopAt (ctxOfE_noTopAt _) v T (e.ref hv)
  have R₀ : Ctx.ReadsNames (TCanon.nameAt y d.c) 0 Γ (ctxOfE (glat t K)) := by
    refine Ctx.ReadsNames.of_raw (fun v T hlp hv => ?_) (fun z X hz => e.wit z X hz)
      (fun _ z n hzn => ?_)
    · have hr : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
      rw [hna v T hr]
      exact e.ref hr
    · obtain ⟨rfl, rfl⟩ := TCanon.nameAt_eq hzn
      obtain ⟨X, hX⟩ := hy
      have h₁ : ((ogw hM₀ t).ctx K).ref _ = _ := e.ref hX
      rw [d.decl hK] at h₁
      cases h₁
      exact ⟨_, hX, d.declName hK⟩
  simp only [BWorld.IdName.readAt]
  rw [Term.mono_mono, Term.collapse_mono (Ctx.collapses_boxIn_self hT Γ)
      (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨_, d.decl hK⟩) _
      (e.trans (Ctx.le_optInT _ y)) b,
    Term.readNames_mono R₀ _ _ (Ctx.Le.refl _), ogden_mono]
  exact (ogden_sigma _ (Term.readNames_noAt R₀ e hna _)).trans (ogden_mono _ _ _ _ _)

/-- Kept along a path and read at the name, a possible term's content commutes with applying a
    map. -/
theorem ogContent_applyG {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A C : VarType}
    (g : GFunc σ A C) {a : Ann A} (u : Term σ ((ctxOfE (glat s i)).kView (some x)) A a) :
    ogContent hm hx (Canon.applyG g u).2 = Canon.applyG g (ogContent hm hx u).2 := by
  unfold ogContent
  rw [pTrXK_applyG, ← IdName.readAt_applyG, Canon.applyG_mono]

/-- Kept along a path and read at the name, a pair's content is the pair of contents. -/
theorem ogContent_pair {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A C : VarType} {a₁ : Ann A}
    {a₂ : Ann C} (b : Term σ ((ctxOfE (glat s i)).kView (some x)) A a₁)
    (d : Term σ ((ctxOfE (glat s i)).kView (some x)) C a₂) :
    ogContent hm hx (.pair b d) = ⟨_, .pair (ogContent hm hx b).2 (ogContent hm hx d).2⟩ := by
  unfold ogContent
  rw [pTrXK_pair]
  rfl

/-- The necessary part of a `strength` pair, kept along a path and read at the name, denotes the
    necessary term along the path. -/
theorem ogContent_box {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} (hP : PathOk P)
    {x : VarSymb} (hm : OGMem hT hO hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView none) A a) :
    ogden hT hO hM₀ t _ (Ctx.Le.refl _)
        (ogContent hm hx (Term.mono (Ctx.le_boxIn_diaIn _ x) b)).2 =
      ogden hT hO hM₀ t (pstg s t P h i) (Ctx.Le.refl _) (pTr hM₀ s t P h hP i b).2 := by
  unfold ogContent
  rw [pTrXK_box]
  have hK := le_max_left (pstg s t P h i) hm.name.i₀
  refine (ogden_readAt_boxIn hm.name (le_max_right _ _) (gle hM₀ t hK)
    (kw_decl hM₀ s t P h i hx) _ _).trans ?_
  refine (ogden_congr _ _ _ (pstg s t P h i) _ (Ctx.Le.refl _)).trans ?_
  exact ogden_sigma _ (collapse_pTrK hT s t P h hP i b)

/-! ## The function algebra on raw objects -/

variable (hM₀) in
/-- ⭐The function algebra on raw objects.  `extract` reads a necessary object along the world's
    own arrow, `dup` along the composite arrow; `dkeep` keeps a possible object (`ogkeep`). -/
noncomputable def ograwEval :
    {A C : VarType} → GFunc σ A C → (s : GW hF M₀) → OGRDom hM₀ A s → OGRDom hM₀ C s
  | _, _, .id _, _, o => o
  | _, _, .comp g f, s, o => ograwEval g s (ograwEval f s o)
  | _, _, .fst, _, o => o.1
  | _, _, .snd, _, o => o.2
  | _, _, .pair f g, s, o => (ograwEval f s o, ograwEval g s o)
  | _, _, .unit _, _, _ => PUnit.unit
  | _, _, .func f args, s, o => (ogw hM₀ s).canonFunc f (fun k => ograwEval (args k) s o)
  | _, _, .boxMap f, _, o => fun a => ograwEval f a.1 (o a)
  | _, _, .boxPair _ _, _, o => fun a => (o.1 a, o.2 a)
  | _, _, .boxUnit, _, _ => fun _ => PUnit.unit
  | _, _, .diaMap f, _, o => ⟨o.E, fun a => ograwEval f a.1.1 (o.c a)⟩
  | _, _, .strength _ _, _, o => ⟨o.2.E, fun a => (o.1 a.1, o.2.c a)⟩
  | _, _, .extract hT', s, o => o ⟨s, ⟨grefl hT' s⟩⟩
  | _, _, .dup _, _, o => fun v u => o ⟨u.1, ⟨gtrans v.2.down u.2.down⟩⟩
  | _, _, .dkeep _, _, o => fun v => ogkeep hM₀ o v

theorem ogden_varTerm {Γ : Ctx} (s : GW hF M₀) (i : ℕ) (e : Γ.Le (ctxOfE (glat s i))) :
    ∀ p : (Σ b : Ann .Var, Term σ Γ .Var b),
      ogden hT hO hM₀ s i e (Canon.varTerm p) = ogden hT hO hM₀ s i e p.2
  | ⟨.var, _⟩ => rfl

theorem ogden_var_mono {Γ : Ctx} {s : GW hF M₀} {i : ℕ} (e : Γ.Le (ctxOfE (glat s i))) :
    ∀ u : Term σ Γ .Var .var, ogden hT hO hM₀ s i e u = (ogw hM₀ s).cls i (Term.mono e u)
  | .var _ _ => rfl
  | .func _ => rfl

/-- ⭐**Denoting a map applied to a term is applying the map to the denotation.**  Along a path,
    applying commutes with translating and with reading at the name (`pTr_applyG`,
    `ogContent_applyG`); `strength`'s necessary part is read by `ogContent_box`; `dup` and `dkeep`
    are `ogden_dup` and `ogden_dkeep`. -/
theorem ogden_applyG :
    ∀ {A C : VarType} (g : GFunc σ A C) {Γ : Ctx} {a : Ann A} (t : Term σ Γ A a)
      (s : GW hF M₀) (i : ℕ) (e : Γ.Le (ctxOfE (glat s i))),
    ogden hT hO hM₀ s i e (Canon.applyG g t).2 = ograwEval hM₀ g s (ogden hT hO hM₀ s i e t)
  | _, _, .id _, _, _, _, _, _, _ => rfl
  | _, _, .comp g f, _, _, t, s, i, e =>
      (ogden_applyG g _ s i e).trans (congrArg (ograwEval hM₀ g s) (ogden_applyG f t s i e))
  | _, _, .fst, _, _, .pair _ _, _, _, _ => rfl
  | _, _, .snd, _, _, .pair _ _, _, _, _ => rfl
  | _, _, .pair f g, _, _, t, s, i, e =>
      Prod.ext (ogden_applyG f t s i e) (ogden_applyG g t s i e)
  | _, _, .unit _, _, _, _, _, _, _ => rfl
  | _, _, .func f args, _, _, t, s, i, e => by
      change ogden _ _ hM₀ s i e (.func _) =
        (ogw hM₀ s).canonFunc f (fun k => ograwEval hM₀ (args k) s (ogden hT hO hM₀ s i e t))
      have hk : (fun k => ograwEval hM₀ (args k) s (ogden hT hO hM₀ s i e t)) =
          fun k => (ogw hM₀ s).cls i (Term.mono e (Canon.varTerm (Canon.applyG (args k) t))) := by
        funext k
        rw [← ogden_applyG (args k) t s i e, ← ogden_varTerm, ogden_var_mono]
      rw [hk, BWorld.canonFunc_cls, ogden_var_mono, Term.mono_fill, Spine.mono_ofFn]
      rfl
  | _, _, .boxMap f, _, _, .boxtm b, s, i, e => funext fun a => by
      obtain ⟨t, ⟨hR⟩⟩ := a
      change ogden _ _ hM₀ s i e (.boxtm (Canon.applyG f b).2) ⟨t, ⟨hR⟩⟩ =
        ograwEval hM₀ f t (ogden hT hO hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩)
      rw [ogden_boxtm_path e _ t hR _ (pathOf_eq hR) (pathOf_ok hR),
        ogden_boxtm_path e b t hR _ (pathOf_eq hR) (pathOf_ok hR)]
      refine (ogden_sigma (Ctx.Le.refl _)
        ((pTr_sigma hM₀ _ _ _ _ _ _ (Canon.applyG_mono f e.boxIn b).symm).trans
          (pTr_applyG f _ _ _ _ _ _ _))).trans ?_
      exact ogden_applyG f _ t _ (Ctx.Le.refl _)
  | _, _, .boxPair _ _, _, _, .pair (.boxtm b) (.boxtm c), s, i, e => funext fun a => by
      obtain ⟨t, ⟨hR⟩⟩ := a
      change ogden _ _ hM₀ s i e (.boxtm (.pair b c)) ⟨t, ⟨hR⟩⟩ =
        (ogden hT hO hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩, ogden hT hO hM₀ s i e (.boxtm c) ⟨t, ⟨hR⟩⟩)
      rw [ogden_boxtm_path e _ t hR _ (pathOf_eq hR) (pathOf_ok hR),
        ogden_boxtm_path e b t hR _ (pathOf_eq hR) (pathOf_ok hR),
        ogden_boxtm_path e c t hR _ (pathOf_eq hR) (pathOf_ok hR)]
      exact ogden_sigma (Ctx.Le.refl _) (pTr_pair _ _ _ _ _ _ _ _)
  | _, _, .boxUnit, _, _, .unit, _, _, _ => funext fun _ => rfl
  | _, _, .diaMap f, Γ, _, .diatm x hx c, s, i, e =>
      og_pos_ext (funext fun a => by
        obtain ⟨⟨t, ⟨hR⟩⟩, hm⟩ := a
        change ogden _ _ hM₀ t _ (Ctx.Le.refl _)
            (ogContent hm _ (Term.mono (e.diaIn x) (Canon.applyG f c).2)).2 =
          ograwEval hM₀ f t (ogden _ _ hM₀ t _ (Ctx.Le.refl _)
            (ogContent hm _ (Term.mono (e.diaIn x) c)).2)
        refine (ogden_sigma _ ((ogContent_sigma _ _
          (Canon.applyG_mono f (e.diaIn x) c).symm).trans (ogContent_applyG _ _ f _))).trans ?_
        exact ogden_applyG f _ t _ (Ctx.Le.refl _))
  | _, _, .strength _ _, Γ, _, .pair (.boxtm b) (.diatm x hx c), s, i, e =>
      og_pos_ext (funext fun a => by
        obtain ⟨⟨t, ⟨hR⟩⟩, hm⟩ := a
        have hb : Term.mono (e.diaIn x) (Term.mono (Ctx.le_boxIn_diaIn Γ x) b) =
            Term.mono (Ctx.le_boxIn_diaIn _ x) (Term.mono e.boxIn b) := by
          rw [Term.mono_mono, Term.mono_mono]
        change ogden _ _ hM₀ t _ (Ctx.Le.refl _)
            (ogContent hm _ (Term.pair (Term.mono (e.diaIn x)
              (Term.mono (Ctx.le_boxIn_diaIn Γ x) b)) (Term.mono (e.diaIn x) c))).2 =
          (ogden hT hO hM₀ s i e (.boxtm b) ⟨t, ⟨hR⟩⟩,
            ogden _ _ hM₀ t _ (Ctx.Le.refl _) (ogContent hm _ (Term.mono (e.diaIn x) c)).2)
        rw [ogContent_pair]
        refine Prod.ext ?_ rfl
        change ogden _ _ hM₀ t _ (Ctx.Le.refl _)
            (ogContent hm _ (Term.mono (e.diaIn x) (Term.mono (Ctx.le_boxIn_diaIn Γ x) b))).2 =
          _
        rw [hb, ogContent_box (pathOf_ok hR),
          ogden_boxtm_path e b t hR _ (pathOf_eq hR) (pathOf_ok hR)])
  | _, _, .extract hT', _, _, .boxtm b, s, i, e => by
      change ogden _ _ hM₀ s i e (Term.collapse _ b) =
        ogden hT hO hM₀ s i e (.boxtm b) ⟨s, ⟨grefl hT' s⟩⟩
      rw [ogden_boxtm_path e b s (grefl hT' s) [] rfl (Or.inr hT')]
      change _ = ogden _ _ hM₀ s i (Ctx.Le.refl _)
        (Term.mono _ (Term.collapse _ (Term.mono e.boxIn b)))
      rw [Term.collapse_mono (Ctx.collapses_boxIn_self hT' _) (Ctx.collapses_boxIn_self hT' _)
        e.boxIn e, Term.mono_mono, ogden_mono]
  | _, _, .dup _, Γ, _, .boxtm b, s, i, e => funext fun v => funext fun u => by
      obtain ⟨v, ⟨hR⟩⟩ := v
      refine (congrFun (congrFun (ogden_mono e
        (.boxtm (.boxtm (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b))) s i (Ctx.Le.refl _))
          ⟨v, ⟨hR⟩⟩) u).symm.trans ?_
      refine Eq.trans ?_ (congrFun (ogden_mono e (.boxtm b) s i (Ctx.Le.refl _))
        ⟨u.1, ⟨gtrans hR u.2.down⟩⟩)
      change ogden _ _ hM₀ s i (Ctx.Le.refl _) (.boxtm (.boxtm (Term.mono e.boxIn.boxIn
          (Term.shift (Ctx.shifts_boxIn_boxIn hF Γ) b)))) ⟨v, ⟨hR⟩⟩ u =
        ogden _ _ hM₀ s i (Ctx.Le.refl _) (.boxtm (Term.mono e.boxIn b))
          ⟨u.1, ⟨gtrans hR u.2.down⟩⟩
      rw [← Term.shift_mono (Ctx.shifts_boxIn_boxIn hF Γ) (Ctx.shifts_boxIn_boxIn hF _) e.boxIn
        e.boxIn.boxIn b]
      exact ogden_dup (pathOf hR) s v (pathOf_eq hR) (pathOf_ok hR) i _ hR u
  | _, _, .dkeep _, Γ, _, .diatm x hx c, s, i, e => funext fun v => by
      obtain ⟨v, ⟨hR⟩⟩ := v
      refine (congrFun (ogden_mono e
        (.boxtm (.diatm (.step x .keep) (Ctx.exists_keep_dia hF hx)
          (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) c))) s i (Ctx.Le.refl _))
          ⟨v, ⟨hR⟩⟩).symm.trans ?_
      refine Eq.trans ?_ (congrArg (fun o => ogkeep hM₀ o ⟨v, ⟨hR⟩⟩)
        (ogden_mono e (.diatm x hx c) s i (Ctx.Le.refl _)))
      change ogden _ _ hM₀ s i (Ctx.Le.refl _) (.boxtm (.diatm (.step x .keep) _
          (Term.mono (e.boxIn.diaIn (.step x .keep))
            (Term.shift (Ctx.shifts_diaIn_keep hF Γ x) c)))) ⟨v, ⟨hR⟩⟩ =
        ogkeep hM₀ (ogden _ _ hM₀ s i (Ctx.Le.refl _) (.diatm x _ (Term.mono (e.diaIn x) c)))
          ⟨v, ⟨hR⟩⟩
      rw [← Term.shift_mono (Ctx.shifts_diaIn_keep hF Γ x) (Ctx.shifts_diaIn_keep hF _ x)
        (e.diaIn x) (e.boxIn.diaIn (.step x .keep)) c]
      exact ogden_dkeep (pathOf hR) s v (pathOf_eq hR) (pathOf_ok hR) i x _ _ hR

/-- ⭐Definable objects are closed under the function algebra. -/
theorem ogdefinable_rawEval {A C : VarType} (g : GFunc σ A C) {s : GW hF M₀}
    {o : OGRDom hM₀ A s} (h : OGDefinable hT hO hM₀ A s o) :
    OGDefinable hT hO hM₀ C s (ograwEval hM₀ g s o) := by
  obtain ⟨i, a, t, rfl⟩ := h
  exact ⟨i, _, (Canon.applyG g t).2, ogden_applyG g t s i _⟩

end GArrow

end V12M
