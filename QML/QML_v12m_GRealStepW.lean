import QML.QML_v12m_GRealWit

/-!
# QML v12m — the growing tree: a realisation step's child, with witnesses

The child grown by a realisation step with arrow witnesses in force is the list
`realE (.decl A) tl` (docs §12.57, step 3 (D), "step 1c").  This file links it to the
realisation `grealise_consistentW` speaks about: its context is the base with `A.gc` at
`tl.length` and the realisation `realR` of the new root's witnesses (⭐`ctxOfE_realE`), and the
realisation's translation is the edge substitution with witnesses at the grown witness map
`gextW` (⭐`gextArrowW_cast`).

* Witness roots commute (`Ctx.addWit_comm`, `Ctx.addWits_reverse`), and a block of witness entries
  is a realisation (`ctxOfE_wits_append`).
* `realR`: the realisation of a step, `realR_wits`, `realR_fresh`.
-/

namespace V12M

variable [ModalSys]

/-! ## Witness roots commute -/

theorem Ctx.addWit_wit_eq (Γ : Ctx) (u : ℕ) (X : VarType) (z : VarSymb) :
    (Γ.addWit u X).wit z = if z.rt = .free u then
      (if ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧ z = .root (.free u) then some X
        else none)
    else Γ.wit z := rfl

/-- ⭐Witness roots at different roots commute. -/
theorem Ctx.addWit_comm (Γ : Ctx) {u u' : ℕ} (h : u ≠ u') (X X' : VarType) :
    (Γ.addWit u X).addWit u' X' = (Γ.addWit u' X').addWit u X := by
  refine Ctx.ext' (funext fun v => ?_) (funext fun z => ?_)
  · simp only [Ctx.addWit_apply]
    by_cases h₁ : v.rt = .free u <;> by_cases h₂ : v.rt = .free u' <;> simp_all
  · simp only [Ctx.addWit_wit_eq]
    by_cases h₁ : z.rt = .free u <;> by_cases h₂ : z.rt = .free u' <;> simp_all

namespace GArrow

open BArrow

theorem addWits_append (Δ : Ctx) : ∀ (R R' : WitReal),
    Δ.addWits (R ++ R') = (Δ.addWits R').addWits R
  | [], _ => rfl
  | (_, Y, u) :: R, R' => by
      change (Δ.addWits (R ++ R')).addWit u Y = ((Δ.addWits R').addWits R).addWit u Y
      rw [addWits_append Δ R R']

/-- A witness root not among a realisation's commutes past it. -/
theorem addWit_addWits (Δ : Ctx) {u : ℕ} (Y : VarType) : ∀ (R : WitReal),
    (∀ t ∈ R, t.2.2 ≠ u) → (Δ.addWit u Y).addWits R = (Δ.addWits R).addWit u Y
  | [], _ => rfl
  | (y, Y', u') :: R, h => by
      change ((Δ.addWit u Y).addWits R).addWit u' Y' = ((Δ.addWits R).addWit u' Y').addWit u Y
      rw [addWit_addWits Δ Y R fun t ht => h t (List.mem_cons_of_mem _ ht)]
      exact Ctx.addWit_comm _ (h _ List.mem_cons_self).symm _ _

/-- ⭐A realisation's witness roots, pairwise distinct, may be added in either order. -/
theorem addWits_reverse (Δ : Ctx) : ∀ (R : WitReal), (R.map fun t => t.2.2).Nodup →
    Δ.addWits R.reverse = Δ.addWits R
  | [], _ => rfl
  | (y, Y, u) :: R, h => by
      have h' := List.nodup_cons.mp h
      rw [List.reverse_cons, addWits_append]
      change (Δ.addWit u Y).addWits R.reverse = (Δ.addWits R).addWit u Y
      rw [addWits_reverse _ R h'.2]
      refine addWit_addWits Δ Y R fun t ht e => h'.1 ?_
      exact List.mem_map.mpr ⟨t, ht, e⟩

/-- ⭐**A block of witness entries is a realisation**: entries `wit Yᵢ` on top of `base`, oldest
    at `base.length`, are the realisation with roots `base.length + i`, newest first. -/
theorem ctxOfE_wits_append : ∀ (R : WitReal) (base : List Entry),
    (∀ i (h : i < R.length), R[i].2.2 = base.length + i) →
    ctxOfE ((R.map fun t => Entry.wit t.2.1).reverse ++ base) = (ctxOfE base).addWits R.reverse
  | [], _, _ => rfl
  | (y, Y, u) :: R, base, h => by
      have hu : u = base.length := by simpa using h 0 (by simp)
      have ih := ctxOfE_wits_append R (.wit Y :: base) fun i hi => by
        have := h (i + 1) (by simpa using hi)
        simp only [List.getElem_cons_succ] at this
        simp only [List.length_cons]
        omega
      rw [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, ih,
        List.reverse_cons, addWits_append, ctxOfE_cons_wit, hu]
      rfl

/-! ## The realisation of a step -/

/-- ⭐**The realisation of a step**: the parent's new root `ns`'s witnesses, in path order, at
    their witness roots in the child `realE (.decl A) tl`. -/
def realR (ns : ℕ) (A : VarType) (tl : List Entry) : WitReal :=
  if ModalSys.arrowWit then
    A.diaPaths.map fun q => ((VarSymb.root (.free ns)).ext q.1, q.2, realWit (.decl A) tl q.1)
  else []

theorem realR_wits (ns : ℕ) (A : VarType) (tl : List Entry) :
    WitReal.wits (realR ns A tl) = rWits ns A := by
  unfold realR rWits WitReal.wits
  split_ifs
  · rw [List.map_map]
    rfl
  · rfl

theorem realR_roots_nodup (ns : ℕ) (A : VarType) (tl : List Entry) :
    ((realR ns A tl).map fun t => t.2.2).Nodup := by
  unfold realR
  split_ifs
  · have e₂ : (A.diaPaths.map fun q =>
          ((VarSymb.root (.free ns)).ext q.1, q.2, realWit (.decl A) tl q.1)).map
            (fun t => t.2.2) = (A.diaPaths.map Prod.fst).map (realWit (.decl A) tl) := by
      rw [List.map_map, List.map_map]
      rfl
    rw [e₂]
    refine List.Nodup.map_on (fun p hp p' _ e => ?_) (VarType.diaPaths_nodup A)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact realWit_inj tl hq e
  · exact List.nodup_nil

/-- The realisation is fresh over any entry `b` on top of `tl` (the `gc` image, or a lift's
    residual). -/
theorem realR_freshB (ns : ℕ) (A : VarType) (b : Entry) (tl : List Entry) :
    (realR ns A tl).Fresh (ctxOfE (b :: tl)) := by
  refine ⟨fun t ht => ?_, realR_roots_nodup ns A tl⟩
  unfold realR at ht
  split_ifs at ht
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp ht
    exact ctxOfE_fresh (by simp [realWit])
  · cases ht

theorem realR_fresh (ns : ℕ) (A : VarType) (tl : List Entry) :
    (realR ns A tl).Fresh (ctxOfE (.decl A.gc :: tl)) :=
  realR_freshB ns A _ tl

theorem mem_realR {ns : ℕ} {A : VarType} {tl : List Entry} {t : VarSymb × VarType × ℕ}
    (ht : t ∈ realR ns A tl) :
    t.1.rt = .free ns ∧ t.2.2 = realWit (.decl A) tl t.1.path := by
  unfold realR at ht
  split_ifs at ht
  · obtain ⟨q, -, rfl⟩ := List.mem_map.mp ht
    refine ⟨VarSymb.ext_rt _ _, ?_⟩
    change realWit _ _ q.1 = realWit _ _ ((VarSymb.root (.free ns)).ext q.1).path
    rw [VarSymb.ext_path]
    rfl
  · cases ht

/-- ⭐**A root's witness block over any entry `b`** is the realisation of its witnesses on top
    of `b :: tl` (a realisation step's child, `b` the `gc` image; a lift's, `b` the residual). -/
theorem ctxOfE_witsB (ns : ℕ) (A : VarType) (b : Entry) (tl : List Entry) :
    ctxOfE ((Entry.decl A).wits ++ b :: tl) = (ctxOfE (b :: tl)).addWits (realR ns A tl) := by
  have e : (Entry.decl A).witsO = (realR ns A tl).map fun t => Entry.wit t.2.1 := by
    unfold Entry.witsO realR
    split_ifs
    · rw [List.map_map]
      rfl
    · rfl
  rw [Entry.wits, e, ctxOfE_wits_append, addWits_reverse _ _ (realR_roots_nodup ns A tl)]
  intro i hi
  unfold realR at hi ⊢
  split_ifs at hi ⊢ with hw
  · simp only [List.getElem_map, realWit, Entry.ty, List.length_cons]
    have hi' : i < A.diaPaths.length := by simpa using hi
    have := VarType.diaIdx_of_getElem (A := A) (j := i) (p := A.diaPaths[i].1)
      (Y := A.diaPaths[i].2) (List.getElem?_eq_getElem hi')
    rw [this]
  · simp at hi

/-- ⭐**The child of a realisation step** is the base with the committed root's image and its
    witnesses' roots. -/
theorem ctxOfE_realE (ns : ℕ) (A : VarType) (tl : List Entry) :
    ctxOfE (realE (.decl A) tl) = (ctxOfE (.decl A.gc :: tl)).addWits (realR ns A tl) :=
  ctxOfE_witsB ns A _ tl

/-! ## The grown edge -/

variable {σ : Signature}

/-- ⭐**The grown witness map**: the committed root `ns`'s witnesses at their witness roots in
    the child `realE (.decl A) tl`, the older ones where they were. -/
def gextW (fw : VarSymb → ℕ) (A : VarType) (ns : ℕ) (tl : List Entry) (y : VarSymb) : ℕ :=
  if y.rt = .free ns then realWit (.decl A) tl y.path else fw y

theorem suffix_realE_decl (A : VarType) (tl : List Entry) :
    (.decl A.gc :: tl) <:+ realE (.decl A) tl :=
  ⟨(Entry.decl A).wits, rfl⟩

/-- The grown item map types the grown view in the child. -/
theorem entOk_gextR (hF : ModalSys.Four = true) {A : VarType} {cl tl : List Entry}
    {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE cl).boxIn (ctxOfE tl) f) :
    EntOk (ctxOfE (.decl A :: cl)).boxIn (ctxOfE (realE (.decl A) tl))
      (gextF f A cl.length tl.length) :=
  (itemOk_gextF hF (ctxOfE_fresh le_rfl) (kOld_none _) hf).le
    (ctxOfE_le_of_suffix (suffix_realE_decl A tl))

/-- ⭐The grown witness map fits the grown view, over any entry `b` under the witness block. -/
theorem witOkE_gextWB {A : VarType} (b : Entry) {cl tl : List Entry} {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE cl) (ctxOfE tl) fw) :
    WitOkE (ctxOfE (.decl A :: cl)) (ctxOfE ((Entry.decl A).wits ++ b :: tl))
      (gextW fw A cl.length tl) := by
  intro y X hy
  unfold gextW
  split_ifs with hrt
  · have hm := mem_rWits (Γ := ctxOfE cl) hy hrt
    unfold rWits at hm
    split_ifs at hm with hwa
    · obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [VarSymb.ext_path]
      exact realWit_witB hwa b tl hq
    · cases hm
  · obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp hy
    rw [ctxOfE_cons_decl, Ctx.ref_insert_ne A hrt] at hr
    exact (ctxOfE_le_of_suffix (⟨(Entry.decl A).wits ++ [b], by simp⟩ :
      tl <:+ (Entry.decl A).wits ++ b :: tl)).wit _ _ (hw y X (Ctx.boxIn_wit.mpr ⟨hO, hk, hr⟩))

/-- ⭐The grown witness map fits the grown view. -/
theorem witOkE_gextW {A : VarType} {cl tl : List Entry} {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE cl) (ctxOfE tl) fw) :
    WitOkE (ctxOfE (.decl A :: cl)) (ctxOfE (realE (.decl A) tl)) (gextW fw A cl.length tl) :=
  witOkE_gextWB _ hw

/-! ## The realisation's translation is the grown edge's -/


theorem _root_.V12M.Subst.ty_buildR {Δ : Ctx} (θ₀ : Subst σ Δ) :
    ∀ (R : WitReal) (hR : R.Fresh Δ) (v : VarSymb),
      (Subst.buildR θ₀ R hR) v = (θ₀ v).mono (Ctx.le_addWits Δ R hR)
  | [], _, v => (SubE.mono_refl _ _).symm
  | (y, Y, u) :: R, hR, v => by
      change SubE.mono _ ((Subst.buildR θ₀ R hR.tail) v) = _
      rw [Subst.ty_buildR θ₀ R hR.tail v, SubE.mono_mono]

theorem _root_.V12M.Subst.wit_buildR_of_mem {Δ : Ctx} (θ₀ : Subst σ Δ) :
    ∀ (R : WitReal) (hR : R.Fresh Δ) {y : VarSymb} {u : ℕ},
      (∃ Y, (y, Y, u) ∈ R) → (∀ t ∈ R, t.1 = y → t.2.2 = u) →
      (Subst.buildR θ₀ R hR).wit y = .ren (.root (.free u))
  | [], _, _, _, ⟨_, h⟩, _ => by cases h
  | (y', Y', u') :: R, hR, y, u, ⟨Y, hm⟩, hu => by
      by_cases e : y = y'
      · subst e
        have := hu _ List.mem_cons_self rfl
        change ((((Subst.buildR θ₀ R hR.tail).mono _).updWit y _).wit y) = _
        rw [Subst.updWit_wit_self]
        rw [← this]
      · change ((((Subst.buildR θ₀ R hR.tail).mono _).updWit y' _).wit y) = _
        rw [Subst.updWit_wit_ne _ _ e]
        rcases List.mem_cons.mp hm with h | h
        · exact absurd (congrArg Prod.fst h) e
        · change WitE.mono _ ((Subst.buildR θ₀ R hR.tail).wit y) = _
          rw [Subst.wit_buildR_of_mem θ₀ R hR.tail ⟨Y, h⟩
            fun t ht => hu t (List.mem_cons_of_mem _ ht)]
          rfl

theorem _root_.V12M.Subst.wit_buildR_of_not_mem {Δ : Ctx} (θ₀ : Subst σ Δ) :
    ∀ (R : WitReal) (hR : R.Fresh Δ) {y : VarSymb}, (∀ t ∈ R, t.1 ≠ y) →
      (Subst.buildR θ₀ R hR).wit y = (θ₀.wit y).mono (Ctx.le_addWits Δ R hR)
  | [], _, _, _ => (WitE.mono_refl _ _).symm
  | (y', Y', u') :: R, hR, y, h => by
      change ((((Subst.buildR θ₀ R hR.tail).mono _).updWit y' _).wit y) = _
      rw [Subst.updWit_wit_ne _ _ fun e => h _ List.mem_cons_self e.symm]
      change WitE.mono _ ((Subst.buildR θ₀ R hR.tail).wit y) = _
      rw [Subst.wit_buildR_of_not_mem θ₀ R hR.tail fun t ht => h t (List.mem_cons_of_mem _ ht),
        WitE.mono_mono]


/-- ⭐**The realisation's translation is the grown edge substitution**: the base translation
    with the new root's witnesses at their roots agrees with `eSW` at the grown maps — for any
    item map `g` into any entry `b` under the witness block (a realisation's, a lift's). -/
theorem sim_buildR_eSWB {A : VarType} {cl tl : List Entry} {b : Entry} {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk (ctxOfE (.decl A :: cl)).boxIn (ctxOfE (b :: tl)) g) :
    Subst.Sim (ctxOfE (.decl A :: cl)).boxIn
      (Subst.buildR (eSWA σ (ctxOfE (b :: tl)) g fw cl.length) (realR cl.length A tl)
        (realR_freshB cl.length A b tl))
      (eSW σ ((ctxOfE (b :: tl)).addWits (realR cl.length A tl)) g
        (gextW fw A cl.length tl)) := by
  refine Subst.sim_of (fun v T hl hv => ?_) (fun _ y X hy => ?_)
  · rw [Subst.ty_buildR]
    obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hv
    change SubE.Sim T (SubE.mono _ (eS σ _ _ (.step u s))) (eS σ _ _ (.step u s))
    rw [eS_item _ hl, eS_item _ hl, entOf_mono _ (hg _ T hl hv)]
    exact .refl _
  · change WitE.Sim X _ (.ren (.root (.free (gextW fw A cl.length tl y))))
    unfold gextW
    split_ifs with hrt
    · have hm := mem_rWits (Γ := ctxOfE cl) hy hrt
      rw [← realR_wits cl.length A tl] at hm
      obtain ⟨t, ht, e⟩ := List.mem_map.mp hm
      rw [Subst.wit_buildR_of_mem _ _ _ (u := realWit (.decl A) tl y.path)
        ⟨X, by
          obtain ⟨y', Y', u'⟩ := t
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          have := (mem_realR ht).2
          rw [← this]
          exact ht⟩
        fun t ht e' => by rw [(mem_realR ht).2, e']]
      exact .refl _
    · rw [Subst.wit_buildR_of_not_mem _ _ _ fun t ht e => hrt (by rw [← e]; exact (mem_realR ht).1)]
      change WitE.Sim X (WitE.mono _ (if y.rt = .free cl.length then _ else _)) _
      rw [if_neg hrt]
      exact .refl _

theorem sim_buildR_eSW {A : VarType} {cl tl : List Entry} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ}
    (hg : EntOk (ctxOfE (.decl A :: cl)).boxIn (ctxOfE (.decl A.gc :: tl))
      (gextF f A cl.length tl.length)) :
    Subst.Sim (ctxOfE (.decl A :: cl)).boxIn
      (Subst.buildR (eSWA σ (ctxOfE (.decl A.gc :: tl)) (gextF f A cl.length tl.length) fw
        cl.length) (realR cl.length A tl) (realR_fresh cl.length A tl))
      (eSW σ ((ctxOfE (.decl A.gc :: tl)).addWits (realR cl.length A tl))
        (gextF f A cl.length tl.length) (gextW fw A cl.length tl)) :=
  sim_buildR_eSWB hg

/-! ## Transport along the child's equation -/

theorem consistent_cast {Δ Δ' : Ctx} (e : Δ = Δ') {S : Set (WFF σ Δ 0)}
    {S' : Set (WFF σ Δ' 0)} (hS : Theory.Consistent S)
    (h : ∀ φ' ∈ S', ∃ φ ∈ S, φ' = cast (congrArg (fun D => WFF σ D 0) e) φ) :
    Theory.Consistent S' := by
  subst e
  refine hS.mono fun φ' h' => ?_
  obtain ⟨φ, hφ, rfl⟩ := h φ' h'
  exact hφ

theorem mono_cast {Γ Δ Δ' : Ctx} (e : Δ = Δ') (h : Γ.Le Δ) (h' : Γ.Le Δ') (χ : WFF σ Γ 0) :
    WFF.mono h' χ = cast (congrArg (fun D => WFF σ D 0) e) (WFF.mono h χ) := by
  subst e
  rfl

/-- ⭐**The realisation's translation, carried to the child, is the grown edge's**. -/
theorem gextArrowW_cast (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {A : VarType} {cl tl : List Entry} {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfE cl).boxIn (ctxOfE tl) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE cl) (ctxOfE tl) fw) (ψ : WFF σ (ctxOfE (.decl A :: cl)).boxIn 0) :
    WFF.subst (eIdxW (gextF f A cl.length tl.length) (gextW fw A cl.length tl))
      (eSW σ (ctxOfE (realE (.decl A) tl)) (gextF f A cl.length tl.length)
        (gextW fw A cl.length tl))
      (ok_eSW (entOk_gextR hF hf) (witOkE_gextW hw))
      (coh_eSW (entOk_gextR hF hf) (witOkE_gextW hw)) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ =
    cast (congrArg (fun D => WFF σ D 0) (ctxOfE_realE cl.length A tl).symm)
      (gextArrowW hF hO hk (ctxOfE_fresh (l := tl) le_rfl) hf hw (realR_wits cl.length A tl)
        (realR_fresh cl.length A tl) ψ) := by
  have hg := itemOk_gextF hF (A := A) (ctxOfE_fresh (l := tl) le_rfl) (kOld_none cl.length) hf
  have key : ∀ (Δ' : Ctx) (e : (ctxOfE (.decl A.gc :: tl)).addWits (realR cl.length A tl) = Δ')
      (hok : Subst.Ok (ctxOfE (.decl A :: cl)).boxIn
        (eSW σ Δ' (gextF f A cl.length tl.length) (gextW fw A cl.length tl)))
      (hcoh : Subst.Coh (eIdxW (gextF f A cl.length tl.length) (gextW fw A cl.length tl))
        (ctxOfE (.decl A :: cl)).boxIn
        (eSW σ Δ' (gextF f A cl.length tl.length) (gextW fw A cl.length tl)))
      (hΔ' : Δ'.SlotsFrom 0),
      WFF.subst _ _ hok hcoh Ctx.NoSlots.slots hΔ' ψ =
      cast (congrArg (fun D => WFF σ D 0) e)
        (gextArrowW hF hO hk (ctxOfE_fresh (l := tl) le_rfl) hf hw (realR_wits cl.length A tl)
          (realR_fresh cl.length A tl) ψ) := by
    intro Δ' e hok hcoh hΔ'
    subst e
    exact WFF.subst_congr _ _ _ _ _ _ _ _ (sim_buildR_eSW hg).symm ψ
  exact key _ (ctxOfE_realE cl.length A tl).symm _ _ _

/-! ## The step -/

/-- ⭐**The grown edge's translation** into the child `realE (.decl A) tl`. -/
noncomputable abbrev gextR (hF : ModalSys.Four = true) {A : VarType} {cl tl : List Entry}
    {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfE cl).boxIn (ctxOfE tl) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfE cl) (ctxOfE tl) fw) (ψ : WFF σ (ctxOfE (.decl A :: cl)).boxIn 0) :
    WFF σ (ctxOfE (realE (.decl A) tl)) 0 :=
  WFF.subst (eIdxW (gextF f A cl.length tl.length) (gextW fw A cl.length tl))
    (eSW σ (ctxOfE (realE (.decl A) tl)) (gextF f A cl.length tl.length)
      (gextW fw A cl.length tl))
    (ok_eSW (entOk_gextR hF hf) (witOkE_gextW hw))
    (coh_eSW (entOk_gextR hF hf) (witOkE_gextW hw)) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ

/-- What a `□`-edge puts into the child when the parent's next root, of type `A`, is realised
    with its witnesses. -/
def grealSetW (hF : ModalSys.Four = true) (ts tt : GNodeSt σ) (cl : List Entry)
    (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ) (A : VarType) :
    Set (WFF σ (ctxOfE (realE (.decl A) tt.l)) 0) :=
  {φ | ∃ (hle : (ctxOfE (.decl A :: cl)).Le (ctxOfE ts.l))
    (hf : EntOk (ctxOfE cl).boxIn (ctxOfE tt.l) f) (hw : WitOkE (ctxOfE cl) (ctxOfE tt.l) fw)
    (ψ : WFF σ (ctxOfE (.decl A :: cl)).boxIn 0),
    WFF.mono hle (WFF.box ψ) ∈ ts.M ∧ φ = gextR hF hf hw ψ}

/-- ⭐**Realising the next root along a `□`-edge, at the child's list**: the grown child's seed is
    consistent (`grealise_consistentW`, carried along `ctxOfE_realE`). -/
theorem grealise_consistentR (hF : ModalSys.Four = true) (hwa : ModalSys.arrowWit = true)
    {ts tt : GNodeSt σ} {cl : List Entry} {A : VarType} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hs : Theory.IsMCS ts.M) (ht : Theory.IsMCS tt.M)
    (hle : (ctxOfE (.decl A :: cl)).Le (ctxOfE ts.l)) {hle₀ : (ctxOfE cl).Le (ctxOfE ts.l)}
    (hf : EntOk (ctxOfE cl).boxIn (ctxOfE tt.l) f) (hw : WitOkE (ctxOfE cl) (ctxOfE tt.l) fw)
    (htr : GTransferW ts.M (ctxOfE cl) hle₀ tt.M f fw hf hw) :
    Theory.Consistent (WFF.mono (ctxOfE_le_of_suffix (suffix_realE (.decl A) tt.l)) '' tt.M ∪
      grealSetW hF ts tt cl f fw A) := by
  obtain ⟨hO, hk⟩ := ModalSys.arrowWit_iff.mp hwa
  have hc := grealise_consistentW hF hO hk hs (ctxOfE_fresh (l := cl) le_rfl)
    (ctxOfE_fresh (l := tt.l) le_rfl) hle ht hf hw htr (realR_wits cl.length A tt.l)
    (realR_fresh cl.length A tt.l)
  refine consistent_cast (ctxOfE_realE cl.length A tt.l).symm hc fun φ' h' => ?_
  rcases h' with ⟨χ, hχ, rfl⟩ | ⟨_, hf', hw', ψ, hψ, rfl⟩
  · exact ⟨_, Or.inl ⟨χ, hχ, rfl⟩, mono_cast (ctxOfE_realE cl.length A tt.l).symm _ _ χ⟩
  · exact ⟨_, Or.inr ⟨ψ, hψ, rfl⟩, gextArrowW_cast hF hO hk hf' hw' ψ⟩

end GArrow

end V12M
