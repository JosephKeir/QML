import QML.QML_v12m_OBDecl
import QML.QML_v12m_GRealStepW

/-!
# QML v12m — OB's realisation step at the child's list (docs §12.84)

The child grown by an OB realisation step is `realEB A tl`: the committed root's image at B's type
`A.bc` (G's `realE` puts it at 4's `A.gc`), with the root's witness block on top.  G's
`GRealStepW` stated its block lemmas over any entry under the block (`ctxOfE_witsB`,
`sim_buildR_eSWB`); OB's source is the committed declarations `ctxOfD cl` (§12.84 4), so OB
restates the block lemmas for it (`witOkE_obextW`, `sim_buildR_eSWD`).

* `realEB`, ⭐`ctxOfE_realEB`: the child, and its context as the realisation's.
* `entOk_obextR`, ⭐`obextArrowW_cast`: the realisation's translation, carried to the child, is the
  grown edge's.
* ⭐`obrealise_consistentR`: the grown child's seed is consistent.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

/-! ## The child of a step -/

/-- ⭐**The child of an OB realisation step**: the committed root's image at `A.bc`, then its
    witness block. -/
def realEB (A : VarType) (tl : List Entry) : List Entry := (Entry.decl A).wits ++ .decl A.bc :: tl

theorem suffix_realEB_decl (A : VarType) (tl : List Entry) :
    (.decl A.bc :: tl) <:+ realEB A tl :=
  ⟨(Entry.decl A).wits, rfl⟩

theorem suffix_realEB (A : VarType) (tl : List Entry) : tl <:+ realEB A tl :=
  ⟨(Entry.decl A).wits ++ [.decl A.bc], by simp [realEB]⟩

/-- ⭐**The child's context** is the base with the committed root's image and its witnesses'
    roots. -/
theorem ctxOfE_realEB (ns : ℕ) (A : VarType) (tl : List Entry) :
    ctxOfE (realEB A tl) = (ctxOfE (.decl A.bc :: tl)).addWits (realR ns A tl) :=
  ctxOfE_witsB ns A _ tl

variable {σ : Signature}

/-- The grown item map types the grown view in the child. -/
theorem entOk_obextR [ModalSys.FourFalse] {A : VarType} {cl tl : List Entry}
    {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfD cl).boxIn (ctxOfE tl) f) :
    EntOk (ctxOfD (.decl A :: cl)).boxIn (ctxOfE (realEB A tl)) (obextF f cl.length tl.length) :=
  (itemOk_obextF (A := A) (Γs := ctxOfD cl) (ns := cl.length) (ctxOfE_fresh le_rfl) hf).le
    (ctxOfE_le_of_suffix (suffix_realEB_decl A tl))

/-- The grown witness map fits the grown view in the child. -/
theorem witOkE_obextW {A : VarType} {cl tl : List Entry} {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfD cl) (ctxOfE tl) fw) :
    WitOkE (ctxOfD (.decl A :: cl)) (ctxOfE (realEB A tl)) (gextW fw A cl.length tl) := by
  intro y X hy
  unfold gextW
  split_ifs with hrt
  · have hm := mem_rWits (Γ := ctxOfD cl) hy hrt
    unfold rWits at hm
    split_ifs at hm with hwa
    · obtain ⟨q, hq, e⟩ := List.mem_map.mp hm
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rw [VarSymb.ext_path]
      exact realWit_witB hwa _ tl hq
    · cases hm
  · obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp hy
    rw [ctxOfD_cons_decl, Ctx.ref_insert_ne A hrt] at hr
    exact (ctxOfE_le_of_suffix (suffix_realEB A tl)).wit _ _
      (hw y X (Ctx.boxIn_wit.mpr ⟨hO, hk, hr⟩))

/-- ⭐**The realisation's translation is the grown edge substitution** (G's `sim_buildR_eSWB`,
    from the committed declarations). -/
theorem sim_buildR_eSWD {A : VarType} {cl tl : List Entry} {b : Entry} {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk (ctxOfD (.decl A :: cl)).boxIn (ctxOfE (b :: tl)) g) :
    Subst.Sim (ctxOfD (.decl A :: cl)).boxIn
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
    · have hm := mem_rWits (Γ := ctxOfD cl) hy hrt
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

/-! ## The realisation's translation is the grown edge's -/

/-- ⭐**The realisation's translation, carried to the child, is the grown edge's**. -/
theorem obextArrowW_cast [ModalSys.FourFalse] (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {A : VarType} {cl tl : List Entry} {f : VarSymb → LEnt σ}
    (hf : EntOk (ctxOfD cl).boxIn (ctxOfE tl) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfD cl) (ctxOfE tl) fw) (ψ : WFF σ (ctxOfD (.decl A :: cl)).boxIn 0) :
    WFF.subst (eIdxW (obextF f cl.length tl.length) (gextW fw A cl.length tl))
      (eSW σ (ctxOfE (realEB A tl)) (obextF f cl.length tl.length)
        (gextW fw A cl.length tl))
      (ok_eSW (entOk_obextR hf) (witOkE_obextW hw))
      (coh_eSW (entOk_obextR hf) (witOkE_obextW hw)) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ =
    cast (congrArg (fun D => WFF σ D 0) (ctxOfE_realEB cl.length A tl).symm)
      (obextArrowW hO hk (ctxOfE_fresh (l := tl) le_rfl) hf hw (realR_wits cl.length A tl)
        (realR_freshB cl.length A (.decl A.bc) tl) ψ) := by
  have hg : EntOk (ctxOfD (.decl A :: cl)).boxIn (ctxOfE (.decl A.bc :: tl))
      (obextF f cl.length tl.length) :=
    itemOk_obextF (A := A) (Γs := ctxOfD cl) (ns := cl.length) (ctxOfE_fresh (l := tl) le_rfl) hf
  have key : ∀ (Δ' : Ctx) (e : (ctxOfE (.decl A.bc :: tl)).addWits (realR cl.length A tl) = Δ')
      (hok : Subst.Ok (ctxOfD (.decl A :: cl)).boxIn
        (eSW σ Δ' (obextF f cl.length tl.length) (gextW fw A cl.length tl)))
      (hcoh : Subst.Coh (eIdxW (obextF f cl.length tl.length) (gextW fw A cl.length tl))
        (ctxOfD (.decl A :: cl)).boxIn
        (eSW σ Δ' (obextF f cl.length tl.length) (gextW fw A cl.length tl)))
      (hΔ' : Δ'.SlotsFrom 0),
      WFF.subst _ _ hok hcoh Ctx.NoSlots.slots hΔ' ψ =
      cast (congrArg (fun D => WFF σ D 0) e)
        (obextArrowW hO hk (ctxOfE_fresh (l := tl) le_rfl) hf hw (realR_wits cl.length A tl)
          (realR_freshB cl.length A (.decl A.bc) tl) ψ) := by
    intro Δ' e hok hcoh hΔ'
    subst e
    exact WFF.subst_congr _ _ _ _ _ _ _ _ (sim_buildR_eSWD hg).symm ψ
      (Subst.simHomes_of_target_none ((Ctx.addWits_home _ _).trans (ctxOfE_home _)))
  exact key _ (ctxOfE_realEB cl.length A tl).symm _ _ _

/-! ## The step -/

/-- ⭐**The grown edge's translation** into the child `realEB A tl`. -/
noncomputable abbrev obextR [ModalSys.FourFalse] {A : VarType} {cl tl : List Entry}
    {f : VarSymb → LEnt σ} (hf : EntOk (ctxOfD cl).boxIn (ctxOfE tl) f) {fw : VarSymb → ℕ}
    (hw : WitOkE (ctxOfD cl) (ctxOfE tl) fw) (ψ : WFF σ (ctxOfD (.decl A :: cl)).boxIn 0) :
    WFF σ (ctxOfE (realEB A tl)) 0 :=
  WFF.subst (eIdxW (obextF f cl.length tl.length) (gextW fw A cl.length tl))
    (eSW σ (ctxOfE (realEB A tl)) (obextF f cl.length tl.length) (gextW fw A cl.length tl))
    (ok_eSW (entOk_obextR hf) (witOkE_obextW hw))
    (coh_eSW (entOk_obextR hf) (witOkE_obextW hw)) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ

/-- What an OB `□`-edge puts into the child when the parent's next root, of type `A`, is realised
    with its witnesses: the grown translations of its up-local necessities about it. -/
def obrealSetW [ModalSys.FourFalse] (ts tt : GNodeSt σ) (cl : List Entry) (f : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) (A : VarType) : Set (WFF σ (ctxOfE (realEB A tt.l)) 0) :=
  {φ | ∃ (hle : (ctxOfD (.decl A :: cl)).Le (ctxOfE ts.l))
    (hf : EntOk (ctxOfD cl).boxIn (ctxOfE tt.l) f) (hw : WitOkE (ctxOfD cl) (ctxOfE tt.l) fw)
    (ψ : WFF σ (ctxOfD (.decl A :: cl)).boxIn 0),
    ψ.upReach = 0 ∧ WFF.mono hle (WFF.box ψ) ∈ ts.M ∧ φ = obextR hf hw ψ}

/-- ⭐**Realising the next root along an OB `□`-edge, at the child's list**: the grown child's
    seed is consistent (`obrealise_consistentW`, carried along `ctxOfE_realEB`). -/
theorem obrealise_consistentR [ModalSys.FourFalse] (hwa : ModalSys.arrowWit = true)
    {ts tt : GNodeSt σ} {cl : List Entry} {A : VarType} {f : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hs : Theory.IsMCS ts.M) (ht : Theory.IsMCS tt.M)
    (hle : (ctxOfD (.decl A :: cl)).Le (ctxOfE ts.l)) {hle₀ : (ctxOfD cl).Le (ctxOfE ts.l)}
    (hf : EntOk (ctxOfD cl).boxIn (ctxOfE tt.l) f) (hw : WitOkE (ctxOfD cl) (ctxOfE tt.l) fw)
    (htr : OBTransferW ts.M (ctxOfD cl) hle₀ tt.M f fw hf hw) :
    Theory.Consistent (WFF.mono (ctxOfE_le_of_suffix (suffix_realEB A tt.l)) '' tt.M ∪
      obrealSetW ts tt cl f fw A) := by
  obtain ⟨hO, hk⟩ := ModalSys.arrowWit_iff.mp hwa
  have hc := obrealise_consistentW hO hk hs (ctxOfD_fresh (l := cl) le_rfl)
    (ctxOfE_fresh (l := tt.l) le_rfl) hle ht hf hw htr (realR_wits cl.length A tt.l)
    (realR_freshB cl.length A (.decl A.bc) tt.l)
  refine consistent_cast (ctxOfE_realEB cl.length A tt.l).symm hc fun φ' h' => ?_
  rcases h' with ⟨χ, hχ, rfl⟩ | ⟨_, hf', hw', ψ, hψu, hψ, rfl⟩
  · exact ⟨_, Or.inl ⟨χ, hχ, rfl⟩, mono_cast (ctxOfE_realEB cl.length A tt.l).symm _ _ χ⟩
  · exact ⟨_, Or.inr ⟨ψ, hψu, hψ, rfl⟩, obextArrowW_cast hO hk hf' hw' ψ⟩

end OBArrow

end V12M
