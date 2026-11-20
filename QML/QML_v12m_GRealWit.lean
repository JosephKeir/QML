import QML.QML_v12m_GAbsWit
import QML.QML_v12m_WitRealise
import QML.QML_v12m_GLocal

/-!
# QML v12m — the growing tree: realising a root with its witnesses

The realisation step with arrow witnesses in force (docs §12.57, step 3 (C), "(C5)"): the parent
commits its next root `r = free ns : A` along an existing `□`-edge; the child gains `z = free nt`
at `A.gc` and a witness root per witness of `r` (a realisation `Rr` of `rWits ns A`).

* `witFree_boxIn`: in a flat world's `□` view nothing else reaches a witness's paths.
* `eSWA`: the edge substitution with the new root's witnesses absent (the base of the
  realisation's translation), `ok_eSWA`, `coh_eSWA`.
* `subst_gext_gabsW`: the abstraction translated along the edge, opened at the Henkin root, is
  the base translation.
* ⭐`grealise_consistentW`: everything the parent `□`-necessitates about its committed roots and
  `r` is consistent with the child, `r` realised at `z` and its witnesses at their roots.
-/

namespace V12M

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## Nothing else reaches a witness's paths, in a flat `□` view -/

/-- ⭐In a flat world's `□` view nothing else reaches any witness path of a witness. -/
theorem witFree_boxIn {Γ : Ctx} [hf : Γ.Flat] {y : VarSymb} {X : VarType}
    (hy : Γ.boxIn.wit y = some X) : Γ.boxIn.WitFree y := by
  have hyr := (Ctx.boxIn_wit.mp hy).2.2
  have hyp : PPath y.path := (hf.addr hyr).1
  intro w hw p q hq he
  rcases q with _ | ⟨s, q⟩
  · have hpath := congrArg VarSymb.path he
    have hrt := congrArg VarSymb.rt he
    rw [VarSymb.ext_path, VarSymb.ext_path, List.append_nil] at hpath
    rw [VarSymb.ext_rt, VarSymb.ext_rt] at hrt
    rcases hw with ⟨T, hT⟩ | ⟨⟨Y, hY⟩, hne⟩
    · obtain ⟨q₀, s, k, hs, -⟩ := boxIn_ref_split hT
      have h₁ := splitLevel_append_some p hs
      rw [hpath, splitLevel_ppath_none hyp] at h₁
      cases h₁
    · have hwr := (Ctx.boxIn_wit.mp hY).2.2
      have hp : PPath p := fun t ht => hyp t (by rw [← hpath]; exact List.mem_append_right _ ht)
      have hyw : y = w.ext p := by
        rw [VarSymb.eq_root_ext y, VarSymb.eq_root_ext w, ← hrt, ← hpath, VarSymb.ext_append]
      cases p with
      | nil => exact hne (by rw [hyw]; rfl)
      | cons s₀ p₁ =>
          rw [hyw, Ctx.ref_ext_ppath Γ (s₀ :: p₁) w hp, hwr] at hyr
          have hs₀ : s₀.isStruct = true := hp s₀ List.mem_cons_self
          have hst : (VarType.VTypeDia Y).step s₀ = none := by
            cases s₀ <;> first | rfl | exact absurd hs₀ (by decide)
          change ((VarType.VTypeDia Y).step s₀).bind _ = _ at hyr
          rw [hst] at hyr
          cases hyr
  · have hs : s = .dia := by cases s <;> first | rfl | exact (hq : False).elim
    subst hs
    exact contentFree_boxIn hy w hw p q he

/-! ## The edge substitution with the new root's witnesses absent -/

/-- The edge substitution of the view of `Γs + ns`, the new root's witnesses absent. -/
noncomputable def eSWA (σ : Signature) (Δ : Ctx) (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ)
    (n : ℕ) : Subst σ Δ where
  ty := (eS σ Δ g).ty
  wit y := if y.rt = .free n then .absent else .ren (.root (.free (fw y)))

theorem ok_eSWA {Γ : Ctx} [Γ.Flat] {n : ℕ} {A : VarType} {Δ : Ctx} {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk (Γ.insert (.free n) A).boxIn Δ g) (hw : WitOkE Γ Δ fw) :
    Subst.Ok (Γ.insert (.free n) A).boxIn (eSWA σ Δ g fw n) := by
  refine ⟨fun v T hl hT => ?_, fun _ y X hy => ?_⟩
  · obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hT
    change ((eS σ Δ g) (.step u s)).OkRef T
    rw [eS_item g hl]
    exact hg _ T hl hT
  · change (if y.rt = .free n then WitE.absent else .ren _).OkW X
    split_ifs with hrt
    · trivial
    · obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp hy
      rw [Ctx.ref_insert_ne A hrt] at hr
      exact hw y X (Ctx.boxIn_wit.mpr ⟨hO, hk, hr⟩)

theorem coh_eSWA {Γ : Ctx} [Γ.Flat] {n : ℕ} {A : VarType} {Δ : Ctx} {g : VarSymb → LEnt σ}
    {fw : VarSymb → ℕ} (hg : EntOk (Γ.insert (.free n) A).boxIn Δ g) (hw : WitOkE Γ Δ fw) :
    Subst.Coh (eIdxW g fw) (Γ.insert (.free n) A).boxIn (eSWA σ Δ g fw n) := by
  refine Subst.coh_of (ok_eSWA hg hw) ?_ ?_ (fun _ y X _ _ hyd _ => ?_)
    (fun _ y X _ _ hyd _ _ => ?_) (fun y X _ _ hyd _ => ?_) (fun y X _ _ hyd _ => ?_)
  · intro v T hl hT p
    obtain ⟨u, s, rfl, hu, -⟩ := boxIn_item hT
    have hd : s ≠ .dia := fun e => by
      subst e
      rw [boxIn_dia_none] at hT
      cases hT
    change ((eS σ Δ g) (.step u s)).idxAlong p = _
    rw [eS_item g hl, idxAlong_entOf (hg _ T hl hT) p, eIdxW_item g fw hu hl hd p]
  · intro _ y X hy p hp
    change (if y.rt = .free n then WitE.absent else .ren _).Lands p at hp
    change (if y.rt = .free n then WitE.absent else .ren _).idxAlong p = _
    split_ifs at hp ⊢
    · exact (hp : False).elim
    · have hu := ((inferInstance : (Γ.insert (.free n) A).Flat).addr
        (Ctx.boxIn_wit.mp hy).2.2).1
      exact (eIdxW_wit g fw hu hp).symm
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd

theorem noTm_eSWA (Δ : Ctx) (g : VarSymb → LEnt σ) (fw : VarSymb → ℕ) (n : ℕ) :
    (eSWA σ Δ g fw n).NoTm := fun y hy => by
  change (if y.rt = .free n then WitE.absent else .ren _).isWit = true at hy
  change ∃ w, (if y.rt = .free n then WitE.absent else .ren _) = _
  split_ifs at hy ⊢
  · cases hy
  · exact ⟨_, rfl⟩

/-! ## The abstraction, translated and opened at the Henkin root -/

/-- ⭐**The abstraction, translated along the edge and opened at the Henkin root `nt`, is the
    base translation** (`r`'s items to `nt`'s, `r`'s witnesses absent) — `subst_gext_gabs` with
    witnesses. -/
theorem subst_gext_gabsW (hF : ModalSys.Four = true) {A : VarType} {Γs Γt : Ctx} [Γs.Flat]
    [Γt.Flat] {ns nt : ℕ} (hnt : Γt.RootFresh (.free nt)) {f : VarSymb → LEnt σ}
    (hf : EntOk Γs.boxIn Γt f) {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw)
    (ψ : WFF σ (Γs.insert (.free ns) A).boxIn 0) :
    WFF.subst (eIdxW (gextF f A ns nt) fw)
        (eSWA σ (Γt.insert (.free nt) A.gc) (gextF f A ns nt) fw ns)
        (ok_eSWA (itemOk_gextF hF hnt (kOld_none ns) hf kindOk_none)
          (fun y X hy => (Ctx.le_insert hnt.root A.gc).wit _ _ (hw y X hy)))
        (coh_eSWA (itemOk_gextF hF hnt (kOld_none ns) hf kindOk_none)
          (fun y X hy => (Ctx.le_insert hnt.root A.gc).wit _ _ (hw y X hy)))
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ =
      WFF.subst (VarSymb.slotToFree (eIdxW f fw) 0 nt)
        ((eSW σ Γt f fw).toFree 0 nt A.gc hnt.root)
        (Subst.ok_toFree (ok_eSW hf hw) A.gc _)
        (Subst.coh_toFree (ok_eSW hf hw) (coh_eSW hf hw) Ctx.NoSlots.slots A.gc _)
        (gabsCtx_slots none A Γs) Ctx.NoSlots.slots (gabsW hF A Γs ns ψ) := by
  refine (WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ).symm
  refine Subst.sim_of ?_ fun _ y X _ => ?_
  rotate_left
  · change WitE.Sim X (if y.rt = .free ns then .absent else .ren _)
      ((if y.rt = .free ns then WitE.absent else .ren y).comp _ _ _)
    split_ifs
    · exact .refl _
    · exact .refl _
  intro v T hl hv
  obtain ⟨u, s, rfl, -, U, hU⟩ := boxIn_item hv
  have hs' : s.isStruct = false := hl
  change SubE.Sim T ((eS σ _ (gextF f A ns nt)) (.step u s)) _
  rw [eS_item _ hs']
  change SubE.Sim T _
    ((if s.isStruct then SubE.hide else .ren (gabsF A ns (.step u s))).comp _ _ _)
  rw [if_neg (by simp [hs'])]
  by_cases hrt : u.rt = .free ns
  · rw [gextF_new hrt, gabsF_new hrt]
    change SubE.Sim T _ ((Subst.toFree _ 0 nt A.gc _).at
      ((VarSymb.root (.bnd 0)).ext (gPath A u.path s)))
    have hat := at_toFree_reroot (eSW σ Γt f fw) nt A.gc
      hnt.root ((VarSymb.root (.bnd 0)).ext (gPath A u.path s))
      (by rw [VarSymb.ext_path]; exact ppath_gPath A u.path s)
    rw [VarSymb.reroot_eq, VarSymb.reroot_eq, VarSymb.ext_path,
      show (VarSymb.root (.bnd 0)).path = [] from rfl, List.nil_append] at hat
    rw [hat]
    exact .refl _
  · rw [gextF_old hrt, gabsF_old hrt]
    change SubE.Sim T _ ((Subst.toFree _ 0 nt A.gc _).at (.step u s))
    rw [Subst.at_nonproj _ hl]
    simp only [Subst.toFree]
    rw [if_neg (fun h => by cases h)]
    change ((Γs.insert (.free ns) A).kView none) (.step u s) = some T at hv
    rw [kView_insert_old hrt _ _ kindOk_none] at hv
    change SubE.Sim T _ (SubE.mono _ ((eS σ Γt f) (.step u s)))
    rw [eS_item _ hs', entOf_mono _ (hf _ T hl hv)]
    exact .refl _

/-! ## The realisation -/

/-- ⭐**The necessity transfer of a `□`-edge with witnesses**: whatever the source
    `□`-necessitates about its committed part `Γs`, the target says of the images, the view's
    witnesses at their witness roots. -/
def GTransferW {Γ : Ctx} (M : Set (WFF σ Γ 0)) (Γs : Ctx) [Γs.Flat] (hle : Γs.Le Γ) {Γt : Ctx}
    [Γt.Flat] (N : Set (WFF σ Γt 0)) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ)
    (hf : EntOk Γs.boxIn Γt f) (hw : WitOkE Γs Γt fw) : Prop :=
  ∀ ψ : WFF σ Γs.boxIn 0, WFF.mono hle (WFF.box (Γ := Γs) ψ) ∈ M →
    WFF.subst (eIdxW f fw) (eSW σ Γt f fw) (ok_eSW hf hw) (coh_eSW hf hw)
      Ctx.NoSlots.slots Ctx.NoSlots.slots ψ ∈ N

/-- A realisation of the new root's witnesses is one of the view's. -/
theorem realOK {Γs : Ctx} [Γs.Flat] {ns : ℕ} {A : VarType} {Rr : WitReal}
    (hRw : WitReal.wits Rr = rWits ns A) : Rr.OK (Γs.insert (.free ns) A).boxIn := by
  intro t ht
  have hm : (t.1, t.2.1) ∈ rWits ns A := by
    rw [← hRw]
    exact List.mem_map.mpr ⟨t, ht, rfl⟩
  have hy := (rWits_ok A (Γ := Γs) _ hm).1
  exact ⟨hy, witFree_boxIn hy⟩

theorem witOkE_le {Γs Γt Γt' : Ctx} {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw) (hle : Γt.Le Γt') :
    WitOkE Γs Γt' fw := fun y X hy => hle.wit _ _ (hw y X hy)

/-- ⭐**The realisation's translation**: the parent's new root `ns`'s items to `nt`'s, its
    witnesses to their roots (`Rr`), the older witnesses by `fw`. -/
noncomputable abbrev gextArrowW (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {A : VarType} {Γs Γt : Ctx} [Γs.Flat] [Γt.Flat] {ns nt : ℕ}
    (hnt : Γt.RootFresh (.free nt)) {f : VarSymb → LEnt σ} (hf : EntOk Γs.boxIn Γt f)
    {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw) {Rr : WitReal} (hRw : WitReal.wits Rr = rWits ns A)
    (hRf : Rr.Fresh (Γt.insert (.free nt) A.gc)) (ψ : WFF σ (Γs.insert (.free ns) A).boxIn 0) :
    WFF σ ((Γt.insert (.free nt) A.gc).addWits Rr) 0 :=
  WFF.subst (Subst.buildIdx σ (eIdxW (gextF f A ns nt) fw) Rr hRf)
    (Subst.buildR (eSWA σ _ (gextF f A ns nt) fw ns) Rr hRf)
    (Subst.ok_buildR hO hk (ok_eSWA (itemOk_gextF hF hnt (kOld_none ns) hf kindOk_none)
      (witOkE_le hw (Ctx.le_insert hnt.root A.gc))) Rr hRf (realOK hRw))
    (Subst.coh_buildR hO hk (ok_eSWA (itemOk_gextF hF hnt (kOld_none ns) hf kindOk_none)
      (witOkE_le hw (Ctx.le_insert hnt.root A.gc)))
      (coh_eSWA (itemOk_gextF hF hnt (kOld_none ns) hf kindOk_none)
        (witOkE_le hw (Ctx.le_insert hnt.root A.gc))) Rr hRf (realOK hRw))
    Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Γt.insert (.free nt) A.gc)).addWits Rr) ψ

theorem WFF.split_congr {Γ : Ctx} [Γ.Presented] {W W' : List (VarSymb × VarType)} (e : W = W')
    (h : Γ.WitsOK W) (h' : Γ.WitsOK W') (ψ : WFF σ Γ 0) :
    WFF.split Γ W h ψ = WFF.split Γ W' h' ψ := by
  subst e
  rfl

/-- One necessity of the parent about its new root is consistent with the child. -/
theorem grealise_oneW (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {Γ : Ctx} [Γ.Presented] {M : Set (WFF σ Γ 0)}
    (hM : Theory.IsMCS M) {A : VarType} {Γs Γt : Ctx} [Γs.Flat] [Γs.Presented] [Γt.Presented]
    [Γt.Flat] {ns nt : ℕ} (hns : Γs.RootFresh (.free ns)) (hnt : Γt.RootFresh (.free nt))
    (hle : (Γs.insert (.free ns) A).Le Γ) {N : Set (WFF σ Γt 0)} (hN : Theory.IsMCS N)
    {f : VarSymb → LEnt σ} (hf : EntOk Γs.boxIn Γt f) {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw)
    (htr : GTransferW M Γs ((Ctx.le_insert hns.root A).trans hle) N f fw hf hw)
    {Rr : WitReal} (hRw : WitReal.wits Rr = rWits ns A)
    (hRf : Rr.Fresh (Γt.insert (.free nt) A.gc))
    {ψ : WFF σ (Γs.insert (.free ns) A).boxIn 0}
    (hψ : WFF.mono hle (WFF.box (Γ := Γs.insert (.free ns) A) ψ) ∈ M) :
    Theory.Consistent (WFF.mono ((Ctx.le_insert hnt.root A.gc).trans
        (Ctx.le_addWits _ Rr hRf)) '' N ∪ {gextArrowW hF hO hk hnt hf hw hRw hRf ψ}) := by
  letI : (Γs.insert (.free ns) A).Presented := Ctx.Presented.insertFree inferInstance ns hns A
  letI : (Γt.insert (.free nt) A.gc).Presented := Ctx.Presented.insertFree inferInstance nt hnt _
  let χ := WFF.split _ (rWits ns A) (rWits_ok A) ψ
  -- `□ψ` gives `□∃y. ψ̃(y)` for the split, about the older roots only.
  have hex : WFF.mono ((Ctx.le_insert hns.root A).trans hle)
      (WFF.box (Γ := Γs) (.ex A.gc (gabsW hF A Γs ns χ))) ∈ M := by
    refine hM.closed ⟨[WFF.mono hle (WFF.box ψ)], fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hψ, ?_⟩
    have h := Provable.monoCtx (Δs := [WFF.box (Γ := Γs.insert (.free ns) A) ψ]) hle
      ⟨Proof.K_box (Δ := [ψ]) (Proof.ex_intro A.gc
        (Term.mono (Ctx.le_boxIn_kView _ none)
          (gtup hF (.root (.free ns)) A (Ctx.ref_insert_root Γs (.free ns) A)))
        (Proof.conv (instantiate_gtup_gabsW_split hF A Γs ns hns ψ).symm
          (Proof.split _ hO (rWits ns A) (rWits_ok A) ψ)))⟩
    rw [← WFF.mono_mono (Ctx.le_insert hns.root A) hle]
    exact h
  -- The transfer, and the Henkin witness at `nt`.
  have hN' := htr _ hex
  have hsub := subst_gext_gabsW hF hnt hf hw χ
  rw [← WFF.instantiate_toFree (eSW σ Γt f fw) (ok_eSW hf hw) (coh_eSW hf hw)
      Ctx.NoSlots.slots Ctx.NoSlots.slots nt hnt A.gc Ctx.NoSlots.slots
      (gabsW hF A Γs ns χ), WFF.instantiate_eta_openFree _ hnt Ctx.NoSlots.slots] at hsub
  change _ ∈ N at hN'
  have hc := henkin_consistent hN.1 (Theory.Derives.of_mem hN') hnt
  rw [← hsub] at hc
  -- A refutation with the witness roots reads them away (`Proof.realWits`).
  rintro ⟨Δ, hΔ, ⟨p⟩⟩
  obtain ⟨Δ₀, h₀, h₁⟩ := exists_hyps_cons_map (P := fun x => x ∈ N)
    (WFF.mono ((Ctx.le_insert hnt.root A.gc).trans (Ctx.le_addWits _ Rr hRf)))
    (gextArrowW hF hO hk hnt hf hw hRw hRf ψ) Δ (fun δ hδ => by
      rcases hΔ δ hδ with ⟨x, hx, rfl⟩ | h
      · exact .inr ⟨x, hx, rfl⟩
      · exact .inl (Set.mem_singleton_iff.mp h))
  have p₁ := Proof.ofSubset h₁ p
  have eN : Δ₀.map (WFF.mono ((Ctx.le_insert hnt.root A.gc).trans (Ctx.le_addWits _ Rr hRf))) =
      (Δ₀.map (WFF.mono (Ctx.le_insert hnt.root A.gc))).map
        (WFF.mono (Ctx.le_addWits _ Rr hRf)) := by
    rw [List.map_map]
    exact List.map_congr_left fun φ _ => (WFF.mono_mono _ _ φ).symm
  have p₂ := Proof.realWits hO hk Rr hRf (realOK hRw) _
    (ok_eSWA (itemOk_gextF hF hnt (kOld_none ns) hf kindOk_none)
      (witOkE_le hw (Ctx.le_insert hnt.root A.gc)))
    (coh_eSWA (itemOk_gextF hF hnt (kOld_none ns) hf kindOk_none)
      (witOkE_le hw (Ctx.le_insert hnt.root A.gc)))
    (noTm_eSWA _ _ _ _) _ ψ (Proof.castHyps (congrArg (_ :: ·) eN) p₁)
  rw [WFF.split_congr hRw _ (rWits_ok A)] at p₂
  refine hc ⟨_ :: Δ₀.map (WFF.mono (Ctx.le_insert hnt.root A.gc)), fun x hx => ?_, ⟨p₂⟩⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr (Set.mem_singleton _)
  · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    exact .inl ⟨x₀, h₀ x₀ hx₀, rfl⟩

/-- ⭐**Realising the next root along a `□`-edge, with witnesses.**  Everything the parent
    `□`-necessitates about its committed roots and the new one is consistent with the child, the
    new root's items at a fresh `nt` and its witnesses at their roots. -/
theorem grealise_consistentW (hF : ModalSys.Four = true) (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {Γ : Ctx} [Γ.Presented] {M : Set (WFF σ Γ 0)}
    (hM : Theory.IsMCS M) {A : VarType} {Γs Γt : Ctx} [Γs.Flat] [Γs.Presented] [Γt.Presented]
    [Γt.Flat] {ns nt : ℕ} (hns : Γs.RootFresh (.free ns)) (hnt : Γt.RootFresh (.free nt))
    (hle : (Γs.insert (.free ns) A).Le Γ) {N : Set (WFF σ Γt 0)} (hN : Theory.IsMCS N)
    {f : VarSymb → LEnt σ} (hf : EntOk Γs.boxIn Γt f) {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw)
    (htr : GTransferW M Γs ((Ctx.le_insert hns.root A).trans hle) N f fw hf hw)
    {Rr : WitReal} (hRw : WitReal.wits Rr = rWits ns A)
    (hRf : Rr.Fresh (Γt.insert (.free nt) A.gc)) :
    Theory.Consistent (WFF.mono ((Ctx.le_insert hnt.root A.gc).trans
        (Ctx.le_addWits _ Rr hRf)) '' N ∪
      {φ | ∃ ψ, WFF.mono hle (WFF.box (Γ := Γs.insert (.free ns) A) ψ) ∈ M ∧
        φ = gextArrowW hF hO hk hnt hf hw hRw hRf ψ}) := by
  rintro ⟨L, hL, p⟩
  obtain ⟨ψ, hψ, hder⟩ := list_reduce
    (fun ψ => WFF.mono hle (WFF.box (Γ := Γs.insert (.free ns) A) ψ) ∈ M)
    (kBox_top_mem hM hle (kDecl_none _)) (fun h₁ h₂ => kBox_and_mem hM hle (kDecl_none _) h₁ h₂)
    (gextArrowW hF hO hk hnt hf hw hRw hRf) (fun _ _ => rfl)
    (WFF.mono ((Ctx.le_insert hnt.root A.gc).trans (Ctx.le_addWits _ Rr hRf)) '' N) L
    (fun δ hδ => (hL δ hδ).imp id id)
  exact grealise_oneW hF hO hk hM hns hnt hle hN hf hw htr hRw hRf hψ (derives_of_derives hder p)

end GArrow

end V12M
