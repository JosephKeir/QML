import QML.QML_v12m_OBAbs
import QML.QML_v12m_GRealWit

/-!
# QML v12m — OB's realisation layer: realising a root with its witnesses, without 4 (§12.84)

The parent commits its next root `r = free ns : A` along a `□`-edge; the child gains `z = free nt`
at B's type `A.bc` (`r`'s items, no kept object) and a witness root per witness of `r` (a
realisation `Rr` of `rWits ns A`).  G's `GRealWit` without the kept items, with one change: under
`⇑` the edge transfers **up-local** necessities only (`OBTransferW`, docs §12.81 2), since a `⇑`
escaping into a flat node language reads as `⊥` while U2 puts `□⇑θ°` into every theory.

* `WFF.upReach_split`: a case split stays as local as the formula.
* `obextF`, ⭐`itemOk_obextF`: the entry map extended by B's fresh realisation.
* ⭐`subst_obext_obabsW`: the abstraction translated along the edge and opened at the Henkin root
  is the base translation.
* ⭐`OBTransferW`, `obextArrowW`, ⭐`obrealise_consistentW`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- ⭐A case split over witnesses stays as local as the formula. -/
theorem WFF.upReach_split {σ : Signature} : ∀ (Γ : Ctx) [Γ.Presented]
    (W : List (VarSymb × VarType)) (hW : Γ.WitsOK W) (ψ : WFF σ Γ 0),
    (WFF.split Γ W hW ψ).upReach ≤ ψ.upReach
  | _, _, [], _, _ => le_rfl
  | Γ, _, (y, Y) :: W, hW, ψ => by
      have hc : Γ.RootFresh (.free (Ctx.Presented.bound Γ)) := Ctx.Presented.fresh_bound _ le_rfl
      letI : (Γ.insert (.free (Ctx.Presented.bound Γ)) Y).Presented :=
        Ctx.Presented.insertFree inferInstance _ hc Y
      refine max_le ((WFF.upReach_split Γ W hW.tail _).trans (WFF.upReach_subst _ _ _ _ _ ψ))
        ((WFF.upReach_subst _ _ _ _ _ _).trans ((WFF.upReach_split _ W _ _).trans
          (WFF.upReach_subst _ _ _ _ _ ψ)))

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## The entry map extended by a fresh realisation -/

/-- An entry map extended by B's fresh realisation of `c : A` at `z`: `c`'s items to `z`'s
    components. -/
def obextF (f : VarSymb → LEnt σ) (c z : ℕ) (v : VarSymb) : LEnt σ :=
  match v with
  | .step u _ => if u.rt = .free c then .inl (itemAt (.free z) u) else f v
  | .root _ => f v

theorem obextF_new {f : VarSymb → LEnt σ} {c z : ℕ} {u : VarSymb} (h : u.rt = .free c)
    (s : Step) : obextF f c z (.step u s) = .inl (itemAt (.free z) u) := if_pos h

theorem obextF_old {f : VarSymb → LEnt σ} {c z : ℕ} {u : VarSymb} (h : ¬ u.rt = .free c)
    (s : Step) : obextF f c z (.step u s) = f (.step u s) := if_neg h

/-- An older root's item is an item of the older roots' view. -/
theorem boxIn_old [ModalSys.FourOff] {Γs : Ctx} {ns : ℕ} {A : VarType} {u : VarSymb}
    {T : VarType} (hrt : ¬ u.rt = .free ns)
    (hu : (Γs.insert (.free ns) A).ref u = some (.VTypeBox T)) :
    Γs.boxIn (.step u .box) = some T :=
  (Ctx.ref_nonproj _ rfl).symm.trans
    (Ctx.ref_boxIn_of ModalSys.FourOff.keepOnly (by rwa [Ctx.ref_insert_ne A hrt] at hu))

/-- ⭐The extended entry map types the new view. -/
theorem itemOk_obextF [ModalSys.FourOff] {A : VarType} {Γs Γt : Ctx} [Γs.Flat] {ns nt : ℕ}
    (hnt : Γt.RootFresh (.free nt)) {f : VarSymb → LEnt σ} (hf : EntOk Γs.boxIn Γt f) :
    EntOk (Γs.insert (.free ns) A).boxIn (Γt.insert (.free nt) A.bc) (obextF f ns nt) := by
  intro v T hl hv
  obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
  by_cases hrt : u.rt = .free ns
  · rw [obextF_new hrt]
    exact ref_itemC (inferInstance : (Γs.insert (.free ns) A).Flat) hu
      (by rw [hrt]; exact Ctx.ref_insert_root _ _ _) (Ctx.ref_insert_root _ _ _)
  · rw [obextF_old hrt]
    exact okRef_entOf_mono (Ctx.le_insert hnt.rf A.bc) (hf _ T hl (boxIn_old hrt hu))

/-! ## The abstraction, translated and opened at the Henkin root -/

/-- ⭐**The abstraction, translated along the edge and opened at the Henkin root `nt`, is the
    base translation** (`r`'s items to `nt`'s components, `r`'s witnesses absent): G's
    `subst_gext_gabsW` with B's realisation. -/
theorem subst_obext_obabsW [ModalSys.FourOff] {A : VarType} {Γs Γt : Ctx} [Γs.Flat] [Γt.Flat]
    {ns nt : ℕ} (hnt : Γt.RootFresh (.free nt)) {f : VarSymb → LEnt σ}
    (hf : EntOk Γs.boxIn Γt f) {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw)
    (ψ : WFF σ (Γs.insert (.free ns) A).boxIn 0) :
    WFF.subst (eIdxW (obextF f ns nt) fw)
        (eSWA σ (Γt.insert (.free nt) A.bc) (obextF f ns nt) fw ns)
        (ok_eSWA (itemOk_obextF hnt hf)
          (fun y X hy => (Ctx.le_insert hnt.rf A.bc).wit _ _ (hw y X hy)))
        (coh_eSWA (itemOk_obextF hnt hf)
          (fun y X hy => (Ctx.le_insert hnt.rf A.bc).wit _ _ (hw y X hy)))
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ =
      WFF.subst (VarSymb.slotToFree (eIdxW f fw) 0 nt)
        ((eSW σ Γt f fw).toFree 0 nt A.bc hnt.rf)
        (Subst.ok_toFree (ok_eSW hf hw) A.bc _)
        (Subst.coh_toFree (ok_eSW hf hw) (coh_eSW hf hw) Ctx.NoSlots.slots A.bc _)
        (obAbsCtx_slots A Γs) Ctx.NoSlots.slots (obabsW A Γs ns ψ) := by
  refine (WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ).symm
  refine Subst.sim_of ?_ fun _ y X _ => ?_
  rotate_left
  · change WitE.Sim X (if y.rt = .free ns then .absent else .ren _)
      ((if y.rt = .free ns then WitE.absent else .ren y).comp _ _ _)
    split_ifs
    · exact .refl _
    · exact .refl _
  intro v T hl hv
  obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
  obtain ⟨hup, -⟩ := reach_ppathC (inferInstance : (Γs.insert (.free ns) A).Flat) hu
  change SubE.Sim T ((eS σ _ (obextF f ns nt)) (.step u .box)) _
  rw [eS_item _ rfl, Subst.comp_apply, show (itemSW σ (obAbsCtx A Γs) (obAbsF ns) ns).ty
    (.step u .box) = .ren (obAbsF ns (.step u .box)) from rfl]
  by_cases hrt : u.rt = .free ns
  · rw [obextF_new hrt, obAbsF_new hrt]
    change SubE.Sim T _ ((Subst.toFree _ 0 nt A.bc _).at (itemAt (.bnd 0) u))
    have hat := at_toFree_reroot (eSW σ Γt f fw) nt A.bc hnt.rf (itemAt (.bnd 0) u)
      (itemAt_ppath hup _)
    rw [itemAt_reroot, itemAt_reroot] at hat
    rw [hat]
    exact .refl _
  · rw [obextF_old hrt, obAbsF_old hrt]
    change SubE.Sim T _ ((Subst.toFree _ 0 nt A.bc _).at (.step u .box))
    rw [Subst.at_nonproj _ hl]
    simp only [Subst.toFree]
    rw [if_neg (fun h => by cases h)]
    change SubE.Sim T _ (SubE.mono _ ((eS σ Γt f) (.step u .box)))
    rw [eS_item _ rfl, entOf_mono _ (hf _ T hl (boxIn_old hrt hu))]
    exact .refl _

/-! ## The transfer of an OB edge, and the realisation -/

/-- ⭐**The up-local necessity transfer of a `□`-edge with witnesses**: whatever the source
    `□`-necessitates about its committed part `Γs`, by an up-local formula (every `⇑` returning
    inside it, B1's form), the target says of the images, the view's witnesses at their witness
    roots.  G's `GTransferW` restricted to `ψ.upReach = 0` (docs §12.81 2). -/
def OBTransferW {Γ : Ctx} (M : Set (WFF σ Γ 0)) (Γs : Ctx) [Γs.Flat] (hle : Γs.Le Γ) {Γt : Ctx}
    [Γt.Flat] (N : Set (WFF σ Γt 0)) (f : VarSymb → LEnt σ) (fw : VarSymb → ℕ)
    (hf : EntOk Γs.boxIn Γt f) (hw : WitOkE Γs Γt fw) : Prop :=
  ∀ ψ : WFF σ Γs.boxIn 0, ψ.upReach = 0 → WFF.mono hle (WFF.box (Γ := Γs) ψ) ∈ M →
    WFF.subst (eIdxW f fw) (eSW σ Γt f fw) (ok_eSW hf hw) (coh_eSW hf hw)
      Ctx.NoSlots.slots Ctx.NoSlots.slots ψ ∈ N

/-- ⭐**The realisation's translation**: the parent's new root `ns`'s items to `nt`'s
    components, its witnesses to their roots (`Rr`), the older witnesses by `fw`. -/
noncomputable abbrev obextArrowW [ModalSys.FourOff] (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {A : VarType} {Γs Γt : Ctx} [Γs.Flat] [Γt.Flat] {ns nt : ℕ}
    (hnt : Γt.RootFresh (.free nt)) {f : VarSymb → LEnt σ} (hf : EntOk Γs.boxIn Γt f)
    {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw) {Rr : WitReal} (hRw : WitReal.wits Rr = rWits ns A)
    (hRf : Rr.Fresh (Γt.insert (.free nt) A.bc)) (ψ : WFF σ (Γs.insert (.free ns) A).boxIn 0) :
    WFF σ ((Γt.insert (.free nt) A.bc).addWits Rr) 0 :=
  WFF.subst (Subst.buildIdx σ (eIdxW (obextF f ns nt) fw) Rr hRf)
    (Subst.buildR (eSWA σ _ (obextF f ns nt) fw ns) Rr hRf)
    (Subst.ok_buildR hO hk (ok_eSWA (itemOk_obextF hnt hf)
      (witOkE_le hw (Ctx.le_insert hnt.rf A.bc))) Rr hRf (realOK hRw))
    (Subst.coh_buildR hO hk (ok_eSWA (itemOk_obextF hnt hf)
      (witOkE_le hw (Ctx.le_insert hnt.rf A.bc)))
      (coh_eSWA (itemOk_obextF hnt hf)
        (witOkE_le hw (Ctx.le_insert hnt.rf A.bc))) Rr hRf (realOK hRw))
    Ctx.NoSlots.slots ((Ctx.NoSlots.slots (Γ := Γt.insert (.free nt) A.bc)).addWits Rr) ψ

/-- One up-local necessity of the parent about its new root is consistent with the child. -/
theorem obrealise_oneW [ModalSys.FourOff] (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {Γ : Ctx} [Γ.Presented] {M : Set (WFF σ Γ 0)}
    (hM : Theory.IsMCS M) {A : VarType} {Γs Γt : Ctx} [Γs.Flat] [Γs.Presented] [Γt.Presented]
    [Γt.Flat] {ns nt : ℕ} (hns : Γs.RootFresh (.free ns)) (hnt : Γt.RootFresh (.free nt))
    (hle : (Γs.insert (.free ns) A).Le Γ) {N : Set (WFF σ Γt 0)} (hN : Theory.IsMCS N)
    {f : VarSymb → LEnt σ} (hf : EntOk Γs.boxIn Γt f) {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw)
    (htr : OBTransferW M Γs ((Ctx.le_insert hns.rf A).trans hle) N f fw hf hw)
    {Rr : WitReal} (hRw : WitReal.wits Rr = rWits ns A)
    (hRf : Rr.Fresh (Γt.insert (.free nt) A.bc))
    {ψ : WFF σ (Γs.insert (.free ns) A).boxIn 0} (hψu : ψ.upReach = 0)
    (hψ : WFF.mono hle (WFF.box (Γ := Γs.insert (.free ns) A) ψ) ∈ M) :
    Theory.Consistent (WFF.mono ((Ctx.le_insert hnt.rf A.bc).trans
        (Ctx.le_addWits _ Rr hRf)) '' N ∪ {obextArrowW hO hk hnt hf hw hRw hRf ψ}) := by
  letI : (Γs.insert (.free ns) A).Presented := Ctx.Presented.insertFree inferInstance ns hns A
  letI : (Γt.insert (.free nt) A.bc).Presented := Ctx.Presented.insertFree inferInstance nt hnt _
  let χ := WFF.split _ (rWits ns A) (rWits_ok A) ψ
  -- `□ψ` gives `□∃y. ψ̃(y)` for the split, about the older roots only.
  have hex : WFF.mono ((Ctx.le_insert hns.rf A).trans hle)
      (WFF.box (Γ := Γs) (.ex A.bc (obabsW A Γs ns χ))) ∈ M := by
    refine hM.closed ⟨[WFF.mono hle (WFF.box ψ)], fun x hx => by
      rw [List.mem_singleton.mp hx]; exact hψ, ?_⟩
    have h := Provable.monoCtx (Δs := [WFF.box (Γ := Γs.insert (.free ns) A) ψ]) hle
      ⟨Proof.K_box (Δ := [ψ]) (Proof.ex_intro A.bc
        (tup (.root (.free ns)) A (Ctx.ref_insert_root Γs (.free ns) A))
        (Proof.conv (instantiate_tup_obabsW_split A Γs ns hns ψ).symm
          (Proof.split _ hO (rWits ns A) (rWits_ok A) ψ)))⟩
    rw [← WFF.mono_mono (Ctx.le_insert hns.rf A) hle]
    exact h
  -- It is up-local, so the transfer carries it; its Henkin witness is at `nt`.
  have hexu : (WFF.ex A.bc (obabsW A Γs ns χ)).upReach = 0 :=
    Nat.le_zero.mp ((upReach_obabsW A Γs ns χ).trans
      ((WFF.upReach_split _ _ _ ψ).trans hψu.le))
  have hN' := htr _ hexu hex
  have hsub := subst_obext_obabsW hnt hf hw χ
  rw [← WFF.instantiate_toFree (eSW σ Γt f fw) (ok_eSW hf hw) (coh_eSW hf hw)
      Ctx.NoSlots.slots Ctx.NoSlots.slots nt hnt A.bc Ctx.NoSlots.slots
      (obabsW A Γs ns χ), WFF.instantiate_eta_openFree _ hnt Ctx.NoSlots.slots] at hsub
  change _ ∈ N at hN'
  have hc := henkin_consistent hN.1 (Theory.Derives.of_mem hN') hnt
  rw [← hsub] at hc
  -- A refutation with the witness roots reads them away (`Proof.realWits`).
  rintro ⟨Δ, hΔ, ⟨p⟩⟩
  obtain ⟨Δ₀, h₀, h₁⟩ := exists_hyps_cons_map (P := fun x => x ∈ N)
    (WFF.mono ((Ctx.le_insert hnt.rf A.bc).trans (Ctx.le_addWits _ Rr hRf)))
    (obextArrowW hO hk hnt hf hw hRw hRf ψ) Δ (fun δ hδ => by
      rcases hΔ δ hδ with ⟨x, hx, rfl⟩ | h
      · exact .inr ⟨x, hx, rfl⟩
      · exact .inl (Set.mem_singleton_iff.mp h))
  have p₁ := Proof.ofSubset h₁ p
  have eN : Δ₀.map (WFF.mono ((Ctx.le_insert hnt.rf A.bc).trans (Ctx.le_addWits _ Rr hRf))) =
      (Δ₀.map (WFF.mono (Ctx.le_insert hnt.rf A.bc))).map
        (WFF.mono (Ctx.le_addWits _ Rr hRf)) := by
    rw [List.map_map]
    exact List.map_congr_left fun φ _ => (WFF.mono_mono _ _ φ).symm
  have p₂ := Proof.realWits hO hk Rr hRf (realOK hRw) _
    (ok_eSWA (itemOk_obextF hnt hf) (witOkE_le hw (Ctx.le_insert hnt.rf A.bc)))
    (coh_eSWA (itemOk_obextF hnt hf) (witOkE_le hw (Ctx.le_insert hnt.rf A.bc)))
    (noTm_eSWA _ _ _ _) _ ψ (Proof.castHyps (congrArg (_ :: ·) eN) p₁)
  rw [WFF.split_congr hRw _ (rWits_ok A)] at p₂
  refine hc ⟨_ :: Δ₀.map (WFF.mono (Ctx.le_insert hnt.rf A.bc)), fun x hx => ?_, ⟨p₂⟩⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr (Set.mem_singleton _)
  · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
    exact .inl ⟨x₀, h₀ x₀ hx₀, rfl⟩

/-- ⭐**Realising the next root along an OB `□`-edge, with witnesses.**  Everything the parent
    `□`-necessitates up-locally about its committed roots and the new one is consistent with the
    child, the new root's items at a fresh `nt` and its witnesses at their roots. -/
theorem obrealise_consistentW [ModalSys.FourOff] (hO : ModalSys.Opt = true)
    (hk : ModalSys.keepOpt = false) {Γ : Ctx} [Γ.Presented] {M : Set (WFF σ Γ 0)}
    (hM : Theory.IsMCS M) {A : VarType} {Γs Γt : Ctx} [Γs.Flat] [Γs.Presented] [Γt.Presented]
    [Γt.Flat] {ns nt : ℕ} (hns : Γs.RootFresh (.free ns)) (hnt : Γt.RootFresh (.free nt))
    (hle : (Γs.insert (.free ns) A).Le Γ) {N : Set (WFF σ Γt 0)} (hN : Theory.IsMCS N)
    {f : VarSymb → LEnt σ} (hf : EntOk Γs.boxIn Γt f) {fw : VarSymb → ℕ} (hw : WitOkE Γs Γt fw)
    (htr : OBTransferW M Γs ((Ctx.le_insert hns.rf A).trans hle) N f fw hf hw)
    {Rr : WitReal} (hRw : WitReal.wits Rr = rWits ns A)
    (hRf : Rr.Fresh (Γt.insert (.free nt) A.bc)) :
    Theory.Consistent (WFF.mono ((Ctx.le_insert hnt.rf A.bc).trans
        (Ctx.le_addWits _ Rr hRf)) '' N ∪
      {φ | ∃ ψ, ψ.upReach = 0 ∧ WFF.mono hle (WFF.box (Γ := Γs.insert (.free ns) A) ψ) ∈ M ∧
        φ = obextArrowW hO hk hnt hf hw hRw hRf ψ}) := by
  rintro ⟨L, hL, p⟩
  obtain ⟨ψ, ⟨hψ, hψu⟩, hder⟩ := list_reduce
    (fun ψ => WFF.mono hle (WFF.box (Γ := Γs.insert (.free ns) A) ψ) ∈ M ∧ ψ.upReach = 0)
    ⟨kBox_top_mem hM hle (kDecl_none _), rfl⟩
    (fun h₁ h₂ => ⟨kBox_and_mem hM hle (kDecl_none _) h₁.1 h₂.1, by
      change max _ _ = 0
      rw [h₁.2, h₂.2]
      rfl⟩)
    (obextArrowW hO hk hnt hf hw hRw hRf) (fun _ _ => rfl)
    (WFF.mono ((Ctx.le_insert hnt.rf A.bc).trans (Ctx.le_addWits _ Rr hRf)) '' N) L
    (fun δ hδ => (hL δ hδ).imp id fun ⟨ψ, hψu, hψ, e⟩ => ⟨ψ, ⟨hψ, hψu⟩, e⟩)
  exact obrealise_oneW hO hk hM hns hnt hle hN hf hw htr hRw hRf hψu hψ
    (derives_of_derives hder p)

end OBArrow

end V12M
