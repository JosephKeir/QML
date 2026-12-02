import QML.QML_v12m_OBEdgeType

/-!
# QML v12m — an edge's theory receives the parent's necessities (the K transfer)

D-b′ piece 5, first part (docs §12.103).  With the **pull-back** reading (`kPull`: a child root
realising the parent's root `ns` reads as `ns`'s tuple of items), going out along an edge and
reading back is the weakening, up to η (⭐`edgeRead_edgeTr`): an item `u.box` goes by the item
map to its realisation's component, and the tuple's component there is `u.box`'s η-expansion
(B's `proj_tupB_mono`, `at_item_of_tupB_mono`).  No Leibniz step.  So (Refl) gives

* ⭐`EdgeType.kTransfer`: whatever is necessary at the parent holds at the edge, `⇑`s included.

What the edge must provide is `Realises`: the pull-backs' types, every committed item sent to its
realisation's component (OB's `obextF`), and the witness pull-back inverting the witness map.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature}

/-! ## The reading at a root -/

/-- At a declared root of the child the reading is that root's entry. -/
theorem edgeKap_root (H : Ctx) (c : ℕ) (L : List Entry) (ed : ℕ → SubE σ (kTgt H c L))
    (pw : ℕ → Option VarSymb) {n : ℕ} :
    ∀ (l : List Entry) {T : VarType}, (ctxOfE l) (.root (.free n)) = some T →
      edgeKap H c L ed pw l (.root (.free n)) = ed n
  | [], _, h => by cases h
  | .decl _ :: l, _, h => by
      rcases ctxOfE_decl_root h with ⟨rfl, -⟩ | ⟨hn, h'⟩
      · exact Subst.set_root _ _ _
      · rw [edgeKap, Subst.set_ne _ _ (fun he => hn (Root.free.inj (VarSymb.root.inj he)))]
        exact edgeKap_root H c L ed pw l h'
  | .wit _ :: l, _, h => edgeKap_root H c L ed pw l (ctxOfE_wit_root h)

/-- At a witness root of the child the reading is that root's witness entry. -/
theorem edgeKap_wit_root (H : Ctx) (c : ℕ) (L : List Entry) (ed : ℕ → SubE σ (kTgt H c L))
    (pw : ℕ → Option VarSymb) {m : ℕ} :
    ∀ (l : List Entry) {X : VarType}, (ctxOfE l).wit (.root (.free m)) = some X →
      (edgeKap H c L ed pw l).wit (.root (.free m)) = kWit pw m
  | [], _, h => by cases h
  | .decl _ :: l, _, h => edgeKap_wit_root H c L ed pw l (Ctx.insert_wit_some h)
  | .wit _ :: l, _, h => by
      by_cases hm : m = l.length
      · subst hm
        exact Subst.setW_wit_self _ _ _
      · rw [edgeKap, Subst.setW_wit_ne _ _ (fun he => hm (Root.free.inj (VarSymb.root.inj he)))]
        exact edgeKap_wit_root H c L ed pw l
          ((Ctx.addWit_wit h).resolve_right fun h' => hm (Root.free.inj (VarSymb.root.inj h'.1)))

/-! ## A pulled-back tuple, read at an item's image -/

/-- A substitution whose entry at the root `z` is the weakened tuple of the root `r` reads, along
    an encoded path, the weakened tuple of the address there. -/
theorem at_ext_of_tupB_mono [ModalSys.FourFalse] {Γ Δ : Ctx} (hf : Γ.Flat) (hle : Γ.boxIn.Le Δ)
    (θ : Subst σ Δ) (z r : Root) {A : VarType} (b : Bool) (hb : ModalSys.T = b)
    (hr : Γ.ref (.root r) = some A)
    (h : θ.at (.root z) = .tm (Term.mono hle (tupB (.root r) A b hb hr))) :
    ∀ {u : VarSymb} {U : VarType} (hu : Γ.ref u = some U), u.rt = r →
      θ.at ((VarSymb.root z).ext (encPath u.path)) = .tm (Term.mono hle (tupB u U b hb hu))
  | .root r', U, hu, hrt => by
      change r' = r at hrt
      subst hrt
      obtain rfl : U = A := Option.some.inj (hu.symm.trans hr)
      exact h
  | .step u s, U, hu, hrt => by
      have hproj : s.isStruct = true := (reach_ppathC hf hu).1 s (by simp [VarSymb.path])
      have hu' := hu
      simp only [Ctx.ref, if_pos hproj] at hu'
      cases hU : Γ.ref u with
      | none => rw [hU] at hu'; cases hu'
      | some U' =>
          rw [hU] at hu'
          have ih := at_ext_of_tupB_mono hf hle θ z r b hb hr h hU hrt
          change θ.at ((VarSymb.root z).ext (encPath (u.path ++ [s]))) = _
          rw [show encPath (u.path ++ [s]) = encPath u.path ++ [encStep s] from
            List.map_append, VarSymb.ext_step, Subst.at_proj _ _ (encStep_proj hproj), ih]
          exact proj_tupB_mono hle hb hU hproj hu' hu

/-! ## What an edge provides -/

/-- ⭐**An edge's realisations** (§12.103): a pulled-back child root has the type of its parent
    root's tuple; every committed item goes, by the item map, to its realisation's component
    (OB's `obextF`); the witness pull-back inverts the witness map and lands on witnesses of the
    parent's view, off the tuple's root. -/
structure Realises (Γs H : Ctx) (L : List Entry) (c : ℕ) (g : VarSymb → LEnt σ)
    (fw : VarSymb → ℕ) (pd : ℕ → Option (ℕ × VarType)) (pw : ℕ → Option VarSymb) : Prop where
  pd_ty : ∀ n ns A, pd n = some (ns, A) →
    H.ref (.root (.free ns)) = some A ∧ (ctxOfE L) (.root (.free n)) = some A.bc
  item : ∀ u T, Γs.ref u = some (.VTypeBox T) → ∃ nt ns A, u.rt = .free ns ∧
    pd nt = some (ns, A) ∧ g (.step u .box) = .inl (itemAt (.free nt) u)
  wit_back : ∀ y X, Γs.boxIn.wit y = some X → pw (fw y) = some y
  pw_ok : ∀ n X y, (ctxOfE L).wit (.root (.free n)) = some X → pw n = some y →
    H.boxIn.wit y = some X ∧ y.rt ≠ .free c

variable [ModalSys.FourFalse]

/-- The pull-back entries fit. -/
theorem Realises.pullOk {Γs H : Ctx} {L : List Entry} {c : ℕ} (hc : H.boxIn.RootFresh (.free c))
    {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ} {pd : ℕ → Option (ℕ × VarType)}
    {pw : ℕ → Option VarSymb} (hR : Realises Γs H L c g fw pd pw) :
    PullOk H L c (kPull (σ := σ) hc L pd) pw where
  decl n T hn := by
    unfold kPull
    cases hp : pd n with
    | none => exact ref_epath L hn (Ctx.ref_insert_root _ _ _)
    | some p =>
        obtain ⟨ns, A⟩ := p
        obtain ⟨hr, hn'⟩ := hR.pd_ty n ns A hp
        dsimp only
        rw [dif_pos hr]
        exact Option.some.inj (hn'.symm.trans hn)
  wit := hR.pw_ok

/-! ## Out along the edge and back: the weakening -/

section Read

variable {Γs H : Ctx} [Γs.Flat] [H.Presented] [H.Flat] {L : List Entry} {c : ℕ}
  {g : VarSymb → LEnt σ} {fw : VarSymb → ℕ}
  {pd : ℕ → Option (ℕ × VarType)} {pw : ℕ → Option VarSymb}

/-- The committed part's view, with the parent as home, sits inside the reading's target. -/
theorem src_le_kTgt (hc : H.boxIn.RootFresh (.free c)) (hle : Γs.Le H) :
    (Γs.boxIn.withHome H).Le (kTgt H c L) :=
  (Ctx.boxIn_withHome_le hle).trans (Ctx.le_insert hc.rf (etup L))

/-- The weakening into the reading's target, as a substitution. -/
theorem coh_idRen_kTgt (hc : H.boxIn.RootFresh (.free c)) (hle : Γs.Le H) :
    Subst.Coh id (Γs.boxIn.withHome H) (Subst.idRen (σ := σ) (kTgt H c L)) :=
  ⟨Subst.cohL_idRen_le (src_le_kTgt hc hle), Subst.homesFit_id rfl fun _ => HEq.rfl⟩

/-- ⭐**Out along the edge and back is the weakening, up to η**, entry by entry. -/
theorem sim_edge_read (hc : H.boxIn.RootFresh (.free c)) (hle : Γs.Le H)
    (hw : WitOkE Γs (ctxOfE L) fw) (hR : Realises Γs H L c g fw pd pw) :
    Subst.Sim (Γs.boxIn.withHome H) (Subst.idRen (kTgt H c L))
      ((eSW σ ((ctxOfE L).withHome H) g fw).comp (edgeKap H c L (kPull hc L pd) pw L)
        (ok_edgeKap (hR.pullOk hc) L (List.suffix_refl L))
        (coh_edgeKap (hR.pullOk hc) L (List.suffix_refl L))) := by
  refine Subst.sim_of (fun v T _ hv => ?_) (fun _ y X hy => ?_)
  · obtain ⟨u, rfl, hu⟩ := boxIn_itemC (Γ := Γs) hv
    obtain ⟨nt, ns, A, hrt, hp, hgu⟩ := hR.item u T hu
    obtain ⟨hr, hnt⟩ := hR.pd_ty nt ns A hp
    have hκ : (edgeKap H c L (kPull hc L pd) pw L).at (.root (.free nt)) =
        .tm (Term.mono (Ctx.le_insert hc.rf (etup L))
          (tupB (σ := σ) (.root (.free ns)) A ModalSys.T rfl hr)) := by
      change edgeKap H c L (kPull hc L pd) pw L (.root (.free nt)) = _
      rw [edgeKap_root H c L _ pw L hnt]
      unfold kPull
      rw [hp]
      dsimp only
      rw [dif_pos hr]
    have hit := at_item_of_tupB_mono (Ctx.le_insert hc.rf (etup L)) _ (.free nt) (hle.ref hu)
      ModalSys.T rfl (at_ext_of_tupB_mono inferInstance (Ctx.le_insert hc.rf (etup L)) _
        (.free nt) (.free ns) ModalSys.T rfl hr hκ (hle.ref hu) hrt)
    change SubE.Sim T (.ren (.step u .box))
      ((eS σ ((ctxOfE L).withHome H) g (.step u .box)).comp _ _ _)
    rw [eS_item g rfl, hgu]
    change SubE.Sim T (.ren _) ((edgeKap H c L (kPull hc L pd) pw L).at (itemAt (.free nt) u))
    rw [hit, Term.mono_eta]
    exact .ren_eta _ _
  · change WitE.Sim X (.ren y) ((edgeKap H c L (kPull hc L pd) pw L).wit (.root (.free (fw y))))
    rw [edgeKap_wit_root H c L _ pw L (hw y X hy)]
    unfold kWit
    rw [hR.wit_back y X hy]
    exact .refl _

/-- Its homes: the identity's on both sides. -/
theorem simHomes_edge_read (hc : H.boxIn.RootFresh (.free c))
    (hR : Realises Γs H L c g fw pd pw) :
    Subst.SimHomes (Γs.boxIn.withHome H) (Subst.idRen (kTgt H c L))
      ((eSW σ ((ctxOfE L).withHome H) g fw).comp (edgeKap H c L (kPull hc L pd) pw L)
        (ok_edgeKap (hR.pullOk hc) L (List.suffix_refl L))
        (coh_edgeKap (hR.pullOk hc) L (List.suffix_refl L))) := fun hU =>
  Subst.simHomes_comp_idL_le (Γ := (ctxOfE L).withHome H)
    (ok_edgeKap (hR.pullOk hc) L (List.suffix_refl L))
    (coh_edgeKap (hR.pullOk hc) L (List.suffix_refl L))
    (coh_edgeKap (hR.pullOk hc) L (List.suffix_refl L)).home (fun _ => Ctx.HomeRel.refl _)
    (fun _ => rfl) (fun hU' => (edgeKap_home H c L _ pw L hU').symm) hU

/-- The identity, weakened into a larger target, substitutes as the weakening. -/
theorem subst_idRen_kTgt (hc : H.boxIn.RootFresh (.free c)) (hle : Γs.Le H)
    (χ : WFF σ (Γs.boxIn.withHome H) 0) :
    WFF.subst id (Subst.idRen (kTgt H c L)) (Subst.ok_idRen_le (src_le_kTgt hc hle))
      (coh_idRen_kTgt hc hle) Ctx.NoSlots.slots Ctx.NoSlots.slots χ =
      WFF.mono (src_le_kTgt hc hle) χ := by
  have hid := WFF.subst_id Subst.ok_idS Subst.coh_idS Ctx.NoSlots.slots χ
    (fun hU => ⟨ModalSys.noT_of_upOn hU, ModalSys.noFour_of_upOn hU⟩)
  rw [← congrArg (WFF.mono (src_le_kTgt hc hle)) hid,
    WFF.mono_subst (src_le_kTgt hc hle) _ _ _ _ _ Ctx.NoSlots.slots]
  exact (WFF.subst_congr ((Subst.idS σ _).mono (src_le_kTgt hc hle))
    (Subst.idRen (kTgt H c L)) _ _ _ _ _ _
    (Subst.sim_of (θ := (Subst.idS σ _).mono (src_le_kTgt hc hle))
      (θ' := Subst.idRen (kTgt H c L)) (fun _ _ _ _ => .refl _) (fun _ _ _ _ => .refl _)) χ
    (Subst.SimHomes.mono_id (θ' := Subst.idRen (σ := σ) (kTgt H c L)) (src_le_kTgt hc hle)
      (fun _ => Ctx.HomeRel.refl _) (fun _ => rfl) (fun _ => rfl))).symm

/-- ⭐**An edge translation read back at the parent is the formula, weakened.** -/
theorem edgeRead_edgeTr (hc : H.boxIn.RootFresh (.free c)) (hle : Γs.Le H)
    (hg : EntOk Γs.boxIn (ctxOfE L) g) (hw : WitOkE Γs (ctxOfE L) fw)
    (hR : Realises Γs H L c g fw pd pw) (χ : WFF σ (Γs.boxIn.withHome H) 0) :
    edgeRead (hR.pullOk hc) (edgeTr hle (ctxOfE_home L) hg hw χ) =
      WFF.mono (src_le_kTgt hc hle) χ := by
  unfold edgeRead edgeTr
  rw [WFF.subst_comp _ _ (Subst.idRen (kTgt H c L)) _ _ _ _
    (Subst.ok_idRen_le (src_le_kTgt hc hle)) (coh_idRen_kTgt hc hle) _ _ _
    (sim_edge_read hc hle hw hR) χ (simHomes_edge_read hc hR)]
  exact subst_idRen_kTgt hc hle χ

/-! ## The K transfer -/

/-- ⭐**The K transfer** (§12.103): what is necessary at the parent, read along the edge, is in
    the edge's theory, `⇑`s included. -/
theorem EdgeType.kTransfer (hc : H.boxIn.RootFresh (.free c)) (hle : Γs.Le H)
    (hg : EntOk Γs.boxIn (ctxOfE L) g) (hw : WitOkE Γs (ctxOfE L) fw)
    (hR : Realises Γs H L c g fw pd pw) {C : WFF σ (kTgt H c L) 0} {Mx : Set (WFF σ H 0)}
    {Me : Set (WFF σ ((ctxOfE L).withHome H) 0)} (hMx : Theory.IsMCS Mx)
    (hE : EdgeType hc (hR.pullOk hc) C Mx Me) (χ : WFF σ (Γs.boxIn.withHome H) 0)
    (hχ : WFF.box (WFF.mono (Ctx.boxIn_withHome_le hle) χ) ∈ Mx) :
    edgeTr hle (ctxOfE_home L) hg hw χ ∈ Me := by
  by_contra hn
  have hneg := (hE.compl _).resolve_left hn
  have hpos := hE.refl [(edgeTr hle (ctxOfE_home L) hg hw χ).neg]
    (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hneg)
  have p : Proof σ (kTgt H c L)
      [WFF.weaken hc.rf (etup L) (WFF.mono (Ctx.boxIn_withHome_le hle) χ)]
      (C.and (edgeRead (hR.pullOk hc) (eConj [(edgeTr hle (ctxOfE_home L) hg hw χ).neg]))).neg := by
    change Proof σ _ _ (C.and ((edgeRead (hR.pullOk hc)
      (edgeTr hle (ctxOfE_home L) hg hw χ)).neg.and .top)).neg
    rw [edgeRead_edgeTr hc hle hg hw hR, WFF.weaken, WFF.mono_mono]
    exact .imp_intro (.imp_elim (.and_elim_l (.and_elim_r (Proof.lookup List.mem_cons_self)))
      (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self)))
  have q := Proof.K_box (Δ := [WFF.mono (Ctx.boxIn_withHome_le hle) χ])
    (Proof.all_intro (Δ := [WFF.mono (Ctx.boxIn_withHome_le hle) χ]) c (etup L) hc p)
  exact (hMx.neg_mem_iff.mp hpos) (hMx.closed ⟨[_], fun ψ hψ => by
    rw [List.mem_singleton.mp hψ]; exact hχ, ⟨q⟩⟩)

end Read

end OBArrow

end V12M
