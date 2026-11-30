import QML.QML_v12m_GChildWit
import QML.QML_v12m_WitSplitW

/-!
# QML v12m — the growing tree: abstracting a new root with witnesses

Realising a parent's new root `r = free n : A` along an edge abstracts `r`'s items into a bound
variable (`gabs`).  With arrow witnesses in force the `□` view also has `r`'s witnesses `r·p`
(`rWits`), which the abstracted context lacks; the abstraction sends them to `.absent`
(`itemSW`), and instantiating it back at `r`'s tuple gives the formula read at their absence
(`instantiate_gtup_gabsW`) — which is the formula itself for a case split over them
(`instantiate_gtup_gabsW_split`, by `WFF.Indep.split`).  Docs §12.57, step 3 (C), "(C3)".
-/

namespace V12M

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## A root's witnesses -/

/-- ⭐**A new root's witnesses in the `□` view**: one per possible component. -/
def rWits (n : ℕ) (A : VarType) : List (VarSymb × VarType) :=
  if ModalSys.arrowWit then A.diaPaths.map fun q => ((VarSymb.root (.free n)).ext q.1, q.2)
  else []

theorem rWits_ok {Γ : Ctx} [Γ.Flat] {n : ℕ} (A : VarType) :
    (Γ.insert (.free n) A).boxIn.WitsOK (rWits n A) := by
  intro yY hm
  unfold rWits at hm
  split_ifs at hm with hw
  · obtain ⟨⟨p, Y⟩, hq, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp, hwalk⟩ := (A.mem_diaPaths).mp hq
    have hr : (Γ.insert (.free n) A).ref ((VarSymb.root (.free n)).ext p) =
        some (.VTypeDia Y) := by
      rw [Ctx.ref_ext_ppath _ p _ hp, Ctx.ref_insert_root]
      exact hwalk
    have hwit := boxIn_wit_of_dia hw hr
    exact ⟨hwit, contentFree_boxIn hwit⟩
  · simp at hm

/-- Every witness of the view at the new root is one of its witnesses. -/
theorem mem_rWits {Γ : Ctx} [Γ.Flat] {n : ℕ} {A : VarType}
    {y : VarSymb} {Y : VarType} (h : (Γ.insert (.free n) A).boxIn.wit y = some Y)
    (hrt : y.rt = .free n) : (y, Y) ∈ rWits n A := by
  obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp h
  have hw : ModalSys.arrowWit = true := ModalSys.arrowWit_iff.mpr ⟨hO, hk⟩
  have hp : PPath y.path := ((inferInstance : (Γ.insert (.free n) A).Flat).addr hr).1
  have hwalk : A.walk y.path = some (.VTypeDia Y) := by
    have e := Ctx.ref_ext_ppath (Γ.insert (.free n) A) y.path (.root y.rt) hp
    rw [← VarSymb.eq_root_ext y, hr, hrt, Ctx.ref_insert_root] at e
    exact e.symm
  unfold rWits
  rw [if_pos hw]
  refine List.mem_map.mpr ⟨(y.path, Y), (A.mem_diaPaths).mpr ⟨hp, hwalk⟩, ?_⟩
  rw [← hrt, ← VarSymb.eq_root_ext y]

/-! ## The abstraction's substitution, with witness entries -/

/-- The item substitution of `gabs`, with the new root's witnesses absent and the older ones
    kept. -/
def itemSW (σ : Signature) (Δ : Ctx) (f : VarSymb → VarSymb) (n : ℕ) : Subst σ Δ where
  ty := (itemS σ Δ f).ty
  wit y := if y.rt = .free n then .absent else .ren y

theorem ok_itemSW (hF : ModalSys.Four = true) (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ) :
    Subst.Ok (Γ.insert (.free n) A).boxIn (itemSW σ (gabsCtx none A Γ) (gabsF A n) n) := by
  refine ⟨fun v T hl hT => ?_, fun hO y X hy => ?_⟩
  · obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hT
    have hs : s.isStruct = false := hl
    change (if s.isStruct then SubE.hide else .ren (gabsF A n (.step u s))).OkRef T
    rw [if_neg (by simp [hs])]
    exact itemOk_gabsF hF A Γ n (kOld_none n) kindOk_none _ T hl hT
  · change (if y.rt = .free n then WitE.absent else .ren y).OkW X
    split_ifs with hrt
    · trivial
    · obtain ⟨hO', hk, hr⟩ := Ctx.boxIn_wit.mp hy
      rw [Ctx.ref_insert_ne A hrt] at hr
      exact (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ.kView none)).rf _).wit _ _
        (Ctx.boxIn_wit.mpr ⟨hO', hk, hr⟩)

theorem coh_itemSW (hF : ModalSys.Four = true) (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ) :
    Subst.Coh (itemIdx (gabsF A n)) (Γ.insert (.free n) A).boxIn
      (itemSW σ (gabsCtx none A Γ) (gabsF A n) n) := by
  refine Subst.coh_of (ok_itemSW hF A Γ n) ?_ ?_ (fun _ y X _ _ hyd _ => ?_)
    (fun _ y X _ _ hyd _ _ => ?_) (fun y X _ _ hyd _ => ?_) (fun y X _ _ hyd _ => ?_)
  · intro v T hv hT p _
    obtain ⟨u, s, rfl, hu, -⟩ := boxIn_item hT
    have hs : s.isStruct = false := hv
    change (if s.isStruct then SubE.hide else .ren (gabsF A n (.step u s))).idxAlong p = _
    rw [if_neg (by simp [hs]), itemIdx_item (gabsF A n) hu hs p]
    rfl
  · intro _ y X hy p hp _
    change (if y.rt = .free n then WitE.absent else .ren y).Lands p at hp
    change (if y.rt = .free n then WitE.absent else .ren y).idxAlong p = _
    split_ifs at hp ⊢ with hrt
    · exact (hp : False).elim
    · have hyp : PPath y.path :=
        ((inferInstance : (Γ.insert (.free n) A).Flat).addr (Ctx.boxIn_wit.mp hy).2.2).1
      rcases p with _ | ⟨s, k⟩
      · unfold itemIdx
        change y = (match splitLevel y.path with
          | some (q, s, k) => _
          | none => y)
        rw [splitLevel_ppath_none hyp]
      · obtain rfl := WitE.lands_cons hp
        change (VarSymb.step y .dia).ext k = itemIdx (gabsF A n) ((VarSymb.step y .dia).ext k)
        rw [itemIdx_item (gabsF A n) hyp (s := .dia) rfl k, gabsF_old hrt]
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd

/-- ⭐**The abstraction of a formula of the new root's `□` view, with witnesses.** -/
noncomputable def gabsW (hF : ModalSys.Four = true) (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ)
    (ψ : WFF σ (Γ.insert (.free n) A).boxIn 0) :
    WFF σ (gabsCtx none A Γ) 1 :=
  WFF.subst (itemIdx (gabsF A n)) (itemSW σ (gabsCtx none A Γ) (gabsF A n) n)
    (ok_itemSW hF A Γ n) (coh_itemSW hF A Γ n) Ctx.NoSlots.slots (gabsCtx_slots none A Γ) ψ

/-! ## Instantiating it back -/

/-- The identity of the view, with the new root's witnesses absent. -/
def absR (σ : Signature) (Δ : Ctx) (n : ℕ) : Subst σ Δ where
  ty v := .ren v
  wit y := if y.rt = .free n then .absent else .ren y

theorem at_absR (Δ : Ctx) (n : ℕ) : ∀ v, (absR σ Δ n).at v = .ren v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((absR σ Δ n).at v).proj s else SubE.ren (.step v s)) = _
      rw [at_absR Δ n v]
      split_ifs <;> rfl

theorem ok_absR (A : VarType) (Γ : Ctx) (n : ℕ) :
    Subst.Ok (Γ.insert (.free n) A).boxIn (absR σ (Γ.insert (.free n) A).boxIn n) := by
  refine ⟨fun v T hl hT => (Ctx.ref_nonproj _ hl).trans hT, fun _ y X hy => ?_⟩
  change (if y.rt = .free n then WitE.absent else .ren y).OkW X
  split_ifs
  · trivial
  · exact hy

theorem coh_absR (A : VarType) (Γ : Ctx) (n : ℕ) :
    Subst.Coh id (Γ.insert (.free n) A).boxIn (absR σ (Γ.insert (.free n) A).boxIn n) := by
  refine Subst.coh_of (ok_absR A Γ n) (fun v T _ _ p _ => rfl) (fun _ y X _ p hp _ => ?_)
    (fun _ y X _ _ hyd _ => ?_) (fun _ y X _ _ hyd _ _ => ?_) (fun y X _ _ hyd _ => ?_)
    (fun y X _ _ hyd _ => ?_)
  · change (if y.rt = .free n then WitE.absent else .ren y).Lands p at hp
    change (if y.rt = .free n then WitE.absent else .ren y).idxAlong p = _
    split_ifs at hp ⊢
    · exact (hp : False).elim
    · rfl
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd

/-- ⭐A formula of the new root's view, abstracted and instantiated at the tuple of its items, is
    the formula read at the absence of the root's witnesses. -/
theorem instantiate_gtup_gabsW (hF : ModalSys.Four = true) (A : VarType) (Γ : Ctx) [Γ.Flat]
    (n : ℕ) (hn : Γ.RootFresh (.free n)) (ψ : WFF σ (Γ.insert (.free n) A).boxIn 0) :
    WFF.instantiate Ctx.NoSlots.slots
      (Term.mono (Ctx.le_boxIn_kView _ none)
        (gtup hF (.root (.free n)) A (Ctx.ref_insert_root Γ (.free n) A)))
      (WFF.mono (gabsCtx_le none A hn) (gabsW hF A Γ n ψ)) =
      WFF.subst id (absR σ _ n) (ok_absR A Γ n) (coh_absR A Γ n) Ctx.NoSlots.slots
        Ctx.NoSlots.slots ψ := by
  have hs : (((Γ.insert (.free n) A).kView none).insert (.bnd 0) A.gc).SlotsFrom 1 :=
    (Ctx.NoSlots.slots (Γ := (Γ.insert (.free n) A).kView none)).insert A.gc
  unfold WFF.instantiate WFF.substRoot gabsW
  rw [WFF.subst_mono (gabsCtx_le none A hn) _ _ _ (gabsCtx_slots none A Γ) hs]
  refine WFF.subst_comp _ _ (absR σ _ n) _ _ _ _ (ok_absR A Γ n) (coh_absR A Γ n) _ _ _ ?_ ψ
  refine Subst.sim_of ?_ fun _ y X _ => ?_
  rotate_left
  · change WitE.Sim X (if y.rt = .free n then .absent else .ren y)
      ((if y.rt = .free n then WitE.absent else .ren y).comp _ _ _)
    split_ifs
    · exact .refl _
    · exact .refl _
  intro v T hl hv
  obtain ⟨u, s, rfl, hup, U, hU⟩ := boxIn_item hv
  have hs' : s.isStruct = false := hl
  change SubE.Sim T (.ren (.step u s))
    ((if s.isStruct then SubE.hide else .ren (gabsF A n (.step u s))).comp _ _ _)
  rw [if_neg (by simp [hs'])]
  by_cases hrt : u.rt = .free n
  · rw [gabsF_new hrt]
    change SubE.Sim T _ ((Subst.single (.bnd 0) _).at
      ((VarSymb.root (.bnd 0)).ext (gPath A u.path s)))
    have hwalk : A.walk u.path = some U := by
      have e := Ctx.ref_ext_ppath (Γ.insert (.free n) A) u.path (.root u.rt) hup
      rw [← VarSymb.eq_root_ext u, hU, hrt, Ctx.ref_insert_root] at e
      exact e.symm
    have hit : (Γ.insert (.free n) A).boxIn.ref (.step u s) = some T := by
      rw [Ctx.ref_nonproj _ hl]
      exact hv
    rw [at_gPath_gtupB hF (Ctx.le_boxIn_kView _ none) _ ModalSys.keepOnly rfl hs' A u.path
      (.root (.free n)) (.root (.bnd 0)) (Ctx.ref_insert_root Γ (.free n) A) hup hwalk
      (by change Subst.single (.bnd 0) _ (.root (.bnd 0)) = _; slot_rfl) u
      (by rw [← hrt]; exact VarSymb.eq_root_ext u) hit, Term.mono_eta]
    exact .ren_eta _ _
  · rw [gabsF_old hrt]
    change SubE.Sim T _ ((Subst.single (.bnd 0) _).at (.step u s))
    rw [Subst.single_at_ne (by
      change u.rt ≠ _
      obtain ⟨r, hr⟩ := (reach_ppathC inferInstance hU).2
      rw [hr]
      exact fun h => by cases h)]
    exact .refl _

/-- ⭐**For a case split over the root's witnesses, abstracting and instantiating gives the
    formula back.** -/
theorem instantiate_gtup_gabsW_split (hF : ModalSys.Four = true) (A : VarType) (Γ : Ctx)
    [Γ.Flat] [Γ.Presented] (n : ℕ) (hn : Γ.RootFresh (.free n))
    (ψ : WFF σ (Γ.insert (.free n) A).boxIn 0) :
    letI : (Γ.insert (.free n) A).Presented := Ctx.Presented.insertFree inferInstance n hn A
    WFF.instantiate Ctx.NoSlots.slots
      (Term.mono (Ctx.le_boxIn_kView _ none)
        (gtup hF (.root (.free n)) A (Ctx.ref_insert_root Γ (.free n) A)))
      (WFF.mono (gabsCtx_le none A hn) (gabsW hF A Γ n
        (WFF.split _ (rWits n A) (rWits_ok A) ψ))) =
      WFF.split _ (rWits n A) (rWits_ok A) ψ := by
  letI : (Γ.insert (.free n) A).Presented := Ctx.Presented.insertFree inferInstance n hn A
  rw [instantiate_gtup_gabsW hF A Γ n hn]
  refine (WFF.Indep.split _ _ (rWits_ok A) ∅ ψ (WFF.indep_empty ψ) _ id id _
    (Subst.idS σ _) _ Subst.ok_idS _ Subst.coh_idS _
    ⟨fun v T _ => ?_, fun _ y Y hy hyS => ?_, by simhomes_triv⟩
    ).trans (WFF.subst_id _ _ _ _)
  · rw [at_absR, Subst.at_idS]
    exact .refl _
  · change WitE.Sim Y (if y.rt = .free n then .absent else .ren y) (.ren y)
    split_ifs with hrt
    · exact absurd (Or.inr ⟨Y, mem_rWits hy hrt⟩) hyS
    · exact .refl _

end GArrow

end V12M
