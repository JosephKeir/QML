import QML.QML_v12m_GAbsWit
import QML.QML_v12m_BAbs
import QML.QML_v12m_SubstCongrK

/-!
# QML v12m — OB's realisation layer: abstracting a new root, without 4 (docs §12.84)

Realising a parent's new root `r = free n : A` along a `□`-edge abstracts `r`'s items into a bound
variable of type `A.bc` (B's `abs`, `itemAt (.bnd 0) u`), now over any flat context (an entry
list) and with `r`'s witnesses: they go to `.absent` (G's `itemSW`), and instantiating back at
`r`'s tuple gives the formula read at their absence, which is the formula itself for a case split
over them (G's `instantiate_gtup_gabsW_split`).  G's version of this file is `GAbs`/`GAbsWit`
under 4; this one has no kept items.

* `obAbsF`, ⭐`itemOk_obAbsF`: the item map and its typing.
* ⭐`obabsW`: the abstraction.
* `at_single_tupC`, `at_single_itemC`: B's tuple readings over a flat context.
* ⭐`instantiate_tup_obabsW_split`, `upReach_obabsW`.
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

/-! ## Substitutions with no home -/

/-- ⭐**A substitution with its homes dropped** (docs §12.94): `⇑` escaping its source goes to `⊥`.
    Right for a substitution whose source's home has no counterpart in the target's (an
    abstraction moves a root out of the home level); up-local formulas do not notice
    (`WFF.subst_congrK` at `0`). -/
def _root_.V12M.Subst.homeless {Δ : Ctx} (θ : Subst σ Δ) : Subst σ Δ :=
  { θ with home := fun _ => SubstStack.absent σ Δ.home }

theorem _root_.V12M.Subst.at_homeless {Δ : Ctx} (θ : Subst σ Δ) :
    ∀ v, θ.homeless.at v = θ.at v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then (θ.homeless.at v).proj s else θ.homeless (.step v s)) =
        (if s.isStruct then (θ.at v).proj s else θ (.step v s))
      rw [Subst.at_homeless θ v]
      rfl

theorem _root_.V12M.Subst.ok_homeless {Γ Δ : Ctx} {θ : Subst σ Δ} (h : Subst.Ok Γ θ) :
    Subst.Ok Γ θ.homeless :=
  ⟨h.ty, h.wit⟩

theorem _root_.V12M.Subst.coh_homeless {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {θ : Subst σ Δ}
    (h : Subst.Coh ι Γ θ) : Subst.Coh ι Γ θ.homeless :=
  { ty := fun v T hv p hp => by rw [Subst.at_homeless]; exact h.ty v T hv p hp
    wit := h.wit, opened := h.opened, openedTo := h.openedTo
    openedT := fun y X z h₁ h₂ h₃ => by
      rw [Subst.at_homeless] at h₃ ⊢
      exact h.openedT y X z h₁ h₂ h₃
    openedToT := fun y X z h₁ h₂ h₃ => by
      rw [Subst.at_homeless] at h₃
      exact h.openedToT y X z h₁ h₂ h₃
    home := fun _ => by
      rcases Γ with ⟨_, _, _, _, _ | G, _⟩
      · trivial
      · exact Subst.homesFitC_absent G _ }

/-- Substitutions into a context with no home agree on homes, trivially. -/
theorem _root_.V12M.Subst.simHomes_of_target_none {Γ Δ : Ctx} {θ θ' : Subst σ Δ}
    (h : Δ.home = none) : Subst.SimHomes Γ θ θ' := by
  intro hU
  rcases Γ with ⟨_, _, _, _, _ | G, _⟩
  · trivial
  · change Subst.SimHomesC G (θ.home hU) (θ'.home hU)
    generalize θ.home hU = a
    generalize θ'.home hU = b
    revert a b
    rw [h]
    intro a b
    rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial

/-! ## The item map -/

/-- The item map of abstracting the root `n`: its items `u.box` go to the slot's components, the
    other items stay. -/
def obAbsF (n : ℕ) (v : VarSymb) : VarSymb :=
  match v with
  | .step u s => if u.rt = .free n then itemAt (.bnd 0) u else .step u s
  | .root _ => v

theorem obAbsF_new {n : ℕ} {u : VarSymb} (h : u.rt = .free n) (s : Step) :
    obAbsF n (.step u s) = itemAt (.bnd 0) u := if_pos h

theorem obAbsF_old {n : ℕ} {u : VarSymb} (h : ¬ u.rt = .free n) (s : Step) :
    obAbsF n (.step u s) = .step u s := if_neg h

/-- The abstracted context: the older roots' `□` view and the slot. -/
abbrev obAbsCtx (A : VarType) (Γ : Ctx) : Ctx := Γ.boxIn.insert (.bnd 0) A.bc

theorem obAbsCtx_slots (A : VarType) (Γ : Ctx) [Γ.Flat] : (obAbsCtx A Γ).SlotsFrom 1 :=
  (Ctx.NoSlots.slots (Γ := Γ.boxIn)).insert A.bc

/-- Weakening the abstracted context into the new root's context. -/
theorem obAbsCtx_le (A : VarType) {Γ : Ctx} {n : ℕ} (hn : Γ.RootFresh (.free n)) :
    (obAbsCtx A Γ).Le ((Γ.insert (.free n) A).boxIn.insert (.bnd 0) A.bc) :=
  ((Ctx.le_insert hn.rf A).boxIn).insert (.bnd 0) A.bc

/-- ⭐The item map types the new root's `□` view in the abstracted context. -/
theorem itemOk_obAbsF [ModalSys.FourFalse] (A : VarType) (Γ : Ctx) [hf : Γ.Flat] (n : ℕ) :
    ItemOk (Γ.insert (.free n) A).boxIn (obAbsCtx A Γ) (obAbsF n) := by
  intro v T _ hv
  obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
  have hfi : (Γ.insert (.free n) A).Flat := inferInstance
  by_cases hrt : u.rt = .free n
  · rw [obAbsF_new hrt]
    exact ref_itemC hfi hu (by rw [hrt]; exact Ctx.ref_insert_root _ _ _)
      (Ctx.ref_insert_root _ _ _)
  · rw [obAbsF_old hrt]
    obtain ⟨_, r, hr⟩ := reach_ppathC hfi hu
    rw [Ctx.ref_insert_ne _ (fun h => by
      change u.rt = _ at h
      rw [hr] at h
      cases h)]
    rw [Ctx.ref_insert_ne A hrt] at hu
    exact Ctx.ref_boxIn_of ModalSys.FourFalse.keepOnly hu

/-! ## The abstraction, with witness entries -/

theorem ok_obItemSW [ModalSys.FourFalse] (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ) :
    Subst.Ok (Γ.insert (.free n) A).boxIn ((itemSW σ (obAbsCtx A Γ) (obAbsF n) n).homeless) := by
  refine ⟨fun v T hl hT => ?_, fun hO y X hy => ?_⟩
  · obtain ⟨u, s, rfl, -, -⟩ := boxIn_item hT
    have hs : s.isStruct = false := hl
    change (if s.isStruct then SubE.hide else .ren (obAbsF n (.step u s))).OkRef T
    rw [if_neg (by simp [hs])]
    exact itemOk_obAbsF A Γ n _ T hl hT
  · change (if y.rt = .free n then WitE.absent else .ren y).OkW X
    split_ifs with hrt
    · trivial
    · obtain ⟨hO', hk, hr⟩ := Ctx.boxIn_wit.mp hy
      rw [Ctx.ref_insert_ne A hrt] at hr
      exact (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ.boxIn)).rf _).wit _ _
        (Ctx.boxIn_wit.mpr ⟨hO', hk, hr⟩)

theorem coh_obItemSW [ModalSys.FourFalse] (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ) :
    Subst.Coh (itemIdx (obAbsF n)) (Γ.insert (.free n) A).boxIn
      ((itemSW σ (obAbsCtx A Γ) (obAbsF n) n).homeless) := by
  refine Subst.coh_of (ok_obItemSW A Γ n) (hhome := fun _ => by
    change Subst.HomesFitC (Γ.insert (.free n) A) _ (SubstStack.absent σ _)
    exact Subst.homesFitC_absent _ _) ?_ ?_
    (fun _ y X _ _ hyd _ => ?_)
    (fun _ y X _ _ hyd _ _ => ?_) (fun y X _ _ hyd _ => ?_) (fun y X _ _ hyd _ => ?_)
  · intro v T hv hT p _
    obtain ⟨u, s, rfl, hu, -⟩ := boxIn_item hT
    have hs : s.isStruct = false := hv
    change (if s.isStruct then SubE.hide else .ren (obAbsF n (.step u s))).idxAlong p = _
    rw [if_neg (by simp [hs]), itemIdx_item (obAbsF n) hu hs p]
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
        change (VarSymb.step y .dia).ext k = itemIdx (obAbsF n) ((VarSymb.step y .dia).ext k)
        rw [itemIdx_item (obAbsF n) hyp (s := .dia) rfl k, obAbsF_old hrt]
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_dia_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd
  · rw [boxIn_at_none] at hyd
    cases hyd

/-- ⭐**The abstraction of a formula of the new root's `□` view, with witnesses**, without 4. -/
noncomputable def obabsW [ModalSys.FourFalse] (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ)
    (ψ : WFF σ (Γ.insert (.free n) A).boxIn 0) : WFF σ (obAbsCtx A Γ) 1 :=
  WFF.subst (itemIdx (obAbsF n)) ((itemSW σ (obAbsCtx A Γ) (obAbsF n) n).homeless)
    (ok_obItemSW A Γ n) (coh_obItemSW A Γ n) Ctx.NoSlots.slots (obAbsCtx_slots A Γ) ψ

/-- The abstraction stays as local as the formula. -/
theorem upReach_obabsW [ModalSys.FourFalse] (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ)
    (ψ : WFF σ (Γ.insert (.free n) A).boxIn 0) : (obabsW A Γ n ψ).upReach ≤ ψ.upReach :=
  WFF.upReach_subst _ _ _ _ _ ψ

/-! ## The tuple, read over a flat context -/

/-- Projecting the tuple entry along an encoded path from the slot reaches the tuple of the
    component (B's `at_single_tupB`, over a flat context). -/
theorem at_single_tupC [ModalSys.FourFalse] (b : Bool) (hb : ModalSys.T = b) {A : VarType}
    {Γ : Ctx} [Γ.Flat] {n : ℕ} :
    ∀ {u : VarSymb} {U : VarType} (hu : (Γ.insert (.free n) A).ref u = some U),
      u.rt = .free n →
      (Subst.single (σ := σ) (Δ := (Γ.insert (.free n) A).boxIn) (.bnd 0)
        (.tm (tupB (.root (.free n)) A b hb (Ctx.ref_insert_root Γ (.free n) A)))).at
          ((VarSymb.root (.bnd 0)).ext (encPath u.path)) = .tm (tupB u U b hb hu)
  | .root r, U, hu, hrt => by
      change VarSymb.rt (.root r) = _ at hrt
      subst hrt
      rw [Ctx.ref_insert_root] at hu
      cases hu
      change Subst.single (.bnd 0) _ (.root (.bnd 0)) = _
      slot_rfl
  | .step u s, U, hu, hrt => by
      have hproj : s.isStruct = true :=
        (reach_ppathC (inferInstance : (Γ.insert (.free n) A).Flat) hu).1 s
          (by simp [VarSymb.path])
      have hu' := hu
      simp only [Ctx.ref, if_pos hproj] at hu'
      cases hU : (Γ.insert (.free n) A).ref u with
      | none => rw [hU] at hu'; cases hu'
      | some U' =>
          rw [hU] at hu'
          have ih := at_single_tupC b hb hU hrt
          change (Subst.single (.bnd 0) _).at
            ((VarSymb.root (.bnd 0)).ext (encPath (u.path ++ [s]))) = _
          rw [show encPath (u.path ++ [s]) = encPath u.path ++ [encStep s] from
            List.map_append, VarSymb.ext_step, Subst.at_proj _ _ (encStep_proj hproj), ih]
          cases s with
          | fst =>
              rw [encStep_fst]
              cases U' with
              | VTypeProd X Y => cases hu'; rfl
              | _ => cases hu'
          | snd =>
              rw [encStep_snd]
              cases U' with
              | VTypeProd X Y => cases hu'; rfl
              | _ => cases hu'
          | here =>
              cases U' with
              | VTypeBox X =>
                  obtain ⟨hT, rfl⟩ := VarType.step_here hu'
                  obtain rfl : b = true := hb.symm.trans hT
                  rw [encStep_here hT]
                  rfl
              | _ => cases hu'
          | _ => first | exact absurd hproj (by decide) | cases hproj

/-- The tuple entry read at an item's image is the item (B's `at_single_item`, over a flat
    context). -/
theorem at_single_itemC [ModalSys.FourFalse] (b : Bool) (hb : ModalSys.T = b) {A : VarType}
    {Γ : Ctx} [Γ.Flat] {n : ℕ} {u : VarSymb} {T : VarType}
    (hu : (Γ.insert (.free n) A).ref u = some (.VTypeBox T)) (hrt : u.rt = .free n) :
    (Subst.single (σ := σ) (Δ := (Γ.insert (.free n) A).boxIn) (.bnd 0)
      (.tm (tupB (.root (.free n)) A b hb (Ctx.ref_insert_root Γ (.free n) A)))).at
        (itemAt (.bnd 0) u) =
      .tm (Term.eta (.step u .box) T (Ctx.ref_boxIn_of ModalSys.FourFalse.keepOnly hu)) := by
  have ih := at_single_tupC (σ := σ) b hb hu hrt
  rw [itemAt, VarSymb.ext_append]
  cases b with
  | true =>
      rw [show itemTail = [Step.fst] by simp [itemTail, hb]]
      change (Subst.single _ _).at (.step ((VarSymb.root (.bnd 0)).ext (encPath u.path)) .fst) = _
      rw [Subst.at_proj _ _ rfl, ih]
      rfl
  | false =>
      rw [show itemTail = [] by simp [itemTail, hb]]
      exact ih

/-! ## Instantiating it back -/

/-- ⭐A formula of the new root's view, abstracted and instantiated at the tuple of its items, is
    the formula read at the absence of the root's witnesses. -/
theorem instantiate_tup_obabsW [ModalSys.FourFalse] (A : VarType) (Γ : Ctx) [Γ.Flat] (n : ℕ)
    (hn : Γ.RootFresh (.free n)) (ψ : WFF σ (Γ.insert (.free n) A).boxIn 0) :
    WFF.instantiate Ctx.NoSlots.slots (tup (.root (.free n)) A (Ctx.ref_insert_root Γ (.free n) A))
      (WFF.mono (obAbsCtx_le A hn) (obabsW A Γ n ψ)) =
      WFF.subst id (absR σ _ n).homeless (Subst.ok_homeless (ok_absR A Γ n))
        (Subst.coh_homeless (coh_absR A Γ n)) Ctx.NoSlots.slots Ctx.NoSlots.slots ψ := by
  have hs : ((Γ.insert (.free n) A).boxIn.insert (.bnd 0) A.bc).SlotsFrom 1 :=
    (Ctx.NoSlots.slots (Γ := (Γ.insert (.free n) A).boxIn)).insert A.bc
  unfold WFF.instantiate WFF.substRoot obabsW
  rw [WFF.subst_mono (obAbsCtx_le A hn) _ _ _ (obAbsCtx_slots A Γ) hs]
  refine WFF.subst_comp _ _ (absR σ _ n).homeless _ _ _ _ (Subst.ok_homeless (ok_absR A Γ n))
    (Subst.coh_homeless (coh_absR A Γ n)) _ _ _ ?_ ψ
    (Subst.SimHomes.of_eq fun hU => by
      unfold Subst.homeless Subst.comp
      dsimp only
      exact (Subst.compStack_absent_left _ _).symm)
  refine Subst.sim_of ?_ fun _ y X _ => ?_
  rotate_left
  · change WitE.Sim X (if y.rt = .free n then .absent else .ren y)
      ((if y.rt = .free n then WitE.absent else .ren y).comp _ _ _)
    split_ifs
    · exact .refl _
    · exact .refl _
  intro v T hl hv
  obtain ⟨u, rfl, hu⟩ := boxIn_itemC hv
  rw [Subst.comp_apply, show ((itemSW σ (obAbsCtx A Γ) (obAbsF n) n).homeless).ty (.step u .box) =
    .ren (obAbsF n (.step u .box)) from rfl]
  change SubE.Sim T (.ren (.step u .box)) _
  by_cases hrt : u.rt = .free n
  · rw [obAbsF_new hrt]
    change SubE.Sim T _ ((Subst.single (.bnd 0) _).at (itemAt (.bnd 0) u))
    rw [at_single_itemC ModalSys.T rfl hu hrt]
    exact .ren_eta _ _
  · rw [obAbsF_old hrt]
    change SubE.Sim T _ ((Subst.single (.bnd 0) _).at (.step u .box))
    rw [Subst.single_at_ne (by
      change u.rt ≠ _
      obtain ⟨_, r, hr⟩ := reach_ppathC (inferInstance : (Γ.insert (.free n) A).Flat) hu
      rw [hr]
      exact fun h => by cases h)]
    exact .refl _

/-- ⭐**For a case split over the root's witnesses, abstracting and instantiating gives the
    formula back.** -/
theorem instantiate_tup_obabsW_split [ModalSys.FourFalse] (A : VarType) (Γ : Ctx) [Γ.Flat]
    [Γ.Presented] (n : ℕ) (hn : Γ.RootFresh (.free n))
    (ψ : WFF σ (Γ.insert (.free n) A).boxIn 0) (hψ : ψ.upReach = 0) :
    letI : (Γ.insert (.free n) A).Presented := Ctx.Presented.insertFree inferInstance n hn A
    WFF.instantiate Ctx.NoSlots.slots (tup (.root (.free n)) A (Ctx.ref_insert_root Γ (.free n) A))
      (WFF.mono (obAbsCtx_le A hn) (obabsW A Γ n (WFF.split _ (rWits n A) (rWits_ok A) ψ))) =
      WFF.split _ (rWits n A) (rWits_ok A) ψ := by
  letI : (Γ.insert (.free n) A).Presented := Ctx.Presented.insertFree inferInstance n hn A
  have hX : (WFF.split _ (rWits n A) (rWits_ok A) ψ).upReach = 0 :=
    Nat.le_zero.mp ((WFF.upReach_split _ _ _ ψ).trans hψ.le)
  rw [instantiate_tup_obabsW A Γ n hn,
    WFF.subst_congrK (absR σ _ n).homeless (absR σ _ n) (Subst.ok_homeless (ok_absR A Γ n))
      (ok_absR A Γ n) (Subst.coh_homeless (coh_absR A Γ n)) (coh_absR A Γ n) _ _
      (Subst.sim_of (fun _ _ _ _ => .refl _) (fun _ _ _ _ => .refl _)) 0 _ hX.le
      (fun _ => by split <;> trivial)]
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

end OBArrow

end V12M
