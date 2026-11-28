import QML.QML_v12m_OGCompleteness
import QML.QML_v12m_BFlat
import QML.QML_v12m_OpenT
import QML.QML_v12m_GPair
import QML.QML_v12m_BCompactness

/-!
# QML v12m — the `◇⁰` model on the growing tree: flattening presented contexts

Under T and 4 with `Opt` a presentation is built from roots, `□` views and identity openings (a
`◇_x` view is the `□` view with `x.keep`'s identity view opened, `Ctx.le_diaIn_optInT`); docs
§12.56, step 5b.

* `Pair.optInT`, `Chain.optInT`: a pair, a chain, pushed under an identity view (M2's
  `Subst.optInT`; `sim_optInT_comp`, `sim_optInT_of`); `chainOptInTs` under several, an image
  already opened dropped (`optInT_of_decl`).
* ⭐`pairAtRoot`: an identity content renamed to a fresh root, under `□` (`VarSymb.rePre`), sound
  there since a `□` view declares no identity reading; `renChain`: a flat world's openings
  renamed, outermost first (`hasLvl_optInTs`, `hpre_optInTs`).
* ⭐`ognf`: every well-formed presentation is a core declaring no identity reading at its top,
  with identity openings after it, and the core flattens into a world language (`boxChain`: the
  core's chain pushed under its openings, the images renamed, the tree's child edge).
* ⭐`completenessOG_presented`, `provable_iff_validOG_presented`: route 2 down the openings
  (`complete_optInT`), then the core's flattening into `completenessOG`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## Pushing a pair under an identity view -/

/-- A substitution similar to the identity stays so under an identity view. -/
theorem sim_optInT_of {Γ : Ctx} {θ : Subst σ Γ} {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X) (hw : (θ.at y).idxAlong [] = y)
    (hwΓ : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → False)
    (h : Subst.Sim Γ θ (Subst.idS σ Γ)) :
    Subst.Sim (Γ.optInT y) (θ.optInT y y) (Subst.idS σ (Γ.optInT y)) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  refine Subst.sim_of (hwit := fun hO' y' X' hy' => (hwΓ hO' y' X' hy').elim) ?_
  intro v U hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    rw [Ctx.optInT_content hy] at hv
    cases hv
    rw [Subst.optInT_content]
    have hs := SubE.Sim.atBody hT hO (h y _ hr) hw
    rw [Subst.at_idS] at hs
    exact hs
  · rw [Ctx.optInT_ne hc] at hv
    rw [Subst.optInT_ne θ y hc]
    have hs := h v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ hlp, Subst.at_idS] at hs
    exact hs.mono _

variable {Γ Δ : Ctx}

/-- ⭐**A pair pushed under an identity view**: the opened address goes to its image. -/
def _root_.V12M.BArrow.Pair.optInT (P : Pair σ Γ Δ) {y : VarSymb} {X : VarType}
    (hy : Γ.witT y = some X)
    (hwΓ : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → False) :
    Pair σ (Γ.optInT y) (Δ.optInT (P.ι y)) where
  ι := P.ι
  ι' := P.ι'
  ι₃ := P.ι₃
  θ := P.θ.optInT y (P.ι y)
  θ' := P.θ'.optInT (P.ι y) y
  θ₃ := P.θ₃.optInT y y
  hθ := Subst.ok_optInT P.hθ hy (P.hw (Ctx.witT_spec hy).2.2)
  hc := Subst.coh_optInT P.hθ P.hc hy
  hθ' := Subst.ok_optInT P.hθ'
    (Ctx.witT_of (Ctx.witT_spec hy).1 (Ctx.witT_spec hy).2.1
      (P.witness (Ctx.witT_spec hy).2.2).choose_spec) (P.hw' (Ctx.witT_spec hy).2.2)
  hc' := by
    have h := Subst.coh_optInT P.hθ' P.hc'
      (Ctx.witT_of (Ctx.witT_spec hy).1 (Ctx.witT_spec hy).2.1
        (P.witness (Ctx.witT_spec hy).2.2).choose_spec)
    rwa [P.idx_dia (Ctx.witT_spec hy).2.2] at h
  hθ₃ := Subst.ok_optInT P.hθ₃ hy (P.hw₃ (Ctx.witT_spec hy).2.2)
  hc₃ := by
    have h := Subst.coh_optInT P.hθ₃ P.hc₃ hy
    rwa [P.idx_id (Ctx.witT_spec hy).2.2] at h
  sim := by
    have hr := (Ctx.witT_spec hy).2.2
    have hx₁ := Ctx.witT_of (Ctx.witT_spec hy).1 (Ctx.witT_spec hy).2.1
      (P.witness hr).choose_spec
    have key : ∀ (w : VarSymb) (_ : P.ι' (P.ι y) = w)
        (hθw : Subst.Ok (Δ.optInT (P.ι y)) (P.θ'.optInT (P.ι y) w))
        (hcw : Subst.Coh P.ι' (Δ.optInT (P.ι y)) (P.θ'.optInT (P.ι y) w)),
        Subst.Sim (Γ.optInT y) (P.θ₃.optInT y w)
          ((P.θ.optInT y (P.ι y)).comp (P.θ'.optInT (P.ι y) w) hθw hcw) := by
      intro w hw hθw hcw
      subst hw
      exact Subst.sim_optInT_comp P.hθ P.hc P.hθ' P.hc' P.sim hy hx₁
        (P.hc' (P.ι y) _ (P.witness hr).choose_spec [] (by up_free))
        (by rw [P.hw₃ hr, P.idx_dia hr])
    exact key y (P.idx_dia hr) _ _
  simId := sim_optInT_of hy (P.hw₃ (Ctx.witT_spec hy).2.2) hwΓ P.simId
  simH := fun hU => absurd (Ctx.witT_spec hy).1 (by rw [ModalSys.noT_of_upOn hU]; decide)
  simIdH := fun hU => absurd (Ctx.witT_spec hy).1 (by rw [ModalSys.noT_of_upOn hU]; decide)

/-- ⭐A chain pushed under an identity view: the opened address travels along the links. -/
noncomputable def _root_.V12M.BArrow.Chain.optInT [ModalSys.NoArrowWit] :
    {Γ Δ : Ctx} → (C : Chain σ Γ Δ) → {y : VarSymb} →
    {X : VarType} → Γ.witT y = some X → Chain σ (Γ.optInT y) (Δ.optInT (C.diaIdx y))
  | _, _, .nil hΓ, _, _, _ =>
      letI := hΓ
      .nil inferInstance
  | _, _, .cons hΓ P C, _, _, hy =>
      letI := hΓ
      .cons inferInstance (P.optInT hy (Ctx.Presented.noWit _))
        (C.optInT (Ctx.witT_of (Ctx.witT_spec hy).1 (Ctx.witT_spec hy).2.1
          (P.witness (Ctx.witT_spec hy).2.2).choose_spec))

/-! ## An identity content renamed to a root, under `□` -/

end GArrow

namespace VarSymb

/-- Replace the prefix `a` of an address by `b`. -/
def rePre (a b : VarSymb) : VarSymb → VarSymb
  | .root r => if VarSymb.root r = a then b else .root r
  | .step u s => if VarSymb.step u s = a then b else .step (rePre a b u) s

/-- `a` is a prefix of the address. -/
def HasPre (a : VarSymb) : VarSymb → Prop
  | .root r => VarSymb.root r = a
  | .step u s => VarSymb.step u s = a ∨ HasPre a u

/-- The address has a level step `□` or `keep`. -/
def hasLvl : VarSymb → Bool
  | .root _ => false
  | .step u s => (s == .box || s == .keep) || hasLvl u

theorem rePre_self (a b : VarSymb) : rePre a b a = b := by
  cases a <;> simp [rePre]

theorem rePre_step_ne {a b u : VarSymb} {s : Step} (h : VarSymb.step u s ≠ a) :
    rePre a b (.step u s) = .step (rePre a b u) s := if_neg h

theorem rePre_of_not {a b : VarSymb} : ∀ {w : VarSymb}, ¬ HasPre a w → rePre a b w = w
  | .root _, h => if_neg h
  | .step u s, h => by
      rw [rePre_step_ne (fun he => h (Or.inl he)), rePre_of_not (fun hu => h (Or.inr hu))]

theorem hasLvl_ne {a w : VarSymb} (ha : a.hasLvl = false) (hw : w.hasLvl = true) : w ≠ a :=
  fun he => by rw [he] at hw; rw [ha] at hw; cases hw

/-- ⭐Past a level step the renaming of a level-free prefix commutes with extension. -/
theorem rePre_ext {a b : VarSymb} (ha : a.hasLvl = false) :
    ∀ (w : VarSymb) (p : List Step), w.hasLvl = true → rePre a b (w.ext p) = (rePre a b w).ext p
  | _, [], _ => rfl
  | w, s :: p, hw => by
      change rePre a b ((VarSymb.step w s).ext p) = ((rePre a b w).step s).ext p
      rw [rePre_ext ha (.step w s) p (by simp [hasLvl, hw]),
        rePre_step_ne (hasLvl_ne ha (by simp [hasLvl, hw]))]

theorem hasPre_root {c : Root} : ∀ {w : VarSymb}, HasPre (.root c) w → w.rt = c
  | .root _, h => by cases h; rfl
  | .step u _, h => h.elim (fun he => by cases he) (fun hu => (hasPre_root (w := u) hu :))

/-- Renaming `a` to a root `c` and back: the identity off `c`. -/
theorem rePre_back {y : VarSymb} {c : Root} (hy : y.rt ≠ c) :
    ∀ {v : VarSymb}, v.rt ≠ c →
      rePre (.root c) (.step y .at) (rePre (.step y .at) (.root c) v) = v
  | .root r, hv => by
      rw [rePre_of_not (b := .root c) (fun h => by cases h)]
      exact if_neg (fun he => hv (by cases he; rfl))
  | .step u s, hv => by
      by_cases he : VarSymb.step u s = .step y .at
      · rw [he, rePre_self, rePre_self]
      · rw [rePre_step_ne he, rePre_step_ne (fun h => by cases h), rePre_back hy (v := u) hv]

end VarSymb

namespace GArrow

open BArrow

variable {σ : Signature}

section AtRoot

variable {B : Ctx} {y : VarSymb} {X : VarType} {c : ℕ}

/-- The renaming of `y.at` to the root `c`. -/
abbrev atρ (y : VarSymb) (c : ℕ) : VarSymb → VarSymb :=
  VarSymb.rePre (.step y .at) (.root (.free c))

/-- … and back. -/
abbrev atρ' (y : VarSymb) (c : ℕ) : VarSymb → VarSymb :=
  VarSymb.rePre (.root (.free c)) (.step y .at)

/-- The item maps of the two directions. -/
def atItem (f : VarSymb → VarSymb) : VarSymb → VarSymb
  | .step u s => .step (f u) s
  | v => v

theorem atRoot_ref (hy : B.witT y = some X) (hc : B.RootFresh (.free c))
    (hpre : ∀ w, VarSymb.HasPre (.step y .at) w → B w = none) :
    ∀ (u : VarSymb) {T : VarType}, (B.optInT y).ref u = some T →
      (B.insert (.free c) X).ref (VarSymb.rePre (.step y .at) (.root (.free c)) u) = some T
  | .root r, T, h => by
      have h₁ : B (.root r) = some T := by
        rw [Ctx.ref_nonproj _ rfl, Ctx.optInT_ne (fun he => by cases he)] at h
        exact h
      have hr : r ≠ .free c := fun he => by subst he; rw [hc.ty _ rfl] at h₁; cases h₁
      rw [VarSymb.rePre_of_not (fun he => by cases he), Ctx.ref_nonproj _ rfl,
        Ctx.insert_ne_of_fresh (fun he => hr (by cases he; rfl)) (hc.ty _ rfl)]
      exact h₁
  | .step u s, T, h => by
      by_cases hs : s.isStruct = true
      · have hne : VarSymb.step u s ≠ .step y .at := fun he => by cases he; cases hs
        rw [VarSymb.rePre_step_ne hne, Ctx.ref_step_proj _ _ hs]
        rw [Ctx.ref_step_proj _ _ hs] at h
        obtain ⟨U, hU, hUT⟩ := Option.bind_eq_some_iff.mp h
        rw [atRoot_ref hy hc hpre u hU]
        exact hUT
      · by_cases he : VarSymb.step u s = .step y .at
        · rw [he, VarSymb.rePre_self, ref_insert_root]
          rw [he, Ctx.ref_step_nonproj _ _ (by decide), Ctx.optInT_content hy] at h
          exact h
        · rw [Ctx.ref_step_nonproj _ _ hs, Ctx.optInT_ne he] at h
          have hp : ¬ VarSymb.HasPre (.step y .at) u := fun hp =>
            by rw [hpre (.step u s) (Or.inr hp)] at h; cases h
          rw [VarSymb.rePre_step_ne he, VarSymb.rePre_of_not hp, Ctx.ref_step_nonproj _ _ hs,
            Ctx.insert_ne_of_fresh (fun he' => by cases he') (hc.ty _ rfl)]
          exact h

theorem atRoot_ref' (hy : B.witT y = some X) (hc : B.RootFresh (.free c))
    (hpre : ∀ w, VarSymb.HasPre (.step y .at) w → B w = none) :
    ∀ (u : VarSymb) {T : VarType}, (B.insert (.free c) X).ref u = some T →
      (B.optInT y).ref (VarSymb.rePre (.root (.free c)) (.step y .at) u) = some T
  | .root r, T, h => by
      by_cases hr : r = .free c
      · subst hr
        rw [ref_insert_root] at h
        cases h
        rw [VarSymb.rePre_self, Ctx.ref_step_nonproj _ _ (by decide), Ctx.optInT_content hy]
      · rw [Ctx.ref_nonproj _ rfl, Ctx.insert_ne_of_fresh (fun he => hr (by cases he; rfl))
          (hc.ty _ rfl)] at h
        rw [VarSymb.rePre_of_not (fun he => hr (by cases he; rfl)), Ctx.ref_nonproj _ rfl,
          Ctx.optInT_ne (fun he => by cases he)]
        exact h
  | .step u s, T, h => by
      rw [VarSymb.rePre_step_ne (fun he => by cases he)]
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs]
        rw [Ctx.ref_step_proj _ _ hs] at h
        obtain ⟨U, hU, hUT⟩ := Option.bind_eq_some_iff.mp h
        rw [atRoot_ref' hy hc hpre u hU]
        exact hUT
      · rw [Ctx.ref_step_nonproj _ _ hs,
          Ctx.insert_ne_of_fresh (fun he => by cases he) (hc.ty _ rfl)] at h
        have hrt : u.rt ≠ .free c := fun he => by
          rw [hc.ty (.step u s) he] at h; cases h
        have hne : VarSymb.step u s ≠ .step y .at := fun he => by
          rw [hpre (.step u s) (Or.inl he)] at h; cases h
        rw [VarSymb.rePre_of_not (fun hp => hrt (VarSymb.hasPre_root hp)),
          Ctx.ref_step_nonproj _ _ hs, Ctx.optInT_ne hne]
        exact h

/-- An item of a `□` view: an address followed by `□` or `keep`. -/
theorem boxView_item {Γ : Ctx} {v : VarSymb} {T : VarType} (h : Γ.boxIn v = some T) :
    ∃ u s, v = .step u s ∧ (s = .box ∨ s = .keep) := by
  match v with
  | .step u .box => exact ⟨u, .box, rfl, .inl rfl⟩
  | .step u .keep => exact ⟨u, .keep, rfl, .inr rfl⟩
  | .root _ => cases h
  | .step _ .fst => cases h
  | .step _ .snd => cases h
  | .step _ .dia => cases h
  | .step _ .here => cases h
  | .step _ .at => cases h

/-- The item of a `□` view, typed by the address it keeps. -/
theorem boxView_ref {Γ Γ' : Ctx} {f : VarSymb → VarSymb}
    (hf : ∀ u T, Γ.ref u = some T → Γ'.ref (f u) = some T) {v : VarSymb} {T : VarType}
    (h : Γ.boxIn v = some T) : Γ'.boxIn.ref (atItem f v) = some T := by
  match v with
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep h
      rw [Ctx.ref_nonproj _ rfl]
      exact Ctx.boxIn_keep_of' hF (hf u _ hu) hk
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box h
      rw [Ctx.ref_nonproj _ rfl]
      exact Ctx.boxIn_box_of hk (hf u _ hu)
  | .root _ => cases h
  | .step _ .fst => cases h
  | .step _ .snd => cases h
  | .step _ .dia => cases h
  | .step _ .here => cases h
  | .step _ .at => cases h

theorem boxView_noWit [ModalSys.NoArrowWit]
    (Γ : Ctx) : ModalSys.Opt = true → ∀ y X, Γ.boxIn.wit y = some X → False :=
  fun _ y X h => by rw [Ctx.boxIn_noWit] at h; cases h

/-- The renaming of a level-free prefix in a `□` view is coherent with itself as index map. -/
theorem coh_atItem [ModalSys.NoArrowWit] {Γ Γ' : Ctx} {a b : VarSymb} (ha : a.hasLvl = false)
    (hf : ItemOk Γ.boxIn Γ'.boxIn (atItem (VarSymb.rePre a b)))
    (hhome : Subst.HomesFit Γ.boxIn (itemS σ Γ'.boxIn (atItem (VarSymb.rePre a b))) := by
      homes_fit) :
    Subst.Coh (VarSymb.rePre a b) Γ.boxIn (itemS σ Γ'.boxIn (atItem (VarSymb.rePre a b))) := by
  refine Subst.coh_of (ok_itemS hf (fun v T _ hv => (boxView_item hv).imp fun u h =>
      h.imp fun s h => h.1) (boxView_noWit Γ)) (hhome := hhome) ?_
    (fun hO y X h => (boxView_noWit Γ hO y X h).elim)
    (fun hO y X _ h => (boxView_noWit Γ hO y X h).elim)
    (fun hO y X _ h => (boxView_noWit Γ hO y X h).elim)
    (fun y X _ _ h => (Ctx.noTopAt_boxIn _ y X h).elim)
    (fun y X _ _ h => (Ctx.noTopAt_boxIn _ y X h).elim)
  intro v T _ hv p _
  obtain ⟨u, s, rfl, hs⟩ := boxView_item hv
  have hs' : s.isStruct = false := by rcases hs with rfl | rfl <;> rfl
  change (if s.isStruct then SubE.hide else .ren (atItem (VarSymb.rePre a b) (.step u s))).idxAlong
    p = _
  rw [if_neg (by simp [hs'])]
  change (VarSymb.step (VarSymb.rePre a b u) s).ext p = _
  rw [VarSymb.rePre_ext ha (.step u s) p (by rcases hs with rfl | rfl <;> simp [VarSymb.hasLvl]),
    VarSymb.rePre_step_ne (fun he => by rcases hs with rfl | rfl <;> rw [← he] at ha <;>
      simp [VarSymb.hasLvl] at ha)]

/-- A reachable address of the opened context is not at the fresh root. -/
theorem optInT_rt_ne (hy : B.witT y = some X) (hc : B.RootFresh (.free c)) {u : VarSymb}
    {T : VarType} (hu : (B.optInT y).ref u = some T) : u.rt ≠ .free c := fun he => by
  have hyc : y.rt ≠ .free c := fun he' => by
    have h := (Ctx.witT_spec hy).2.2
    rw [Ctx.ref_none_of_rootFresh hc.ty y he'] at h
    cases h
  rw [Ctx.ref_none_of_rootFresh (Γ := B.optInT y) (r := .free c) (fun v hv => by
    by_cases hva : v = .step y .at
    · subst hva; exact absurd hv hyc
    · rw [Ctx.optInT_ne hva]; exact hc.ty v hv) u he] at hu
  cases hu

variable (σ) in
/-- ⭐**An identity content renamed to a fresh root, under `□`**: `(B.optInT y).boxIn` and
    `(B.insert c X).boxIn` by the renamings `y.at ↦ c`, `c ↦ y.at` of their items.  A `□` view
    declares no identity reading, so nothing ties the renamed items to `y`. -/
noncomputable def pairAtRoot [ModalSys.NoArrowWit]
    (hy : B.witT y = some X) (hc : B.RootFresh (.free c))
    (hpre : ∀ w, VarSymb.HasPre (.step y .at) w → B w = none)
    (hk : (VarSymb.step y .at).hasLvl = false) :
    Pair σ (B.optInT y).boxIn (B.insert (.free c) X).boxIn where
  ι := VarSymb.rePre (.step y .at) (.root (.free c))
  ι' := VarSymb.rePre (.root (.free c)) (.step y .at)
  ι₃ := id
  θ := itemS σ _ (atItem (VarSymb.rePre (.step y .at) (.root (.free c))))
  θ' := itemS σ _ (atItem (VarSymb.rePre (.root (.free c)) (.step y .at)))
  θ₃ := Subst.idS σ _
  hθ := ok_itemS (fun _ _ _ hv => boxView_ref (atRoot_ref hy hc hpre) hv)
    (fun v T _ hv => (boxView_item hv).imp fun u h => h.imp fun s h => h.1) (boxView_noWit _)
  hc := coh_atItem hk (fun _ _ _ hv => boxView_ref (atRoot_ref hy hc hpre) hv)
    (fun hU => absurd (Ctx.witT_spec hy).1 (by rw [ModalSys.noT_of_upOn hU]; decide))
  hθ' := ok_itemS (fun _ _ _ hv => boxView_ref (atRoot_ref' hy hc hpre) hv)
    (fun v T _ hv => (boxView_item hv).imp fun u h => h.imp fun s h => h.1) (boxView_noWit _)
  hc' := coh_atItem rfl (fun _ _ _ hv => boxView_ref (atRoot_ref' hy hc hpre) hv)
    (fun hU => absurd (Ctx.witT_spec hy).1 (by rw [ModalSys.noT_of_upOn hU]; decide))
  hθ₃ := Subst.ok_idS
  hc₃ := Subst.coh_idS
  sim := by
    refine Subst.sim_of (hwit := fun hO y X h => (boxView_noWit _ hO y X h).elim) ?_
    intro v T hlp hv
    obtain ⟨u, s, rfl, hs⟩ := boxView_item hv
    have hs' : s.isStruct = false := by rcases hs with rfl | rfl <;> rfl
    have hu : ∃ U, (B.optInT y).ref u = some U := by
      rcases hs with rfl | rfl
      · exact ⟨_, (Ctx.boxIn_box hv).2⟩
      · exact ⟨_, (Ctx.boxIn_keep hv).2.1⟩
    obtain ⟨U, hU⟩ := hu
    have hyc : y.rt ≠ .free c := fun he' => by
      have h := (Ctx.witT_spec hy).2.2
      rw [Ctx.ref_none_of_rootFresh hc.ty y he'] at h
      cases h
    change SubE.Sim T (.ren (.step u s)) (SubE.comp _ _ _
      (if s.isStruct then SubE.hide else .ren (atItem (VarSymb.rePre (.step y .at)
        (.root (.free c))) (.step u s))))
    rw [if_neg (by simp [hs'])]
    change SubE.Sim T _ ((itemS σ _ (atItem (VarSymb.rePre (.root (.free c)) (.step y .at)))).at
      (.step (VarSymb.rePre (.step y .at) (.root (.free c)) u) s))
    rw [Subst.at_nonproj _ (show (VarSymb.step _ s).lastProj = false from hs')]
    change SubE.Sim T _ (if s.isStruct then SubE.hide else .ren (atItem (VarSymb.rePre
      (.root (.free c)) (.step y .at)) (.step (VarSymb.rePre (.step y .at) (.root (.free c)) u) s)))
    rw [if_neg (by simp [hs'])]
    change SubE.Sim T (.ren (.step u s)) (.ren (.step (VarSymb.rePre (.root (.free c))
      (.step y .at) (VarSymb.rePre (.step y .at) (.root (.free c)) u)) s))
    rw [VarSymb.rePre_back hyc (optInT_rt_ne hy hc hU)]
    exact .refl _
  simId := ⟨fun _ _ _ => .refl _, fun _ _ _ _ => .refl _⟩
  simH := fun hU => absurd (Ctx.witT_spec hy).1 (by rw [ModalSys.noT_of_upOn hU]; decide)
  simIdH := fun hU => absurd (Ctx.witT_spec hy).1 (by rw [ModalSys.noT_of_upOn hU]; decide)

end AtRoot

/-! ## Chains: appending, and their targets -/

/-- One chain after another. -/
def _root_.V12M.BArrow.Chain.append : {Γ Δ E : Ctx} → Chain σ Γ Δ → Chain σ Δ E → Chain σ Γ E
  | _, _, _, .nil _, D => D
  | _, _, _, .cons hΓ P C, D => .cons hΓ P (C.append D)

theorem tgtNTA_append : ∀ {Γ Δ E : Ctx} (C : Chain σ Γ Δ) (D : Chain σ Δ E),
    (ModalSys.Opt = true → Δ.NoTopAt) → C.TgtNTA → D.TgtNTA → (C.append D).TgtNTA
  | _, _, _, .nil _, _, _, _, hD => hD
  | _, _, _, .cons _ _ (.nil _), _, hΔ, _, hD => ⟨hΔ, hD⟩
  | _, _, _, .cons _ _ (.cons hΓ' P' C'), D, hΔ, hC, hD =>
      ⟨hC.1, tgtNTA_append (.cons hΓ' P' C') D hΔ hC.2 hD⟩

/-- A boxed chain's contexts are `□` views: none declares an identity reading. -/
theorem tgtNTA_box : ∀ {Γ Δ : Ctx} (C : Chain σ Γ Δ), C.box.TgtNTA
  | _, _, .nil _ => fun _ => Ctx.noTopAt_boxIn _
  | _, _, .cons _ _ C => ⟨fun _ => Ctx.noTopAt_boxIn _, tgtNTA_box C⟩

theorem tgtNTA_snoc : ∀ {Γ Δ E : Ctx} (C : Chain σ Γ Δ) (P : Pair σ Δ E) (hE : E.Presented),
    C.TgtNTA → (ModalSys.Opt = true → E.NoTopAt) → (C.snoc P hE).TgtNTA
  | _, _, _, .nil _, _, _, _, hE => ⟨hE, hE⟩
  | _, _, _, .cons _ _ C, P, hE', hC, hE => ⟨hC.1, tgtNTA_snoc C P hE' hC.2 hE⟩

theorem _root_.V12M.Ctx.NoTopAt.insertG {Γ : Ctx} (h : Γ.NoTopAt) (r : Root) (T : VarType) :
    (Γ.insert r T).NoTopAt :=
  fun u U hv => h u U (Ctx.insert_ne_some hv (fun he => by cases he))

theorem tgtNTA_insertRoot (T : VarType) : ∀ {Γ Δ : Ctx} (C : Chain σ Γ Δ) (u v : ℕ)
    (hu : Γ.RootFresh (.free u)) (hv : Δ.RootFresh (.free v))
    (hΓ : ModalSys.Opt = true → Γ.NoTopAt) (hC : C.TgtNTA),
    (C.insertRoot T u v hu hv hΓ hC).TgtNTA
  | _, _, .nil _, _, _, _, _, hΓ, _ =>
      ⟨fun hO => (hΓ hO).insertG _ _, fun hO => (hΓ hO).insertG _ _⟩
  | _, _, .cons _ _ C, _, v, _, hv, _, hC =>
      ⟨fun hO => (hC.1 hO).insertG _ _, tgtNTA_insertRoot T C _ v _ hv hC.1 hC.2⟩

/-! ## Several openings: idempotence, and chains pushed under them -/

/-- An opening already made changes nothing. -/
theorem optInT_of_decl {Γ : Ctx} {y : VarSymb} {X : VarType} (hw : Γ.witT y = some X)
    (hd : Γ (.step y .at) = some X) : Γ.optInT y = Γ := by
  refine Ctx.ext' (funext fun v => ?_) rfl
  change Γ.optInTTy y v = Γ v
  unfold Ctx.optInTTy
  by_cases hv : v = .step y .at
  · rw [if_pos hv, hw, hv, hd]
  · rw [if_neg hv]

/-- An opening of the list is declared, at its type. -/
theorem optInTs_decl {Γ : Ctx} : ∀ {L : List VarSymb}, Γ.OptTEff L → ∀ {y : VarSymb}, y ∈ L →
    ∃ X, (Γ.optInTs L).witT y = some X ∧ Γ.optInTs L (.step y .at) = some X
  | z :: L, ⟨he, X, hX⟩, y, hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨X, (Ctx.le_optInT _ y).witT hX, Ctx.optInT_content hX⟩
      · obtain ⟨Y, hY, hd⟩ := optInTs_decl he hy
        exact ⟨Y, (Ctx.le_optInT _ z).witT hY, Ctx.optInT_ty_le _ z _ hd⟩

/-- The images of the openings, without repetition, and the chain pushed under them. -/
structure OptChain (Γ Δ : Ctx) (L : List VarSymb) where
  L' : List VarSymb
  nodup : L'.Nodup
  eff : Δ.OptTEff L'
  ch : Chain σ (Γ.optInTs L) (Δ.optInTs L')

open Classical in
/-- ⭐**A chain pushed under several identity openings**, an image already opened dropped (the
    opening is idempotent, `optInT_of_decl`). -/
noncomputable def chainOptInTs [ModalSys.NoArrowWit]
    {Γ Δ : Ctx} (C : Chain σ Γ Δ) (hΔ : Δ.Presented) :
    (L : List VarSymb) → Γ.OptTEff L → OptChain (σ := σ) Γ Δ L
  | [], _ => ⟨[], List.nodup_nil, trivial, C⟩
  | y :: L, h =>
      let R := chainOptInTs C hΔ L h.1
      have hX := h.2.choose_spec
      letI : (Γ.optInTs L).Presented := R.ch.srcPresented
      have hw := Ctx.witT_of (Ctx.witT_spec hX).1 (Ctx.witT_spec hX).2.1
        (R.ch.witness (Ctx.witT_spec hX).2.2).choose_spec
      if hm : R.ch.diaIdx y ∈ R.L' then
        ⟨R.L', R.nodup, R.eff, by
          have e : (Δ.optInTs R.L').optInT (R.ch.diaIdx y) = Δ.optInTs R.L' := by
            obtain ⟨Y, hY, hd⟩ := optInTs_decl R.eff hm
            exact optInT_of_decl hY hd
          exact e ▸ R.ch.optInT hX⟩
      else
        ⟨R.ch.diaIdx y :: R.L', List.nodup_cons.mpr ⟨hm, R.nodup⟩, ⟨R.eff, _, hw⟩,
          R.ch.optInT hX⟩

/-! ## Flat worlds with openings -/

/-- A reachable address with the prefix `y.at` has a declared one. -/
theorem decl_of_hasPre {Γ : Ctx} {y : VarSymb} :
    ∀ {w : VarSymb} {T : VarType}, Γ.ref w = some T → VarSymb.HasPre (.step y .at) w →
      ∃ w₀ U, VarSymb.HasPre (.step y .at) w₀ ∧ Γ w₀ = some U
  | .root _, _, _, h => by cases h
  | .step u s, T, hw, hp => by
      by_cases hs : s.isStruct = true
      · have hne : VarSymb.step u s ≠ .step y .at := fun he => by cases he; cases hs
        rw [Ctx.ref_step_proj _ _ hs] at hw
        obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp hw
        exact decl_of_hasPre hU (hp.resolve_left hne)
      · rw [Ctx.ref_step_nonproj _ _ hs] at hw
        exact ⟨_, T, hp, hw⟩

/-- In a flat world with effective openings every reachable address is level-free. -/
theorem hasLvl_optInTs (l : List Entry) : ∀ (L : List VarSymb), (ctxOfE l).OptTEff L →
    ∀ {w : VarSymb} {T : VarType}, ((ctxOfE l).optInTs L).ref w = some T → w.hasLvl = false
  | [], _, w, T, h => by
      induction w generalizing T with
      | root _ => rfl
      | step u s ih =>
          by_cases hs : s.isStruct = true
          · rw [Ctx.ref_step_proj _ _ hs] at h
            obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp h
            have := ih U hU
            cases s <;> simp_all [VarSymb.hasLvl, Step.isStruct]
          · rw [Ctx.ref_step_nonproj _ _ hs] at h
            obtain ⟨r, hr, -⟩ := ctxOfE_decl h
            cases hr
  | z :: L, he, w, T, h => by
      induction w generalizing T with
      | root _ => rfl
      | step u s ih =>
          by_cases hs : s.isStruct = true
          · rw [Ctx.ref_step_proj _ _ hs] at h
            obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp h
            have := ih U hU
            cases s <;> simp_all [VarSymb.hasLvl, Step.isStruct]
          · rw [Ctx.ref_step_nonproj _ _ hs] at h
            change ((ctxOfE l).optInTs L).optInT z (.step u s) = some T at h
            by_cases hz : VarSymb.step u s = .step z .at
            · cases hz
              have hr := (Ctx.witT_spec he.2.choose_spec).2.2
              simpa [VarSymb.hasLvl] using hasLvl_optInTs l L he.1 hr
            · rw [Ctx.optInT_ne hz] at h
              exact hasLvl_optInTs l L he.1 ((Ctx.ref_nonproj _ (by
                cases s <;> simp_all [VarSymb.lastProj, Step.isStruct])).trans h)

/-- ⭐**With distinct openings nothing is declared under a content not yet opened.** -/
theorem hpre_optInTs (l : List Entry) {y : VarSymb} : ∀ (L : List VarSymb),
    (ctxOfE l).OptTEff L → y ∉ L →
    ∀ w, VarSymb.HasPre (.step y .at) w → ((ctxOfE l).optInTs L) w = none
  | [], _, _, w, hp => by
      change ctxOfE l w = none
      cases hw : ctxOfE l w with
      | none => rfl
      | some T =>
          obtain ⟨r, rfl, -⟩ := ctxOfE_decl hw
          cases hp
  | z :: L, he, hy, w, hp => by
      have hyz : y ≠ z := fun h => hy (h ▸ List.mem_cons_self)
      have hyL : y ∉ L := fun h => hy (List.mem_cons_of_mem _ h)
      change ((ctxOfE l).optInTs L).optInT z w = none
      by_cases hz : w = .step z .at
      · subst hz
        rcases hp with he' | hp
        · exact absurd (by cases he'; rfl) hyz
        · have hr := (Ctx.witT_spec he.2.choose_spec).2.2
          obtain ⟨w₀, U, hp₀, hd⟩ := decl_of_hasPre hr hp
          rw [hpre_optInTs l L he.1 hyL w₀ hp₀] at hd
          cases hd
      · rw [Ctx.optInT_ne hz]
        exact hpre_optInTs l L he.1 hyL w hp

/-- Openings of a presented context are presented. -/
def presentedOptInTs' (Γ : Ctx) [Γ.Presented] : (L : List VarSymb) → (Γ.optInTs L).Presented
  | [] => (inferInstance : Γ.Presented)
  | y :: L =>
      letI := presentedOptInTs' Γ L
      (inferInstance : ((Γ.optInTs L).optInT y).Presented)

/-- The renamings of a flat world's openings, under `□`. -/
structure RenOut (l : List Entry) (L : List VarSymb) where
  l' : List Entry
  ch : Chain σ ((ctxOfE l).optInTs L).boxIn (ctxOfE l').boxIn
  tgt : ch.TgtNTA

/-- ⭐**The openings of a flat world renamed to fresh roots, outermost first, under `□`.** -/
noncomputable def renChain [ModalSys.NoArrowWit] : (l : List Entry) → (L : List VarSymb) → L.Nodup →
    (ctxOfE l).OptTEff L → RenOut (σ := σ) l L
  | l, [], _, _ => ⟨l, .nil (show (ctxOfE l).boxIn.Presented from inferInstance),
      fun _ => Ctx.noTopAt_boxIn _⟩
  | l, y :: L, hnd, h =>
      have hX := h.2.choose_spec
      have hc : ((ctxOfE l).optInTs L).RootFresh (.free l.length) :=
        (ctxOfE_fresh le_rfl).optInTs L
      have heq : ((ctxOfE l).optInTs L).insert (.free l.length) h.2.choose =
          (ctxOfE (.decl h.2.choose :: l)).optInTs L :=
        Ctx.insert_optInTs_comm (ctxOfE_fresh le_rfl) _ h.1
      have hk : (VarSymb.step y .at).hasLvl = false := by
        simpa [VarSymb.hasLvl] using hasLvl_optInTs l L h.1 (Ctx.witT_spec hX).2.2
      let P := pairAtRoot σ hX hc (hpre_optInTs l L h.1 (List.nodup_cons.mp hnd).1) hk
      let R := renChain (.decl h.2.choose :: l) L (List.nodup_cons.mp hnd).2
        (h.1.mono (Ctx.le_insert ((ctxOfE_fresh le_rfl).ty _ rfl) _))
      letI := presentedOptInTs' (ctxOfE l) L
      let P' : Pair σ (((ctxOfE l).optInTs L).optInT y).boxIn
          ((ctxOfE (.decl h.2.choose :: l)).optInTs L).boxIn := (congrArg Ctx.boxIn heq) ▸ P
      let ch : Chain σ (((ctxOfE l).optInTs L).optInT y).boxIn (ctxOfE R.l').boxIn :=
        .cons inferInstance P' R.ch
      ⟨R.l', ch, And.intro (fun _ => Ctx.noTopAt_boxIn _) R.tgt⟩

/-! ## The normal form, level by level -/

/-- Contexts included in each other are equal. -/
theorem ctx_eq_of_le {Γ Δ : Ctx} (h₁ : Γ.Le Δ) (h₂ : Δ.Le Γ) (hh : Γ.home = Δ.home := by rfl)
    (hl : Γ.linked = Δ.linked := by rfl) : Γ = Δ := by
  refine Ctx.ext' (funext fun v => ?_) (funext fun y => ?_) hh hl
  · cases hv : Γ v with
    | none =>
        cases hv' : Δ v with
        | none => rfl
        | some T => rw [h₂ v T hv'] at hv; cases hv
    | some T => exact (h₁ v T hv).symm
  · cases hy : Γ.wit y with
    | none =>
        cases hy' : Δ.wit y with
        | none => rfl
        | some X => rw [h₂.wit y X hy'] at hy; cases hy
    | some X => exact (h₁.wit y X hy).symm

/-- ⭐**A presentation, level by level**: a core declaring no identity reading at its top, with
    identity openings after it, and the core's chain into a world language. -/
structure OGNF (e : CtxExpr) where
  core : CtxExpr
  fresh : core.Fresh
  L : List VarSymb
  eq : e.denote = core.denote.optInTs L
  eff : core.denote.OptTEff L
  nta : core.denote.NoTopAt
  l : List Entry
  ch : Chain σ core.denote (ctxOfE l)
  tgt : ch.TgtNTA

/-- ⭐**A `□` view of a presentation, flattened**: the core's chain pushed under its openings, the
    images renamed to roots under `□`, then the tree's child edge. -/
noncomputable def boxChain [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) {e : CtxExpr} (N : OGNF (σ := σ) e) :
    Σ l : List Entry, {C : Chain σ e.denote.boxIn (ctxOfE l) // C.TgtNTA} :=
  letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
  let R := chainOptInTs N.ch inferInstance N.L N.eff
  let Q := renChain (σ := σ) N.l R.L' R.nodup R.eff
  let G := gpair (σ := σ) hF Q.l' none .VTypeOne (kContent_none _ _)
  let C := (R.ch.box.append Q.ch).snoc G inferInstance
  have hC : C.TgtNTA := tgtNTA_snoc _ G _ (tgtNTA_append _ _ (fun _ => Ctx.noTopAt_boxIn _)
    (tgtNTA_box _) Q.tgt) (fun _ => ctxOfE_noTopAt _)
  ⟨childE Q.l' none .VTypeOne, (congrArg Ctx.boxIn N.eq).symm ▸
    (⟨C, hC⟩ : {C : Chain σ (N.core.denote.optInTs N.L).boxIn (ctxOfE (childE Q.l' none .VTypeOne))
      // C.TgtNTA})⟩

/-- ⭐**Every well-formed presentation has a normal form** (T and 4 with `Opt`). -/
noncomputable def ognf [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (hk : ModalSys.keepOpt = true) :
    (e : CtxExpr) → e.Fresh → e.Views → OGNF (σ := σ) e
  | .empty, _, _ => ⟨.empty, trivial, [], rfl, trivial, (fun _ _ h => by cases h), [],
      .nil ⟨.empty, trivial, rfl⟩, (fun _ _ _ h => by cases h)⟩
  | .insertFree e u T, h, hv =>
      let N := ognf hF hk e h.1 hv
      have hu' : N.core.denote.RootFresh (.free u) := by
        refine ⟨fun v hv' => ?_, fun y hy => ?_⟩
        · cases hd : N.core.denote v with
          | none => rfl
          | some U =>
              have h₁ := Ctx.optInTs_ty_le N.core.denote N.L hd
              rw [← N.eq, h.2.ty v hv'] at h₁
              cases h₁
        · have h₁ := h.2.wit y hy
          rwa [N.eq, Ctx.optInTs_wit] at h₁
      letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
      ⟨.insertFree N.core u T, ⟨N.fresh, hu'⟩, N.L, by
          change e.denote.insert (.free u) T = (N.core.denote.insert (.free u) T).optInTs N.L
          rw [N.eq, Ctx.insert_optInTs_comm hu' T N.eff],
        N.eff.mono (Ctx.le_insert (hu'.ty _ rfl) T), N.nta.insertG _ _, .decl T :: N.l,
        N.ch.insertRoot T u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta) N.tgt,
        tgtNTA_insertRoot T N.ch u N.l.length hu' (ctxOfE_fresh le_rfl) (fun _ => N.nta) N.tgt⟩
  | .boxIn e, h, hv =>
      let B := boxChain hF (ognf hF hk e h hv)
      ⟨.boxIn e, h, [], rfl, trivial, Ctx.noTopAt_boxIn _, B.1, B.2.1, B.2.2⟩
  | .diaIn e x, h, hv =>
      let B := boxChain hF (ognf hF hk e h hv.1)
      have hx := Ctx.boxIn_witT_keep (Γ := e.denote) hk hv.2
      ⟨.boxIn e, h, [.step x .keep], ctx_eq_of_le (Ctx.le_diaIn_optInT hk _ x)
          (Ctx.le_optInT_diaIn hk _ x), ⟨trivial, hx⟩, Ctx.noTopAt_boxIn _, B.1, B.2.1, B.2.2⟩
  | .optIn e .arrow y, h, hv =>
      absurd hv.2 fun ⟨X, hX⟩ => CtxExpr.noWit e h y X hX
  | .optIn e .ident y, h, hv =>
      let N := ognf hF hk e h hv.1
      ⟨N.core, N.fresh, y :: N.L, by
          change e.denote.optInT y = (N.core.denote.optInTs N.L).optInT y
          rw [N.eq],
        ⟨N.eff, hv.2.choose, by rw [← N.eq]; exact hv.2.choose_spec⟩, N.nta, N.l, N.ch, N.tgt⟩
  | .witAt _ _ _, _, hv => absurd hv.2.2 (by rw [hk]; decide)
  | .up _, h, _ => by up_scope h.2

/-! ## Completeness in every presented context -/

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- Completeness at a core: its chain is a translation into a world language. -/
theorem complete_core [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {Γ : Ctx} [Γ.Presented] (hna : Γ.NoTopAt) {l : List Entry}
    (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA) {Δ : List (WFF σ Γ 0)} {φ : WFF σ Γ 0}
    (hval : ValidO Δ φ) : Provable Δ φ := by
  let F := C.toFlat hC
  refine F.prov (completenessOG hF hT hO ?_)
  intro M hM w e _ hΔ
  rw [F.sat]
  exact hval M hM _ (Ctx.Presented.noProjLast _) (fun z _ _ hv => (hna z _ hv).elim)
    fun ψ hψ => (F.sat e ψ).mp (hΔ _ (List.mem_map_of_mem hψ))

/-- Completeness over the openings of a core, by route 2's reduction, one opening at a time. -/
theorem complete_openings [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {Γ : Ctx} [Γ.Presented] (hna : Γ.NoTopAt) {l : List Entry}
    (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA) : ∀ (L : List VarSymb), Γ.OptTEff L →
      ∀ {Δ : List (WFF σ (Γ.optInTs L) 0)} {φ : WFF σ (Γ.optInTs L) 0},
        ValidO Δ φ → Provable Δ φ
  | [], _, _, _, hval => complete_core hF hT hO hna C hC hval
  | y :: L, h, _, _, hval => by
      letI := presentedOptInTs' Γ L
      exact complete_optInT h.2.choose_spec (complete_openings hF hT hO hna C hC L h.1) hval

/-- ⭐**Completeness for T and 4 with `◇⁰` in every presented context** whose views are at
    declared witnesses (D in either strength; strong T and 4 off): a sequent that holds in every
    model, in every environment respecting its identity contents, is provable. -/
theorem completenessOG_presented [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (e : CtxExpr) (he : e.Wf) {Δ : List (WFF σ e.denote 0)}
    {φ : WFF σ e.denote 0} (hval : ValidO Δ φ) : Provable Δ φ := by
  have hk : ModalSys.keepOpt = true := by simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
  let N := ognf (σ := σ) hF hk e he.1 he.2
  letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
  have key : ∀ (Γ : Ctx) (_ : Γ = N.core.denote.optInTs N.L) {Δ : List (WFF σ Γ 0)}
      {φ : WFF σ Γ 0}, ValidO Δ φ → Provable Δ φ := by
    intro Γ hΓ
    subst hΓ
    exact complete_openings hF hT hO N.nta N.ch N.tgt N.L N.eff
  exact key _ N.eq hval

/-- ⭐**Soundness and completeness for T and 4 with `◇⁰` in every presented context** whose
    views are at declared witnesses. -/
theorem provable_iff_validOG_presented [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (e : CtxExpr) (he : e.Wf) {Δ : List (WFF σ e.denote 0)}
    {φ : WFF σ e.denote 0} : Provable Δ φ ↔ ValidO Δ φ :=
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  ⟨fun ⟨p⟩ M hM _ env hnp hop hΔ =>
    Model.soundness p M hM env (Ctx.Presented.tame _) hnp hop hΔ,
    completenessOG_presented hF hT hO e he⟩

/-! ## Model existence, strong completeness, compactness -/

/-- Model existence at a world language: the canonical model over a maximal consistent
    extension satisfies the set at its root. -/
theorem model_existenceOG_ctxOf [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {l₀ : List Entry} {S : Set (WFF σ (ctxOfE l₀) 0)}
    (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  obtain ⟨hSM, hM₀⟩ := complete_spec (setConsistent_iff.mp hS)
  obtain ⟨hle, htruth, hmem₀⟩ := exists_canonOG hF hT hO hM₀
  have hag : Model.Env.Agree hle
      (fun v T hv => ogcanonEnv hT hO hM₀ (groot hF _) 0 v T (hle v T hv))
      (ogcanonEnv hT hO hM₀ (groot hF _) 0) := fun _ _ _ => rfl
  exact ⟨ogmodel hF hT hO hM₀, og_indInv hF hT hO hM₀, groot hF _,
    fun v T hv => ogcanonEnv hT hO hM₀ (groot hF _) 0 v T (hle v T hv),
    fun z _ _ hv => (ctxOfE_noTopAt _ z _ hv).elim,
    fun ψ hψ => (Model.sat_mono hag ψ (fun _ => og_witAgree _ _ _)).mp
      ((htruth _).mpr (hmem₀ ψ (hSM hψ)))⟩

/-- Model existence over the openings of a core: its chain, then route 2 for sets. -/
theorem model_existence_openings [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {Γ : Ctx} [Γ.Presented] (hna : Γ.NoTopAt) {l : List Entry}
    (C : Chain σ Γ (ctxOfE l)) (hC : C.TgtNTA) : ∀ (L : List VarSymb), Γ.OptTEff L →
      ∀ S : Set (WFF σ (Γ.optInTs L) 0), WFF.SetConsistent S → WFF.SetSatisfiableO S
  | [], _, S, hS => by
      let F := C.toFlat hC
      obtain ⟨M, hM, w, env, -, hsat⟩ :=
        model_existenceOG_ctxOf hF hT hO (F.setConsistent (S := S) hS)
      exact ⟨M, hM, w, F.env env, fun z _ _ hv => (hna z _ hv).elim,
        fun ψ hψ => (F.sat env ψ).mp (hsat _ ⟨ψ, hψ, rfl⟩)⟩
  | y :: L, h, S, hS => by
      letI := presentedOptInTs' Γ L
      exact satisfiable_optInT h.2.choose_spec
        (model_existence_openings hF hT hO hna C hC L h.1) hS

/-- ⭐**Model existence for T and 4 with `◇⁰`** in every well-formed presented context: a
    consistent set is satisfiable, in an environment respecting its identity contents. -/
theorem model_existenceOG [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    (hS : WFF.SetConsistent S) : WFF.SetSatisfiableO S := by
  have hk : ModalSys.keepOpt = true := by simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
  let N := ognf (σ := σ) hF hk e he.1 he.2
  letI : N.core.denote.Presented := ⟨N.core, N.fresh, rfl⟩
  have key : ∀ (Γ : Ctx) (_ : Γ = N.core.denote.optInTs N.L) (S : Set (WFF σ Γ 0)),
      WFF.SetConsistent S → WFF.SetSatisfiableO S := by
    intro Γ hΓ
    subst hΓ
    exact model_existence_openings hF hT hO N.nta N.ch N.tgt N.L N.eff
  exact key _ N.eq S hS

/-- ⭐**Strong completeness for T and 4 with `◇⁰`**: a formula true in every model, world and
    environment respecting its identity contents that satisfy a set of premises is derivable
    from finitely many of them. -/
theorem strong_completenessOG [ModalSys.NoArrowWit]
    (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    {φ : WFF σ e.denote 0}
    (hval : ∀ (M : Model.{0, 0} σ), M.IndInvariant → ∀ {w : M.frame.W} (env : M.Env e.denote w),
      env.OpenedT → (∀ ψ ∈ S, M.sat env ψ) → M.sat env φ) :
    ∃ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) ∧ Provable Δ φ := by
  by_contra hno
  have hcons : WFF.SetConsistent (insert φ.neg S) := by
    intro Δ hΔ p
    refine hno ⟨Δ.filter (· ≠ φ.neg), fun ψ hψ => ?_, Provable.byContra (Provable.mono ?_ p)⟩
    · obtain ⟨hψΔ, hne⟩ := List.mem_filter.mp hψ
      exact (Set.mem_insert_iff.mp (hΔ ψ hψΔ)).resolve_left (by simpa using hne)
    · intro θ hθ
      by_cases h : θ = φ.neg
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hθ, by simpa using h⟩)
  obtain ⟨M, hM, w, env, hop, hsat⟩ := model_existenceOG hF hT hO e he hcons
  exact hsat φ.neg (Set.mem_insert _ _)
    (hval M hM env hop fun ψ hψ => hsat ψ (Set.mem_insert_of_mem _ hψ))

/-- ⭐**Compactness for T and 4 with `◇⁰`**: a set of formulas is satisfiable (respecting identity
    contents) when every finite subset is — in models of any universe. -/
theorem compactnessOG [ModalSys.NoArrowWit] (hF : ModalSys.Four = true) (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) (e : CtxExpr) (he : e.Wf) {S : Set (WFF σ e.denote 0)}
    (hfin : ∀ Δ : List (WFF σ e.denote 0), (∀ ψ ∈ Δ, ψ ∈ S) →
      ∃ (M : Model.{u, v} σ) (_ : M.IndInvariant) (w : M.frame.W) (env : M.Env e.denote w),
        env.OpenedT ∧ ∀ ψ ∈ Δ, M.sat env ψ) :
    WFF.SetSatisfiableO S := by
  letI : e.denote.Presented := ⟨e, he.1, rfl⟩
  refine model_existenceOG hF hT hO e he fun Δ hΔ ⟨p⟩ => ?_
  obtain ⟨M, hM, w, env, hop, hsat⟩ := hfin Δ hΔ
  exact Model.soundness p M hM env (Ctx.Presented.tame _) (Ctx.Presented.noProjLast _) hop hsat

end GArrow

end V12M
