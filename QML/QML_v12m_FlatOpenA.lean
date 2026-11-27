import QML.QML_v12m_OGFlat
import QML.QML_v12m_OpenA

/-!
# QML v12m — an arrow content renamed to a root, under `□`

`pairAtRoot`'s sibling for the arrow kind (docs §12.57, step 5, piece 5).  Under `□` an opened arrow
witness's content `w.dia` is an object like any other: `(B.optIn w).boxIn` and
`(B.insert c X).boxIn` are a pair by renaming the prefix `w.dia ↔ c`.  The `□` view no longer has
`w` as a witness (it is no address), and its witnesses with prefix `w.dia` are those of the fresh
root `c`; so the renaming carries the witnesses too (`renSW`), which is the one change from the
identity kind.  The prefix `w.dia` has no `□`/`keep` step, so the coherence is `coh_atItem`'s.

* `atRootA_ref`, `atRootA_ref'`: the renamings type each side's addresses on the other.
* `rePre_ext_ne`: renaming the prefix `w.dia` commutes with extension at every address but `w`.
* `VarSymb.rePre_back'`: renaming to a root and back, for any step.
* `renSW`, `ok_renSW`, ⭐`coh_renSW`: an item renaming with its witness renaming.
* `VarSymb.rePre_ext_root`, `optIn_rt_ne`; ⭐`pairAtRootA`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace VarSymb

/-- Renaming `a`'s prefix `y.s` to a root `c` and back: the identity off `c`. -/
theorem rePre_back' {y : VarSymb} {s₀ : Step} {c : Root} (hy : y.rt ≠ c) :
    ∀ {v : VarSymb}, v.rt ≠ c →
      rePre (.root c) (.step y s₀) (rePre (.step y s₀) (.root c) v) = v
  | .root r, hv => by
      rw [rePre_of_not (b := .root c) (fun h => by cases h)]
      exact if_neg (fun he => hv (by cases he; rfl))
  | .step u s, hv => by
      by_cases he : VarSymb.step u s = .step y s₀
      · rw [he, rePre_self, rePre_self]
      · rw [rePre_step_ne he, rePre_step_ne (fun h => by cases h), rePre_back' hy (v := u) hv]

/-- ⭐Renaming the content prefix `(root u).dia` commutes with extension at every address but the
    witness root itself. -/
theorem rePre_ext_ne {u : ℕ} {b : VarSymb} :
    ∀ (y : VarSymb), y ≠ .root (.free u) → ∀ q : List Step,
      rePre (.step (.root (.free u)) .dia) b (y.ext q) =
        (rePre (.step (.root (.free u)) .dia) b y).ext q
  | _, _, [] => rfl
  | y, hy, s :: q => by
      change rePre _ b ((VarSymb.step y s).ext q) = ((rePre _ b y).step s).ext q
      rw [rePre_ext_ne (.step y s) (fun h => by cases h) q,
        rePre_step_ne (fun he => by cases he; exact hy rfl)]

/-- Renaming a root prefix commutes with extension everywhere. -/
theorem rePre_ext_root {c : Root} {b : VarSymb} :
    ∀ (y : VarSymb) (q : List Step), rePre (.root c) b (y.ext q) = (rePre (.root c) b y).ext q
  | _, [] => rfl
  | y, s :: q => by
      change rePre _ b ((VarSymb.step y s).ext q) = ((rePre _ b y).step s).ext q
      rw [rePre_ext_root (.step y s) q, rePre_step_ne (fun he => by cases he)]

end VarSymb

namespace GArrow

open BArrow

variable {σ : Signature}

/-! ## Item renamings with their witnesses -/

/-- An item renaming `f` with its witness renaming `g`. -/
def renSW (σ : Signature) (Δ : Ctx) (f g : VarSymb → VarSymb) : Subst σ Δ where
  ty := (itemS σ Δ f).ty
  wit y := .ren (g y)

theorem ok_renSW {Γ Δ : Ctx} {f g : VarSymb → VarSymb} (hf : ItemOk Γ Δ f)
    (hit : ∀ v T, v.lastProj = false → Γ v = some T → ∃ u s, v = .step u s)
    (hw : ∀ y X, Γ.wit y = some X → Δ.wit (g y) = some X) :
    Subst.Ok Γ (renSW σ Δ f g) := by
  refine ⟨fun v T hv hT => ?_, fun _ y X h => hw y X h⟩
  obtain ⟨u, s, rfl⟩ := hit v T hv hT
  have hs : s.isStruct = false := hv
  change (if s.isStruct then SubE.hide else .ren (f (.step u s))).OkRef T
  rw [if_neg (by simp [hs])]
  exact hf _ T hv hT

/-- ⭐**A level-free prefix's renaming in a `□` view, with its witnesses, is coherent with itself
    as index map** — given that it commutes with extension at the view's witnesses. -/
theorem coh_renSW {Γ Γ' : Ctx} {a b : VarSymb} (ha : a.hasLvl = false)
    (hf : ItemOk Γ.boxIn Γ'.boxIn (atItem (VarSymb.rePre a b)))
    (hw : ∀ y X, Γ.boxIn.wit y = some X → Γ'.boxIn.wit (VarSymb.rePre a b y) = some X)
    (hext : ∀ y X, Γ.boxIn.wit y = some X → ∀ p,
      VarSymb.rePre a b (y.ext p) = (VarSymb.rePre a b y).ext p)
    (hhome : Subst.HomesFit Γ.boxIn
      (renSW σ Γ'.boxIn (atItem (VarSymb.rePre a b)) (VarSymb.rePre a b)) := by homes_fit) :
    Subst.Coh (VarSymb.rePre a b) Γ.boxIn
      (renSW σ Γ'.boxIn (atItem (VarSymb.rePre a b)) (VarSymb.rePre a b)) := by
  refine Subst.coh_of (ok_renSW hf (fun v T _ hv => (boxView_item hv).imp fun u h =>
      h.imp fun s h => h.1) hw) (hhome := hhome) ?_
    (fun _ y X h p _ _ => (hext y X h p).symm)
    (fun _ y X _ _ h => absurd h (by rw [boxIn_dia_none]; exact nofun))
    (fun _ y X _ _ h => absurd h (by rw [boxIn_dia_none]; exact nofun))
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

/-! ## The arrow content renamed to a root -/

section AtRootA

variable {B : Ctx} {u : ℕ} {X : VarType} {c : ℕ}

/-- The arrow content of the witness root `u`. -/
abbrev wdia (u : ℕ) : VarSymb := .step (.root (.free u)) .dia

theorem atRootA_ref (hw : B.wit (.root (.free u)) = some X) (hc : B.RootFresh (.free c))
    (hpre : ∀ v, VarSymb.HasPre (wdia u) v → B v = none) :
    ∀ (v : VarSymb) {T : VarType}, (B.optIn (.root (.free u))).ref v = some T →
      (B.insert (.free c) X).ref (VarSymb.rePre (wdia u) (.root (.free c)) v) = some T
  | .root r, T, h => by
      have h₁ : B (.root r) = some T := by
        rw [Ctx.ref_nonproj _ rfl, Ctx.optIn_ne (fun he => by cases he)] at h
        exact h
      have hr : r ≠ .free c := fun he => by subst he; rw [hc.ty _ rfl] at h₁; cases h₁
      rw [VarSymb.rePre_of_not (fun he => by cases he), Ctx.ref_nonproj _ rfl,
        Ctx.insert_ne_of_fresh (fun he => hr (by cases he; rfl)) (hc.ty _ rfl)]
      exact h₁
  | .step v s, T, h => by
      by_cases hs : s.isStruct = true
      · have hne : VarSymb.step v s ≠ wdia u := fun he => by cases he; cases hs
        rw [VarSymb.rePre_step_ne hne, Ctx.ref_step_proj _ _ hs]
        rw [Ctx.ref_step_proj _ _ hs] at h
        obtain ⟨U, hU, hUT⟩ := Option.bind_eq_some_iff.mp h
        rw [atRootA_ref hw hc hpre v hU]
        exact hUT
      · by_cases he : VarSymb.step v s = wdia u
        · rw [he, VarSymb.rePre_self, ref_insert_root]
          rw [he, Ctx.ref_step_nonproj _ _ (by decide), Ctx.optIn_content hw] at h
          exact h
        · rw [Ctx.ref_step_nonproj _ _ hs, Ctx.optIn_ne he] at h
          have hp : ¬ VarSymb.HasPre (wdia u) v := fun hp =>
            by rw [hpre (.step v s) (Or.inr hp)] at h; cases h
          rw [VarSymb.rePre_step_ne he, VarSymb.rePre_of_not hp, Ctx.ref_step_nonproj _ _ hs,
            Ctx.insert_ne_of_fresh (fun he' => by cases he') (hc.ty _ rfl)]
          exact h

theorem atRootA_ref' (hw : B.wit (.root (.free u)) = some X) (hc : B.RootFresh (.free c))
    (hpre : ∀ v, VarSymb.HasPre (wdia u) v → B v = none) :
    ∀ (v : VarSymb) {T : VarType}, (B.insert (.free c) X).ref v = some T →
      (B.optIn (.root (.free u))).ref (VarSymb.rePre (.root (.free c)) (wdia u) v) = some T
  | .root r, T, h => by
      by_cases hr : r = .free c
      · subst hr
        rw [ref_insert_root] at h
        cases h
        rw [VarSymb.rePre_self, Ctx.ref_step_nonproj _ _ (by decide), Ctx.optIn_content hw]
      · rw [Ctx.ref_nonproj _ rfl, Ctx.insert_ne_of_fresh (fun he => hr (by cases he; rfl))
          (hc.ty _ rfl)] at h
        rw [VarSymb.rePre_of_not (fun he => hr (by cases he; rfl)), Ctx.ref_nonproj _ rfl,
          Ctx.optIn_ne (fun he => by cases he)]
        exact h
  | .step v s, T, h => by
      rw [VarSymb.rePre_step_ne (fun he => by cases he)]
      by_cases hs : s.isStruct = true
      · rw [Ctx.ref_step_proj _ _ hs]
        rw [Ctx.ref_step_proj _ _ hs] at h
        obtain ⟨U, hU, hUT⟩ := Option.bind_eq_some_iff.mp h
        rw [atRootA_ref' hw hc hpre v hU]
        exact hUT
      · rw [Ctx.ref_step_nonproj _ _ hs,
          Ctx.insert_ne_of_fresh (fun he => by cases he) (hc.ty _ rfl)] at h
        have hrt : v.rt ≠ .free c := fun he => by
          rw [hc.ty (.step v s) he] at h; cases h
        have hne : VarSymb.step v s ≠ wdia u := fun he => by
          rw [hpre (.step v s) (Or.inl he)] at h; cases h
        rw [VarSymb.rePre_of_not (fun hp => hrt (VarSymb.hasPre_root hp)),
          Ctx.ref_step_nonproj _ _ hs, Ctx.optIn_ne hne]
        exact h

/-- A reachable address of the opened context is not at the fresh root. -/
theorem optIn_rt_ne (hw : B.wit (.root (.free u)) = some X) (hc : B.RootFresh (.free c))
    {v : VarSymb} {T : VarType} (hv : (B.optIn (.root (.free u))).ref v = some T) :
    v.rt ≠ .free c := fun he => by
  have huc : (VarSymb.root (.free u)).rt ≠ .free c := wit_rt_ne_of_fresh hc hw
  rw [Ctx.ref_none_of_rootFresh (Γ := B.optIn (.root (.free u))) (r := .free c) (fun w hw' => by
    by_cases hva : w = wdia u
    · subst hva; exact absurd hw' huc
    · rw [Ctx.optIn_ne hva]; exact hc.ty w hw') v he] at hv
  cases hv

variable (σ) in
/-- ⭐**An arrow content renamed to a fresh root, under `□`**: `(B.optIn w).boxIn` and
    `(B.insert c X).boxIn` by the renamings `w.dia ↦ c`, `c ↦ w.dia` of their items and witnesses.
    A `□` view declares no arrow content and does not see `w`, so nothing ties the renamed items
    to the witness. -/
noncomputable def pairAtRootA (hw : B.wit (.root (.free u)) = some X)
    (hc : B.RootFresh (.free c)) (hpre : ∀ v, VarSymb.HasPre (wdia u) v → B v = none)
    (hu0 : B (.root (.free u)) = none) :
    Pair σ (B.optIn (.root (.free u))).boxIn (B.insert (.free c) X).boxIn where
  ι := VarSymb.rePre (wdia u) (.root (.free c))
  ι' := VarSymb.rePre (.root (.free c)) (wdia u)
  ι₃ := id
  θ := renSW σ _ (atItem (VarSymb.rePre (wdia u) (.root (.free c))))
    (VarSymb.rePre (wdia u) (.root (.free c)))
  θ' := renSW σ _ (atItem (VarSymb.rePre (.root (.free c)) (wdia u)))
    (VarSymb.rePre (.root (.free c)) (wdia u))
  θ₃ := Subst.idS σ _
  hθ := ok_renSW (fun _ _ _ hv => boxView_ref (atRootA_ref hw hc hpre) hv)
    (fun v T _ hv => (boxView_item hv).imp fun u h => h.imp fun s h => h.1)
    (fun y Y h => by
      obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp h
      exact Ctx.boxIn_wit.mpr ⟨hO, hk, atRootA_ref hw hc hpre y hr⟩)
  hc := coh_renSW rfl (fun _ _ _ hv => boxView_ref (atRootA_ref hw hc hpre) hv)
    (fun y Y h => by
      obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp h
      exact Ctx.boxIn_wit.mpr ⟨hO, hk, atRootA_ref hw hc hpre y hr⟩)
    (fun y Y h p => VarSymb.rePre_ext_ne y (fun he => by
      have hr := (Ctx.boxIn_wit.mp h).2.2
      rw [he, Ctx.ref_nonproj _ rfl, Ctx.optIn_ne (fun he' => by cases he'), hu0] at hr
      cases hr) p) (hhome := by up_triv)
  hθ' := ok_renSW (fun _ _ _ hv => boxView_ref (atRootA_ref' hw hc hpre) hv)
    (fun v T _ hv => (boxView_item hv).imp fun u h => h.imp fun s h => h.1)
    (fun y Y h => by
      obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp h
      exact Ctx.boxIn_wit.mpr ⟨hO, hk, atRootA_ref' hw hc hpre y hr⟩)
  hc' := coh_renSW rfl (fun _ _ _ hv => boxView_ref (atRootA_ref' hw hc hpre) hv)
    (fun y Y h => by
      obtain ⟨hO, hk, hr⟩ := Ctx.boxIn_wit.mp h
      exact Ctx.boxIn_wit.mpr ⟨hO, hk, atRootA_ref' hw hc hpre y hr⟩)
    (fun y _ _ p => VarSymb.rePre_ext_root y p) (hhome := by up_triv)
  hθ₃ := Subst.ok_idS
  hc₃ := Subst.coh_idS
  sim := by
    have huc : (VarSymb.root (.free u)).rt ≠ .free c := wit_rt_ne_of_fresh hc hw
    refine Subst.sim_of ?_ fun _ y Y h => ?_
    · intro v T hlp hv
      obtain ⟨u', s, rfl, hs⟩ := boxView_item hv
      have hs' : s.isStruct = false := by rcases hs with rfl | rfl <;> rfl
      have hu : ∃ U, (B.optIn (.root (.free u))).ref u' = some U := by
        rcases hs with rfl | rfl
        · exact ⟨_, (Ctx.boxIn_box hv).2⟩
        · exact ⟨_, (Ctx.boxIn_keep hv).2.1⟩
      obtain ⟨U, hU⟩ := hu
      change SubE.Sim T (.ren (.step u' s)) (SubE.comp _ _ _
        (if s.isStruct then SubE.hide else .ren (atItem (VarSymb.rePre (wdia u)
          (.root (.free c))) (.step u' s))))
      rw [if_neg (by simp [hs'])]
      change SubE.Sim T _ ((renSW σ _ (atItem (VarSymb.rePre (.root (.free c)) (wdia u)))
        (VarSymb.rePre (.root (.free c)) (wdia u))).at
        (.step (VarSymb.rePre (wdia u) (.root (.free c)) u') s))
      rw [Subst.at_nonproj _ (show (VarSymb.step _ s).lastProj = false from hs')]
      change SubE.Sim T _ (if s.isStruct then SubE.hide else .ren (atItem (VarSymb.rePre
        (.root (.free c)) (wdia u)) (.step (VarSymb.rePre (wdia u) (.root (.free c)) u') s)))
      rw [if_neg (by simp [hs'])]
      change SubE.Sim T (.ren (.step u' s)) (.ren (.step (VarSymb.rePre (.root (.free c))
        (wdia u) (VarSymb.rePre (wdia u) (.root (.free c)) u')) s))
      rw [VarSymb.rePre_back' huc (optIn_rt_ne hw hc hU)]
      exact .refl _
    · have hr := (Ctx.boxIn_wit.mp h).2.2
      change WitE.Sim Y (.ren y) (.ren (VarSymb.rePre (.root (.free c)) (wdia u)
        (VarSymb.rePre (wdia u) (.root (.free c)) y)))
      rw [VarSymb.rePre_back' huc (optIn_rt_ne hw hc hr)]
      exact .refl _
  simId := ⟨fun _ _ _ => .refl _, fun _ _ _ _ => .refl _⟩
  simH := by up_triv

end AtRootA

end GArrow

end V12M
