import QML.QML_v12m_EqHDef
import QML.QML_v12m_Presented

/-!
# QML v12m — substitution past a fresh witness root, and into `witEq`

What `Proof.subst` needs for (N◇) (`Proof.up_nameW`, docs §12.72), whose premise declares a
witness root (`Ctx.addWit`):

* `Ctx.addWit` keeps `NoSlots`, presentation at the first unused name, and up-freshness.
* ⭐`Subst.setW θ y e`: `θ` with the witness `y` sent to `e`; `ok_setW`, `coh_setW` at a fresh
  witness root (`setWIdx`, as `Subst.setIdx` for a root of the addresses).
* `Subst.simT_optIn_mono_of`: opening a witness commutes with weakening, up to η.
* ⭐`WFF.subst_witEq`: substitution commutes with `witEq` where both witnesses go to witnesses.
-/

namespace V12M

variable [ModalSys]

/-! ## The context -/

instance Ctx.NoSlots.instAddWit {Γ : Ctx} [h : Γ.NoSlots] {u : ℕ} {X : VarType} :
    (Γ.addWit u X).NoSlots :=
  ⟨h.slots.addWit u X⟩

/-- Declaring a witness at the first name the presentation guarantees unused. -/
instance Ctx.Presented.instAddWit {Γ : Ctx} [h : Γ.Presented] {X : VarType} :
    (Γ.addWit (Ctx.Presented.bound Γ) X).Presented :=
  h.witAt _ (Ctx.Presented.fresh_bound _ le_rfl) X

/-- The fresh witness root is declared only with arrow witnesses in force, at its own type. -/
theorem Ctx.addWit_wit_root {Γ : Ctx} {u : ℕ} {X Y : VarType} (_hu : Γ.RootFresh (.free u))
    (h : (Γ.addWit u X).wit (.root (.free u)) = some Y) :
    ModalSys.Opt = true ∧ ModalSys.keepOpt = false ∧ Y = X := by
  change (if _ then _ else _) = _ at h
  split_ifs at h with h₁ hc
  all_goals first
    | exact ⟨hc.1, hc.2.1, (Option.some.inj h).symm⟩
    | cases h
    | exact absurd rfl h₁

theorem Ctx.addWit_witT {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (X : VarType)
    (y : VarSymb) : (Γ.addWit u X).witT y = Γ.witT y := by
  unfold Ctx.witT
  rw [Ctx.addWit_ref hu]

/-- An identity witness after the declaration was one before. -/
theorem Ctx.addWit_witT_some {Γ : Ctx} {u : ℕ} {X Y : VarType} {y : VarSymb}
    (h : (Γ.addWit u X).witT y = some Y) : Γ.witT y = some Y := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec h
  exact Ctx.witT_of hT hO (Ctx.addWit_ref_some hr)

theorem Ctx.UpFresh.addWit {Δ : Ctx} (h : Δ.UpFresh) (u : ℕ) (X : VarType) :
    (Δ.addWit u X).UpFresh := by
  intro Y t q T hY hq hT
  refine h Y t q T ?_ hq (Ctx.addWit_ref_some hT)
  cases t <;> first
    | exact (hY : False).elim
    | (obtain ⟨A, hA⟩ := hY; exact ⟨A, Ctx.addWit_ref_some hA⟩)

theorem Ctx.UpFreshH.addWit {Δ : Ctx} (h : Δ.UpFreshH) (u : ℕ) (X : VarType) :
    (Δ.addWit u X).UpFreshH :=
  Ctx.UpFreshH.mk (h.self.addWit u X) fun _ hH => h.home hH

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-! ## Setting one witness's entry -/

/-- ⭐`θ` with the witness `y` sent to `e`. -/
def setW (θ : Subst σ Δ) (y : VarSymb) (e : WitE σ Δ) : Subst σ Δ where
  ty := θ.ty
  wit y' := if y' = y then e else θ.wit y'
  home := θ.home

/-- The index map of a witness root set to `e`: below the root, the entry's indices. -/
def setWIdx (ι : VarSymb → VarSymb) (u : ℕ) (e : WitE σ Δ) : VarSymb → VarSymb :=
  fun i => if i.rt = .free u then e.idxAlong i.path else ι i

theorem setW_wit_self (θ : Subst σ Δ) (y : VarSymb) (e : WitE σ Δ) : (θ.setW y e).wit y = e :=
  if_pos rfl

theorem setW_wit_ne (θ : Subst σ Δ) {y y' : VarSymb} (e : WitE σ Δ) (h : y' ≠ y) :
    (θ.setW y e).wit y' = θ.wit y' :=
  if_neg h

theorem at_setW (θ : Subst σ Δ) (y : VarSymb) (e : WitE σ Δ) : ∀ v, (θ.setW y e).at v = θ.at v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((θ.setW y e).at v).proj s else θ (.step v s)) =
        (if s.isStruct then (θ.at v).proj s else θ (.step v s))
      rw [at_setW θ y e v]

theorem ok_setW {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) {u : ℕ} (hu : Γ.RootFresh (.free u))
    {X : VarType} {e : WitE σ Δ} (he : ModalSys.Opt = true → ModalSys.keepOpt = false → e.OkW X) :
    Ok (Γ.addWit u X) (θ.setW (.root (.free u)) e) := by
  refine ⟨fun v T hlp hv => hθ v T hlp (Ctx.addWit_ty_some hv), fun hO y Y hy => ?_⟩
  by_cases h : y = .root (.free u)
  · subst h
    obtain ⟨-, hk, rfl⟩ := Ctx.addWit_wit_root hu hy
    rw [setW_wit_self]
    exact he hO hk
  · rw [setW_wit_ne _ _ h]
    exact hθ.wit hO y Y ((Ctx.addWit_wit hy).resolve_right fun h' => h h'.1)

theorem coh_setW {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ)
    (hc : Coh ι Γ θ) {u : ℕ} (hu : Γ.RootFresh (.free u)) {X : VarType} {e : WitE σ Δ}
    (he : ModalSys.Opt = true → ModalSys.keepOpt = false → e.OkW X) :
    Coh (setWIdx ι u e) (Γ.addWit u X) (θ.setW (.root (.free u)) e) := by
  have hne : ∀ {y : VarSymb} {Y : VarType}, (Γ.addWit u X) (.step y .dia) = some Y →
      y ≠ .root (.free u) := fun {y} {Y} hyd he' => by
    subst he'
    have h₀ := hu.ty (.step (.root (.free u)) .dia) rfl
    replace hyd := Ctx.addWit_ty_some hyd
    rw [h₀] at hyd
    cases hyd
  have hw : ∀ {y : VarSymb} {Y : VarType}, (Γ.addWit u X).wit y = some Y →
      y ≠ .root (.free u) → Γ.wit y = some Y :=
    fun hy h => (Ctx.addWit_wit hy).resolve_right fun h' => h h'.1
  refine coh_of (ok_setW hθ hu he) (hvis := fun v T hlp hv p hp => ?_)
    (hwit := fun hO y Y hy p hp hup => ?_)
    (hopen := fun hO y Y z hy hyd hz => ?_) (hopenTo := fun hO y Y z hy hyd hz hwt => ?_)
    (hopenT := fun y Y z hy hyd hz => ?_) (hopenToT := fun y Y z hy hyd hz => ?_)
    (hhome := HomesFit.of_home_eq hc.home rfl fun _ => rfl)
  · have hv' : Γ v = some T := Ctx.addWit_ty_some hv
    have hrt : v.rt ≠ .free u := fun he' => by rw [hu.ty v he'] at hv'; cases hv'
    change (θ v).idxAlong p = if (v.ext p).rt = .free u then _ else ι (v.ext p)
    rw [VarSymb.ext_rt, if_neg hrt]
    have := hc.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv') p hp
    rwa [Subst.at_nonproj _ hlp] at this
  · by_cases h : y = .root (.free u)
    · subst h
      rw [setW_wit_self] at hp ⊢
      change e.idxAlong p = if ((VarSymb.root (.free u)).ext p).rt = .free u then
        e.idxAlong ((VarSymb.root (.free u)).ext p).path else _
      simp only [VarSymb.ext_rt, VarSymb.ext_path, VarSymb.rt, VarSymb.path, List.nil_append,
        if_true]
    · have hy' := hw hy h
      have hrt : y.rt ≠ .free u := fun he' => by rw [hu.wit y he'] at hy'; cases hy'
      rw [setW_wit_ne _ _ h] at hp ⊢
      change _ = if (y.ext p).rt = .free u then _ else ι (y.ext p)
      rw [VarSymb.ext_rt, if_neg hrt]
      exact hc.wit hO y Y hy' p hp hup
  · have h := hne hyd
    rw [setW_wit_ne _ _ h] at hz ⊢
    exact hc.opened hO y Y z (hw hy h) (Ctx.addWit_ty_some hyd) hz
  · have h := hne hyd
    rw [setW_wit_ne _ _ h] at hz hwt
    exact hc.openedTo hO y Y z (hw hy h) (Ctx.addWit_ty_some hyd) hz hwt
  · replace hy := Ctx.addWit_witT_some hy
    rw [at_setW] at hz ⊢
    exact hc.openedT y Y z hy (Ctx.addWit_ty_some hyd) hz
  · replace hy := Ctx.addWit_witT_some hy
    rw [at_setW] at hz
    exact hc.openedToT y Y z hy (Ctx.addWit_ty_some hyd) hz

/-! ## Opening a witness, weakened -/

/-- Opening a witness after weakening is weakening after opening, up to η: where `θ₁` is `θ`
    weakened up to η, so is its witness view. -/
theorem simT_optIn_mono_of {Γ Δ' : Ctx} {θ₁ : Subst σ Δ'} {θ : Subst σ Δ} (h : Δ.Le Δ')
    (hs : Sim Γ θ₁ (θ.mono h)) (hO : ModalSys.Opt = true) {y z : VarSymb} {Y : VarType}
    (hy : Γ.wit y = some Y) (hw : (θ₁.wit y).idxAlong [] = z) :
    SimT (Γ.optIn y) (θ₁.optIn y z) ((θ.optIn y z).mono (h.optIn z)) := by
  refine simT_of fun v U hlp hv => ?_
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    change SubE.Sim Y (θ₁.optIn y z (.step y .dia))
      (SubE.mono (h.optIn z) (θ.optIn y z (.step y .dia)))
    rw [optIn_content, optIn_content, WitE.optBody_mono h z]
    exact (hs.wit hO y Y hy).optBody hw
  · rw [Ctx.optIn_ne hc] at hv
    change SubE.Sim U (θ₁.optIn y z v) (SubE.mono (h.optIn z) (θ.optIn y z v))
    rw [optIn_ne θ₁ z hc, optIn_ne θ z hc, SubE.mono_mono]
    have h₁ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [Subst.at_nonproj θ₁ hlp, Subst.at_nonproj (θ.mono h) hlp] at h₁
    have h₂ := h₁.mono (Ctx.le_optIn Δ' z)
    rwa [show (θ.mono h) v = (θ v).mono h from rfl, SubE.mono_mono] at h₂

/-! ## Two witnesses opened -/

/-- On the view of `z`, opening `z'` after `z` is `θ.optIn z` weakened. -/
theorem simT_optIn₂_fst {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (hO : ModalSys.Opt = true) (z : VarSymb) {z' : VarSymb} {Z' : VarType}
    (hz' : Γ.wit z' = some Z') (hw' : (θ.wit z').isWit = true) :
    SimT (Γ.optIn z) ((θ.optIn z (ι z)).optIn z' (ι z'))
      ((θ.optIn z (ι z)).mono (Ctx.le_optIn _ (ι z'))) := by
  have hι : (θ.wit z').idxAlong [] = ι z' :=
    hc.wit hO z' Z' hz' [] (WitE.lands_nil hw') (by up_free)
  refine simT_of fun v T _ hv => ?_
  by_cases hvz : v = .step z' .dia
  · subst hvz
    rw [optIn_content]
    change SubE.Sim T (((θ.wit z').mono (Ctx.le_optIn Δ (ι z))).optBody (ι z'))
      (SubE.mono _ (θ.optIn z (ι z) (.step z' .dia)))
    rw [← WitE.optBody_mono]
    by_cases hzz : z' = z
    · subst hzz
      rw [optIn_content]
      exact .refl _
    · have hne : VarSymb.step z' .dia ≠ .step z .dia := fun h => hzz (VarSymb.step.inj h).1
      rw [Ctx.optIn_ne hne] at hv
      rcases Γ.wit_dia z' Z' hz' with h | h
      · rw [h] at hv
        cases hv
      · rw [h] at hv
        cases hv
        rw [optIn_ne _ _ hne, ← hc.opened hO z' Z' (ι z') hz' h hι, SubE.mono_mono,
          SubE.mono_mono]
        exact .refl _
  · rw [optIn_ne _ _ hvz]
    exact .refl _

/-- On the view of `z'`, opening `z'` after `z` is `θ.optIn z'` weakened. -/
theorem simT_optIn₂_snd {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (hO : ModalSys.Opt = true) {z : VarSymb} {Z : VarType} (hz : Γ.wit z = some Z)
    (hw : (θ.wit z).isWit = true) (z' : VarSymb) :
    SimT (Γ.optIn z') ((θ.optIn z (ι z)).optIn z' (ι z'))
      ((θ.optIn z' (ι z')).mono ((Ctx.le_optIn Δ (ι z)).optIn (ι z'))) := by
  have hι : (θ.wit z).idxAlong [] = ι z := hc.wit hO z Z hz [] (WitE.lands_nil hw) (by up_free)
  refine simT_of fun v T _ hv => ?_
  by_cases hvz : v = .step z' .dia
  · subst hvz
    rw [optIn_content]
    change SubE.Sim T (((θ.wit z').mono (Ctx.le_optIn Δ (ι z))).optBody (ι z'))
      (SubE.mono _ (θ.optIn z' (ι z') (.step z' .dia)))
    rw [optIn_content, ← WitE.optBody_mono]
    exact .refl _
  · rw [optIn_ne _ _ hvz]
    change SubE.Sim T (SubE.mono _ (θ.optIn z (ι z) v)) (SubE.mono _ (θ.optIn z' (ι z') v))
    rw [optIn_ne _ _ hvz]
    by_cases hvz' : v = .step z .dia
    · subst hvz'
      rw [Ctx.optIn_ne hvz] at hv
      rcases Γ.wit_dia z Z hz with h | h
      · rw [h] at hv
        cases hv
      · rw [h] at hv
        cases hv
        rw [optIn_content, ← hc.opened hO z Z (ι z) hz h hι, SubE.mono_mono, SubE.mono_mono]
        exact .refl _
    · rw [optIn_ne _ _ hvz', SubE.mono_mono, SubE.mono_mono]
      exact .refl _

end Subst

/-- `witEq` of contents equal with their annotations. -/
theorem witEq_sigma_congr {σ : Signature} (hO : ModalSys.Opt = true) {Γ : Ctx} {d : ℕ}
    {X : VarType} {z z' : VarSymb} (hz : ∃ Z, Γ.wit z = some Z) (hz' : ∃ Z, Γ.wit z' = some Z)
    {a a' b b' : Ann X} {c : Term σ (Γ.optIn z) X a} {c₂ : Term σ (Γ.optIn z) X a'}
    {c' : Term σ (Γ.optIn z') X b} {c₂' : Term σ (Γ.optIn z') X b'}
    (h₁ : (⟨a, c⟩ : Σ e, Term σ (Γ.optIn z) X e) = ⟨a', c₂⟩)
    (h₂ : (⟨b, c'⟩ : Σ e, Term σ (Γ.optIn z') X e) = ⟨b', c₂'⟩) :
    (witEq hO X hz hz' c c' : WFF σ Γ d) = witEq hO X hz hz' c₂ c₂' := by
  cases h₁
  cases h₂
  rfl

/-- ⭐**Substitution commutes with `witEq`** where both witnesses go to witnesses (`w`, `w'`): the
    contents are substituted in their witnesses' views. -/
theorem WFF.subst_witEq {σ : Signature} {ι : VarSymb → VarSymb} (hO : ModalSys.Opt = true)
    {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d') (X : VarType) {z z' : VarSymb} {Z Z' : VarType}
    (hz : Γ.wit z = some Z) (hz' : Γ.wit z' = some Z') (hw : (θ.wit z).isWit = true)
    (hw' : (θ.wit z').isWit = true) {a b : Ann X} (c : Term σ (Γ.optIn z) X a)
    (c' : Term σ (Γ.optIn z') X b) {w w' : VarSymb} (hzw : ι z = w) (hzw' : ι z' = w')
    (hθz : Subst.Ok (Γ.optIn z) (θ.optIn z w)) (hcz : Subst.Coh ι (Γ.optIn z) (θ.optIn z w))
    (hθz' : Subst.Ok (Γ.optIn z') (θ.optIn z' w'))
    (hcz' : Subst.Coh ι (Γ.optIn z') (θ.optIn z' w'))
    (hy : ∃ Y, Δ.wit w = some Y) (hy' : ∃ Y, Δ.wit w' = some Y) :
    WFF.subst ι θ hθ hc hΓ hΔ (witEq hO X ⟨Z, hz⟩ ⟨Z', hz'⟩ c c' : WFF σ Γ d) =
      witEq hO X hy hy' (Term.subst ι (θ.optIn z w) hθz hcz c)
        (Term.subst ι (θ.optIn z' w') hθz' hcz' c') := by
  subst hzw hzw'
  have hwz' : ((θ.optIn z (ι z)).wit z').isWit = true := (WitE.isWit_mono _ _).trans hw'
  have hθ₂ := Subst.ok_optIn hθz hO hz'
    (hcz.wit hO z' Z' hz' [] (WitE.lands_nil hwz') (by up_free)) hwz'
  have hc₂ := Subst.coh_optIn hθz hcz hO hz' hwz'
  have ih := WFF.subst_eqH (d := d) (d' := d') hO ((θ.optIn z (ι z)).optIn z' (ι z'))
    hθ₂ hc₂ ((hΓ.optIn z).optIn z') ((hΔ.optIn (ι z)).optIn (ι z')) X
    (Term.mono (Ctx.le_optIn _ z') c) (Term.mono ((Ctx.le_optIn Γ z).optIn z') c')
  rw [Term.subst_mono, Term.subst_mono,
    Term.subst_congr_eq _ _ _ (Subst.ok_mono hθz (Ctx.le_optIn _ (ι z'))) _
      (Subst.coh_mono hcz (Ctx.le_optIn _ (ι z'))) (Subst.simT_optIn₂_fst hc hO z hz' hw') c,
    Term.subst_congr_eq _ _ _ (Subst.ok_mono hθz' ((Ctx.le_optIn Δ (ι z)).optIn (ι z'))) _
      (Subst.coh_mono hcz' ((Ctx.le_optIn Δ (ι z)).optIn (ι z')))
      (Subst.simT_optIn₂_snd hc hO hz hw z') c',
    ← Term.mono_subst _ _ hθz hcz, ← Term.mono_subst _ _ hθz' hcz'] at ih
  change WFF.imp (WFF.or (WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow z _ .top))
      (WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow z' _ .top)))
    (WFF.subst ι θ hθ hc hΓ hΔ (.optx hO .arrow z _ (.optx hO .arrow z' _ (eqH hO X _ _)))) = _
  rw [WFF.subst_optx_wit _ _ _ _ _ _ hO z _ .top hw,
    WFF.subst_optx_wit _ _ _ _ _ _ hO z' _ .top hw',
    WFF.subst_optx_wit _ _ _ _ _ _ hO z _ _ hw,
    WFF.subst_optx_wit _ _ _ _ _ _ hO z' _ _ hwz']
  exact congrArg (fun χ => WFF.imp
    (WFF.or (WFF.optx hO .arrow (ι z) hy .top) (WFF.optx hO .arrow (ι z') hy' .top))
    (WFF.optx hO .arrow (ι z) hy (WFF.optx hO .arrow (ι z') hy' χ))) ih

end V12M
