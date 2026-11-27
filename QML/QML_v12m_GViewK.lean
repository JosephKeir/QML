import QML.QML_v12m_GViewSubst
import QML.QML_v12m_CanonFunc

/-!
# QML v12m — the growing tree: strong 4's `◇`-lift under T and 4 with `Opt`

`GView`'s and `GViewSubst`'s pull-backs for `◇` views whose content is the identity content of
the kept object, `z.keep.at` (`ModalSys.keepOpt`; docs §12.58, "A2 on paper").  There `z.keep`
is the view's **identity witness**, so a pull-back must send it to an identity witness of the
target, and `z.keep.at` to that entry's identity body (`Subst.Coh.openedT`).

* `Subst.coh_atShiftT`: `Subst.coh_atShift` with identity contents in view: they are read
  through the shifted identity witness.
* `levels_diaIn_ctxOf'`: every declared address of a world language's `◇` view, `z.keep.at`
  included, has one level step.
* **Both lifts** (D-H3, `x` lifted to `η z`, `r` to the `□` view tuple): `pullDK` sends
  `z.keep ↦ x.keep`, `z.keep.at ↦ x.keep.at`, the other items through `r`; ⭐`subst_shift_pullDK`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

open BArrow

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- `coh_atShift` with **identity contents in view**: an opened identity content `y.at` of `Γ`
    is read, after the shift, at `(y.shift 0).at`, opened in `Γ'`. -/
theorem coh_atShiftT {Γ Γ' : Ctx} (C : Ctx.Shifts 0 Γ Γ') {Ψ : Subst σ Δ}
    (hΨ : Ok Γ' Ψ) {ι : VarSymb → VarSymb} (hc : Coh ι Γ' Ψ)
    (hlv : ∀ v T, v.lastProj = false → Γ v = some T → Step.levels v.path = 1)
    (hat : ∀ y X, Γ.witT y = some X → Γ (.step y .at) = some X →
      Γ'.witT (y.shift 0) = some X ∧ Γ' (.step (y.shift 0) .at) = some X)
    (hw : ModalSys.Opt = true → ∀ y X, Γ.wit y = some X → False := by nowit_triv) :
    Coh (fun y => ι (y.shift (Step.levels y.path - 1))) Γ (atShift Ψ) := by
  refine coh_of (ok_atShift C hΨ hw) (fun v T hlp hv p _ => ?_)
    (fun hO y X h => (hw hO y X h).elim) (fun hO y X _ h => (hw hO y X h).elim)
    (fun hO y X _ h => (hw hO y X h).elim) (fun y X z hy hd hz => ?_)
    (fun y X z hy hd hz => ?_) (fun hU => absurd C.hF (by rw [ModalSys.noFour_of_upOn hU]; decide))
  · change (Ψ.at (v.shift 0)).idxAlong p = _
    rw [hc _ _ (C.ty v T ((Ctx.ref_nonproj Γ hlp).trans hv)) p (by up_free), VarSymb.ext_path,
      Step.levels_append, hlv v T hlp hv, show 1 + Step.levels p - 1 = 0 + Step.levels p by omega,
      VarSymb.shift_ext]
  · obtain ⟨h₁, h₂⟩ := hat y X hy hd
    rw [at_atShift] at hz ⊢
    change (Ψ.at ((VarSymb.step y .at).shift 0)).mono _ = _
    rw [show (VarSymb.step y .at).shift 0 = .step (y.shift 0) .at from rfl,
      Subst.at_nonproj _ rfl]
    exact hc.openedT (y.shift 0) X z h₁ h₂ hz
  · obtain ⟨h₁, h₂⟩ := hat y X hy hd
    rw [at_atShift] at hz
    exact hc.openedToT (y.shift 0) X z h₁ h₂ hz

end Subst

variable {σ : Signature}

/-- Every declared address of a world language's `◇` view has one level step, the identity
    content `x.keep.at` included. -/
theorem levels_diaIn_ctxOf' {Γ : Ctx} [hf : Γ.Flat] {x : VarSymb}
    {X : VarType} (hx : Γ.ref x = some (.VTypeDia X)) :
    ∀ v T, v.lastProj = false → Γ.diaIn x v = some T → Step.levels v.path = 1 := by
  intro v T _ hv
  have one : ∀ (u : VarSymb) (s : Step), PPath u.path → s.isProj = false →
      Step.levels (VarSymb.step u s).path = 1 := fun u s hu hs => by
    change Step.levels (u.path ++ [s]) = 1
    rw [Step.levels_append, levels_ppath hu]
    simp [Step.levels, hs]
  match v, hv with
  | .step u .at, hv =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_at hv
      change Step.levels ((x.path ++ [.keep]) ++ [.at]) = 1
      rw [Step.levels_append, Step.levels_append, levels_ppath (reach_ppathC hf hx).1]
      rfl
  | .step u .dia, hv =>
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
      exact one u .dia (reach_ppathC hf hx).1 rfl
  | .step u .keep, hv => exact one u .keep (reach_ppathC hf (Ctx.boxIn_keep hv).2.1).1 rfl
  | .step u .box, hv => exact one u .box (reach_ppathC hf (Ctx.boxIn_box hv).2).1 rfl
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .here, hv => cases hv

/-- Under `keepOpt`, the declared addresses of a `◇` view other than its identity content are the
    `□` view's. -/
theorem diaIn_boxIn_of_neK {Γ : Ctx} {z v : VarSymb} {T : VarType} (hv : Γ.diaIn z v = some T)
    (hvz : v ≠ .step (.step z .keep) .at) (hk : ModalSys.keepOpt = true) :
    Γ.boxIn v = some T := by
  match v, hv with
  | .step u .dia, hv =>
      have := (Ctx.diaIn_dia hv).1
      rw [hk] at this
      cases this
  | .step u .at, hv =>
      exact absurd (congrArg (VarSymb.step · Step.at) (Ctx.diaIn_at hv).2.1) hvz
  | .root _, hv => exact hv
  | .step _ .fst, hv => exact hv
  | .step _ .snd, hv => exact hv
  | .step _ .box, hv => exact hv
  | .step _ .keep, hv => exact hv
  | .step _ .here, hv => exact hv

/-- The opened identity contents of a world language's `◇_x` view, under the shift into the kept
    view: `x.keep.at`, read at `x.keep.keep.at`. -/
theorem hat_diaIn_keep (hF : ModalSys.Four = true) (Γ : Ctx) (x : VarSymb) :
    ∀ y X, (Γ.diaIn x).witT y = some X → (Γ.diaIn x) (.step y .at) = some X →
      (Γ.boxIn.diaIn (.step x .keep)).witT (y.shift 0) = some X ∧
        (Γ.boxIn.diaIn (.step x .keep)) (.step (y.shift 0) .at) = some X := by
  intro y X _ hd
  obtain ⟨hk, rfl, hxX⟩ := Ctx.diaIn_at hd
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, -⟩ := ModalSys.keepOnly_flags hk'
  have C := Ctx.shifts_diaIn_keep hF Γ x
  have h₁ : (Γ.diaIn x).ref (.step x .keep) = some (.VTypeDia X) :=
    (Ctx.le_boxIn_diaIn Γ x).ref (Ctx.ref_keep_of' hF hxX VarType.keepable_dia)
  have h₂ : (Γ.diaIn x).ref (.step (.step x .keep) .at) = some X :=
    (Ctx.ref_nonproj _ rfl).trans hd
  exact ⟨Ctx.witT_of hT hO (C.ty _ _ h₁), (Ctx.ref_nonproj _ rfl).symm.trans (C.ty _ _ h₂)⟩

namespace GArrow

/-! ## Both lifts: `x` lifted to `η z`, `r` to the `□` view tuple -/

/-- ⭐**The pull-back of `z`'s view under `keepOpt`**, both lifts: `z.keep ↦ x.keep`,
    `z.keep.at ↦ x.keep.at`, the `k`-th other item `↦` the `k`-th component of `r`'s contents. -/
def pullDK {Δ : Ctx} (l : List Entry) (z x r : VarSymb) : Subst σ Δ where
  ty v := if v = .step z .keep then .ren (.step x .keep)
  else if v = .step (.step z .keep) .at then .ren (.step (.step x .keep) .at)
  else if (boxItems l).any (·.1 == v) then
    .ren (r.inner.ext (itemPath ((boxItems l).findIdx (·.1 == v))))
  else .hide

/-- Where the pull-back sends annotation indices. -/
def pullDIdxK (l : List Entry) (z x r : VarSymb) (y : VarSymb) : VarSymb :=
  match Step.splitLvl y.path with
  | some (pre, s, q) =>
      if s = .keep ∧ (VarSymb.root y.rt).ext pre = z then x.ext (.keep :: q)
      else r.inner.ext
        (itemPath ((boxItems l).findIdx (·.1 == ((VarSymb.root y.rt).ext pre).step s)) ++ q)
  | none => y

theorem pullDK_keep {Δ : Ctx} (l : List Entry) (z x r : VarSymb) :
    pullDK (σ := σ) (Δ := Δ) l z x r (.step z .keep) = .ren (.step x .keep) :=
  if_pos rfl

theorem pullDK_at {Δ : Ctx} (l : List Entry) (z x r : VarSymb) :
    pullDK (σ := σ) (Δ := Δ) l z x r (.step (.step z .keep) .at) =
      .ren (.step (.step x .keep) .at) :=
  (if_neg (fun h => by cases h)).trans (if_pos rfl)

theorem pullDK_item {Δ : Ctx} {l : List Entry} {z x r v : VarSymb}
    (hv₁ : v ≠ .step z .keep) (hv₂ : v ≠ .step (.step z .keep) .at)
    (hany : (boxItems l).any (·.1 == v) = true) :
    pullDK (σ := σ) (Δ := Δ) l z x r v =
      .ren (r.inner.ext (itemPath ((boxItems l).findIdx (·.1 == v)))) :=
  (if_neg hv₁).trans ((if_neg hv₂).trans (if_pos hany))

theorem ok_pullDK (hF : ModalSys.Four = true) {Γ : Ctx} {l : List Entry}
    {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia Z))
    (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l))))
    (hk : ModalSys.keepOpt = true) :
    Subst.Ok ((ctxOfE l).diaIn z) (pullDK (σ := σ) (Δ := Γ.diaIn x) l z x r) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  by_cases hv₂ : v = .step (.step z .keep) .at
  · subst hv₂
    obtain ⟨-, -, hzT⟩ := Ctx.diaIn_at hv
    rw [hz] at hzT
    cases hzT
    rw [pullDK_at]
    have := Ctx.ref_diaIn_content hx
    rwa [VarSymb.content_keepOpt hk] at this
  have hb := diaIn_boxIn_of_neK hv hv₂ hk
  by_cases hv₁ : v = .step z .keep
  · subst hv₁
    obtain ⟨-, hzT, -⟩ := Ctx.boxIn_keep hb
    rw [hz] at hzT
    cases hzT
    rw [pullDK_keep]
    exact (Ctx.le_boxIn_diaIn Γ x).ref (Ctx.ref_keep_of' hF hx VarType.keepable_dia)
  have hm := mem_boxItems hb
  have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
  rw [pullDK_item hv₁ hv₂ hany]
  have hlt := findIdx_lt_boxItems hm
  have hT : ((boxItems l)[(boxItems l).findIdx (·.1 == v)]'hlt).2 = T := by
    have e := boxItems_spec hF l _ (List.getElem_mem hlt)
    rw [getElem_findIdx_boxItems hm, hb] at e
    exact (Option.some.inj e).symm
  change (Γ.diaIn x).ref (r.inner.ext (itemPath _)) = some T
  rw [Ctx.ref_ext_ppath _ _ _ (itemPath_ppath _),
    (Ctx.le_boxIn_diaIn Γ x).ref (Ctx.ref_inner hr)]
  change (itemsTy (boxItems l)).walk (itemPath _) = some T
  rw [itemsTy_walk _ _ hlt, hT]

theorem coh_pullDK (hF : ModalSys.Four = true) {Γ : Ctx} {l : List Entry}
    {z x r : VarSymb} {Z : VarType} (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : Γ.ref x = some (.VTypeDia Z))
    (hr : Γ.ref r = some (.VTypeBox (itemsTy (boxItems l))))
    (hk : ModalSys.keepOpt = true) :
    Subst.Coh (pullDIdxK l z x r) ((ctxOfE l).diaIn z)
      (pullDK (σ := σ) (Δ := Γ.diaIn x) l z x r) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, -⟩ := ModalSys.keepOnly_flags hk'
  have hzp := (reach_ppathC inferInstance hz).1
  refine Subst.coh_of (ok_pullDK hF hz hx hr hk) (fun v T _ hv p _ => ?_)
    (hopenT := fun y X w _ hd hw => ?_) (hopenToT := fun y X w _ hd hw => ?_)
  · by_cases hv₂ : v = .step (.step z .keep) .at
    · subst hv₂
      rw [pullDK_at]
      change (VarSymb.step (.step x .keep) .at).ext p =
        pullDIdxK l z x r ((VarSymb.step (.step z .keep) .at).ext p)
      unfold pullDIdxK
      rw [VarSymb.ext_path, VarSymb.ext_rt,
        show (VarSymb.step (.step z .keep) .at).path ++ p = z.path ++ .keep :: .at :: p by
          change ((z.path ++ [.keep]) ++ [.at]) ++ p = _
          simp,
        Step.splitLvl_append hzp rfl (.at :: p)]
      simp only [VarSymb.rt, ← eq_root_ext, and_self, if_true]
      rfl
    by_cases hv₁ : v = .step z .keep
    · subst hv₁
      rw [pullDK_keep]
      change (VarSymb.step x .keep).ext p = pullDIdxK l z x r ((VarSymb.step z .keep).ext p)
      unfold pullDIdxK
      rw [VarSymb.ext_path, VarSymb.ext_rt,
        show (VarSymb.step z .keep).path ++ p = z.path ++ .keep :: p by
          change (z.path ++ [.keep]) ++ p = _
          simp,
        Step.splitLvl_append hzp rfl p]
      simp only [VarSymb.rt, ← eq_root_ext, and_self, if_true]
      rfl
    have hb := diaIn_boxIn_of_neK hv hv₂ hk
    have hm := mem_boxItems hb
    have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    rw [pullDK_item hv₁ hv₂ hany]
    change (r.inner.ext _).ext p = _
    rw [ext_ext]
    obtain ⟨u, s, rfl, hs, hu⟩ : ∃ u s, v = .step u s ∧ s.isProj = false ∧ PPath u.path := by
      match v, hb with
      | .step u .keep, hb =>
          exact ⟨u, .keep, rfl, rfl, (reach_ppathC inferInstance (Ctx.boxIn_keep hb).2.1).1⟩
      | .step u .box, hb =>
          exact ⟨u, .box, rfl, rfl, (reach_ppathC inferInstance (Ctx.boxIn_box hb).2).1⟩
      | .root _, hb => cases hb
      | .step _ .fst, hb => cases hb
      | .step _ .snd, hb => cases hb
      | .step _ .dia, hb => cases hb
      | .step _ .here, hb => cases hb
    have hne : ¬ (s = .keep ∧ (VarSymb.root u.rt).ext u.path = z) := by
      rintro ⟨rfl, hu'⟩
      rw [← eq_root_ext] at hu'
      exact hv₁ (hu' ▸ rfl)
    unfold pullDIdxK
    rw [VarSymb.ext_path, VarSymb.ext_rt,
      show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
        change (u.path ++ [s]) ++ p = _
        simp,
      Step.splitLvl_append hu hs p]
    simp only [VarSymb.rt, if_neg hne]
    simp only [← eq_root_ext]
  · obtain ⟨-, rfl, -⟩ := Ctx.diaIn_at hd
    rw [Subst.at_nonproj _ rfl, pullDK_keep] at hw ⊢
    have hw' : w = .step x .keep := hw.symm
    subst hw'
    rw [pullDK_at]
    rfl
  · obtain ⟨-, rfl, hzX⟩ := Ctx.diaIn_at hd
    rw [Subst.at_nonproj _ rfl, pullDK_keep] at hw
    have hw' : w = .step x .keep := hw.symm
    subst hw'
    rw [hz] at hzX
    cases hzX
    refine ⟨Z, Ctx.witT_of hT hO
      ((Ctx.le_boxIn_diaIn Γ x).ref (Ctx.ref_keep_of' hF hx VarType.keepable_dia)), ?_⟩
    have := Ctx.ref_diaIn_content hx
    rw [VarSymb.content_keepOpt hk] at this
    exact (Ctx.ref_nonproj _ rfl).symm.trans this

/-- ⭐**Keeping a pulled-back view term along the lift edges gives it back** (D-H3) under
    `keepOpt`: with `x` lifted to `η(z)` and `r` to the `□` view tuple, the kept view's
    substitution sends `x.keep.keep` to `η(z).keepE` and `x.keep.keep.at` to its kept identity
    content, both `η` of `z.keep` and `z.keep.at`, so the composite with the pull-back is the
    identity up to η. -/
theorem subst_shift_pullDK (hF : ModalSys.Four = true) (hk : ModalSys.keepOpt = true)
    {l l' : List Entry} {Δ : Ctx}
    (hle : (ctxOfE l).Le Δ) {z x r : VarSymb} {Z : VarType}
    (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) (hx : (ctxOfE l').ref x = some (.VTypeDia Z))
    (hr : (ctxOfE l').ref r = some (.VTypeBox (itemsTy (boxItems l))))
    {ι : VarSymb → VarSymb} (E : Subst σ Δ) (hE : Subst.Ok (ctxOfE l').boxIn E)
    (hcE : Subst.Coh ι (ctxOfE l').boxIn E)
    (hentx : E.at (.step x .keep) = .tm (Term.mono hle (GArrow.etaTerm (σ := σ) l z Z hz).2.2.2))
    (hentr : E.at (.step r .keep) =
      .tm (Term.mono hle (GArrow.boxTuple (σ := σ) hF l).2.2.2))
    {A : VarType} {a : Ann A} (u : Term σ ((ctxOfE l).diaIn z) A a) :
    (⟨_, Term.subst ι E hE hcE (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF ⟨_, hx⟩)
        (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
          (Term.subst (pullDIdxK l z x r) (pullDK l z x r) (ok_pullDK hF hz hx hr hk)
            (coh_pullDK hF hz hx hr hk) u)))⟩ : Σ b, Term σ Δ (.VTypeDia A) b) =
      ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
  have hxk : (ctxOfE l').boxIn.ref (.step x .keep) = some (.VTypeDia Z) :=
    Ctx.ref_keep_of' hF hx VarType.keepable_dia
  have hwz : ι (.step x .keep) = z := by
    have := hcE _ _ hxk [] (by up_free)
    rw [hentx] at this
    exact this.symm
  have C := Ctx.shifts_diaIn_keep hF (ctxOfE l') x
  have hlv := levels_diaIn_ctxOf' hx
  have hzΔ : Δ.ref z = some (.VTypeDia Z) := hle.ref hz
  have hη : E.at (.step x .keep) = .tm (Term.eta z (.VTypeDia Z) hzΔ) := by
    rw [hentx]
    exact congrArg SubE.tm (Term.mono_eta hle z (.VTypeDia Z) hz)
  have key : ∀ (y : VarSymb) (_hy : y = z) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
      (p : Subst.Ok ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y))
      (q : Subst.Coh ι ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y)),
      (⟨_, Term.diatm y P (Term.subst ι (E.dia (.step x .keep) y) p q
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
            (Term.subst (pullDIdxK l z x r) (pullDK l z x r) (ok_pullDK hF hz hx hr hk)
              (coh_pullDK hF hz hx hr hk) u)))⟩ : Σ b, Term σ Δ (.VTypeDia A) b) =
        ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
    intro y hy P p q
    cases hy
    refine sig_diatm ?_
    have okA := Subst.ok_atShift C p
    have cohA := Subst.coh_atShiftT C p q hlv (hat_diaIn_keep hF _ x)
    have hsim : Subst.Sim ((ctxOfE l).diaIn z) (Subst.idS σ (Δ.diaIn z))
        ((pullDK l z x r).comp (Subst.atShift (E.dia (.step x .keep) z)) okA cohA) := by
      refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v T _ hv => ?_
      change SubE.Sim T (.ren v) ((pullDK l z x r v).comp _ okA cohA)
      by_cases hv₂ : v = .step (.step z .keep) .at
      · subst hv₂
        obtain ⟨-, -, hzT⟩ := Ctx.diaIn_at hv
        rw [hz] at hzT
        cases hzT
        rw [pullDK_at]
        change SubE.Sim _ (.ren _) ((Subst.atShift (E.dia (.step x .keep) z)).at _)
        rw [Subst.at_atShift,
          show (VarSymb.step (.step x .keep) .at).shift 0 =
            VarSymb.step (.step (.step x .keep) .keep) .at from rfl,
          Subst.at_nonproj _ rfl]
        change SubE.Sim _ (.ren _) (if h : ModalSys.keepOpt = true ∧
            VarSymb.step (.step x .keep) .keep = VarSymb.step (.step x .keep) .keep then
          (E.at (.step x .keep)).keptAt h.1 z else .hide)
        rw [dif_pos ⟨hk, rfl⟩, hη]
        exact (SubE.Sim.keptAt hk (SubE.Sim.eta_ren z hzΔ) rfl).symm
      have hb := diaIn_boxIn_of_neK hv hv₂ hk
      by_cases hv₁ : v = .step z .keep
      · subst hv₁
        obtain ⟨-, hzT, -⟩ := Ctx.boxIn_keep hb
        rw [hz] at hzT
        cases hzT
        rw [pullDK_keep]
        change SubE.Sim _ (.ren _) ((Subst.atShift (E.dia (.step x .keep) z)).at _)
        rw [Subst.at_atShift,
          show (VarSymb.step x .keep).shift 0 = VarSymb.step (.step x .keep) .keep from rfl,
          Subst.at_nonproj _ rfl]
        change SubE.Sim _ (.ren _)
          ((E.at (.step x .keep)).keepE.mono (Ctx.le_boxIn_diaIn Δ z))
        rw [hη]
        exact (((SubE.Sim.eta_ren z hzΔ).keepE' hF VarType.keepable_dia).mono _).symm
      have hm := mem_boxItems hb
      have hany : (boxItems l).any (·.1 == v) = true :=
        List.any_eq_true.mpr ⟨_, hm, by simp⟩
      have hlt := findIdx_lt_boxItems hm
      rw [pullDK_item hv₁ hv₂ hany]
      change SubE.Sim T (.ren _) ((Subst.atShift (E.dia (.step x .keep) z)).at _)
      rw [Subst.at_atShift, shift_ext_ppath _ (itemPath_ppath _),
        Subst.at_ext_ppath _ _ _ (itemPath_ppath _),
        at_inner_boxTuple_dia hF hle E x z hentr, projs_itemsTm _ _ _ hlt]
      refine SubE.sim_ren_eta' _ (getElem_findIdx_boxItems hm) ?_
      have e := boxItems_spec hF l _ (List.getElem_mem hlt)
      rw [getElem_findIdx_boxItems hm, hb] at e
      exact (Option.some.inj e).symm
    exact (Term.subst_shift C _ p q _ okA cohA (Subst.preShift_atShift _ _) _).trans
      ((Term.subst_comp_sig (pullDK l z x r) _ (Subst.idS σ (Δ.diaIn z))
        (ok_pullDK hF hz hx hr hk) (coh_pullDK hF hz hx hr hk) okA cohA
        (Subst.ok_idS_le (hle.diaIn z)) (Subst.coh_idS_le (hle.diaIn z)) hsim u).trans
        (Term.subst_idS_mono (hle.diaIn z) _ _ u))
  exact key _ hwz _ _ _

/-! ## The `◇`-lift alone: `x` lifted to `z`'s view tuple -/

theorem ref_keep_diaIn (hF : ModalSys.Four = true) {Γ : Ctx} {x : VarSymb} {X : VarType}
    (hx : Γ.ref x = some (.VTypeDia X)) : (Γ.diaIn x).ref (.step x .keep) = some (.VTypeDia X) :=
  (Ctx.le_boxIn_diaIn Γ x).ref (Ctx.ref_keep_of' hF hx VarType.keepable_dia)

/-- ⭐**The pulled-back kept object**: in `x`'s view, `x.keep` mapped by `fst` — under `keepOpt`
    the image of `z`'s identity witness `z.keep` (docs §12.58, A2). -/
noncomputable def keepFst (hF : ModalSys.Four = true) {Γ : Ctx} {x : VarSymb} {Z I : VarType}
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z I))) :
    Σ b, Term σ (Γ.diaIn x) (.VTypeDia Z) b :=
  Canon.applyG (.diaMap .fst)
    (Term.eta (.step x .keep) (.VTypeDia (.VTypeProd Z I)) (ref_keep_diaIn hF hx))

/-- The content's `fst` in `x`'s view. -/
theorem ref_content_fst {Γ : Ctx} {x : VarSymb} {Z I : VarType}
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z I))) :
    (Γ.diaIn x).ref (.step x.content .fst) = some Z :=
  Ctx.ref_fst_of (Ctx.ref_diaIn_content hx)

/-- ⭐**The pull-back of `z`'s view under `keepOpt`**, the `◇`-lift alone: `z.keep ↦` the kept
    object mapped by `fst` (`keepFst`), `z.keep.at ↦ η(x.content.fst)`, the `k`-th other item
    `↦ x.content.snd`'s `k`-th component. -/
noncomputable def pullSK (hF : ModalSys.Four = true) (l : List Entry) (z x : VarSymb)
    {Γ : Ctx} {Z : VarType}
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l))))) :
    Subst σ (Γ.diaIn x) where
  ty v := if v = .step z .keep then .tm (keepFst hF hx).2
  else if v = .step (.step z .keep) .at then
    .tm (Term.eta (.step x.content .fst) Z (ref_content_fst hx))
  else if (boxItems l).any (·.1 == v) then
    .ren (x.content.ext (.snd :: itemPath ((boxItems l).findIdx (·.1 == v))))
  else .hide

/-- Where the pull-back sends annotation indices. -/
noncomputable def pullIdxK (hF : ModalSys.Four = true) (l : List Entry) (z x : VarSymb)
    {Γ : Ctx} {Z : VarType}
    (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    (y : VarSymb) : VarSymb :=
  match Step.splitLvl y.path with
  | some (pre, s, q) =>
      if s = .keep ∧ (VarSymb.root y.rt).ext pre = z then (keepFst (σ := σ) hF hx).1.idxAt q
      else x.content.ext (.snd ::
        (itemPath ((boxItems l).findIdx (·.1 == ((VarSymb.root y.rt).ext pre).step s)) ++ q))
  | none => y

section PullSK

variable (hF : ModalSys.Four = true) {l : List Entry} {z x : VarSymb} {Γ : Ctx} {Z : VarType}
  (hx : Γ.ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))

theorem pullSK_keep :
    pullSK (σ := σ) hF l z x hx (.step z .keep) = .tm (keepFst hF hx).2 :=
  if_pos rfl

theorem pullSK_at :
    pullSK (σ := σ) hF l z x hx (.step (.step z .keep) .at) =
      .tm (Term.eta (.step x.content .fst) Z (ref_content_fst hx)) :=
  (if_neg (fun h => by cases h)).trans (if_pos rfl)

theorem pullSK_item {v : VarSymb} (hv₁ : v ≠ .step z .keep)
    (hv₂ : v ≠ .step (.step z .keep) .at) (hany : (boxItems l).any (·.1 == v) = true) :
    pullSK (σ := σ) hF l z x hx v =
      .ren (x.content.ext (.snd :: itemPath ((boxItems l).findIdx (·.1 == v)))) :=
  (if_neg hv₁).trans ((if_neg hv₂).trans (if_pos hany))

/-- The kept object mapped by `fst`, spelled out. -/
theorem keepFst_eq :
    keepFst (σ := σ) hF hx = ⟨_, Term.diatm (.step x .keep) ⟨_, ref_keep_diaIn hF hx⟩
      (Term.eta (.step (VarSymb.content (.step x .keep)) .fst) Z
        (Ctx.ref_fst_of (Ctx.ref_diaIn_content (ref_keep_diaIn hF hx))))⟩ := rfl

/-- ⭐**The identity body of the pulled-back kept object** is the pulled-back identity content: the
    `fst` of `x.keep.keep.at` collapses to the `fst` of `x.keep.at = x.content`. -/
theorem atBody_keepFst (hk : ModalSys.keepOpt = true) :
    (SubE.tm (keepFst (σ := σ) hF hx).2).atBody (.step x .keep) =
      (SubE.tm (Term.eta (.step x.content .fst) Z (ref_content_fst hx))).mono
        (Ctx.le_optInT (Γ.diaIn x) (.step x .keep)) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, -⟩ := ModalSys.keepOnly_flags hk'
  rw [keepFst_eq]
  change (if h : ModalSys.T = true ∧ ModalSys.Opt = true ∧ VarSymb.step x .keep = .step x .keep
    then SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' h ⟨_, ref_keep_diaIn hF hx⟩)
      (Term.eta (.step (VarSymb.content (.step x .keep)) .fst) Z _)) else .hide) =
    SubE.tm (Term.mono _ (Term.eta _ Z _))
  rw [dif_pos ⟨hT, hO, rfl⟩, Term.mono_eta]
  refine SubE.tm_eq_of_sig ((Term.collapse_eta _ _ Z _).trans (Term.eta_congr ?_ Z _ _))
  rw [VarSymb.collapse_proj rfl, VarSymb.collapse_content_zero_opt hO, VarSymb.content_keepOpt hk]

theorem ok_pullSK (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) (hk : ModalSys.keepOpt = true) :
    Subst.Ok ((ctxOfE l).diaIn z) (pullSK (σ := σ) hF l z x hx) := by
  refine ⟨fun v T _ hv => ?_, by wit_triv⟩
  by_cases hv₂ : v = .step (.step z .keep) .at
  · subst hv₂
    obtain ⟨-, -, hzT⟩ := Ctx.diaIn_at hv
    rw [hz] at hzT
    cases hzT
    rw [pullSK_at]
    rfl
  have hb := diaIn_boxIn_of_neK hv hv₂ hk
  by_cases hv₁ : v = .step z .keep
  · subst hv₁
    obtain ⟨-, hzT, -⟩ := Ctx.boxIn_keep hb
    rw [hz] at hzT
    cases hzT
    rw [pullSK_keep]
    rfl
  have hm := mem_boxItems hb
  have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
  rw [pullSK_item hF hx hv₁ hv₂ hany]
  have hlt := findIdx_lt_boxItems hm
  have hT : ((boxItems l)[(boxItems l).findIdx (·.1 == v)]'hlt).2 = T := by
    have e := boxItems_spec hF l _ (List.getElem_mem hlt)
    rw [getElem_findIdx_boxItems hm, hb] at e
    exact (Option.some.inj e).symm
  change (Γ.diaIn x).ref (x.content.ext (.snd :: itemPath _)) = some T
  rw [Ctx.ref_ext_ppath _ _ _ (fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl)
    (itemPath_ppath _ s)), Ctx.ref_diaIn_content hx]
  change (itemsTy (boxItems l)).walk (itemPath _) = some T
  rw [itemsTy_walk _ _ hlt, hT]

theorem coh_pullSK (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) (hk : ModalSys.keepOpt = true) :
    Subst.Coh (pullIdxK (σ := σ) hF l z x hx) ((ctxOfE l).diaIn z)
      (pullSK (σ := σ) hF l z x hx) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, -⟩ := ModalSys.keepOnly_flags hk'
  have hzp := (reach_ppathC inferInstance hz).1
  have hidx : (SubE.tm (keepFst (σ := σ) hF hx).2).idxAlong [] = .step x .keep := rfl
  have hok : (SubE.tm (keepFst (σ := σ) hF hx).2).OkRef (.VTypeDia Z) := rfl
  have hkz : ∀ p, pullIdxK (σ := σ) hF l z x hx ((VarSymb.step z .keep).ext p) =
      (keepFst (σ := σ) hF hx).1.idxAt p := by
    intro p
    unfold pullIdxK
    rw [VarSymb.ext_path, VarSymb.ext_rt,
      show (VarSymb.step z .keep).path ++ p = z.path ++ .keep :: p by
        change (z.path ++ [.keep]) ++ p = _
        simp,
      Step.splitLvl_append hzp rfl p]
    simp only [VarSymb.rt, ← eq_root_ext, and_self, if_true]
  refine Subst.coh_of (ok_pullSK hF hx hz hk) (fun v T _ hv p _ => ?_)
    (hopenT := fun y X w _ hd hw => ?_) (hopenToT := fun y X w _ hd hw => ?_)
  · by_cases hv₂ : v = .step (.step z .keep) .at
    · subst hv₂
      rw [pullSK_at]
      change _ = pullIdxK (σ := σ) hF l z x hx ((VarSymb.step z .keep).ext (.at :: p))
      rw [hkz]
      have := SubE.idxAlong_atBody (σ := σ) hT hO p hok hidx
      rw [atBody_keepFst hF hx hk] at this
      exact this
    by_cases hv₁ : v = .step z .keep
    · subst hv₁
      rw [pullSK_keep, hkz]
      rfl
    have hb := diaIn_boxIn_of_neK hv hv₂ hk
    have hm := mem_boxItems hb
    have hany : (boxItems l).any (·.1 == v) = true := List.any_eq_true.mpr ⟨_, hm, by simp⟩
    rw [pullSK_item hF hx hv₁ hv₂ hany]
    change (x.content.ext _).ext p = _
    rw [ext_ext]
    obtain ⟨u, s, rfl, hs, hu⟩ : ∃ u s, v = .step u s ∧ s.isProj = false ∧ PPath u.path := by
      match v, hb with
      | .step u .keep, hb =>
          exact ⟨u, .keep, rfl, rfl, (reach_ppathC inferInstance (Ctx.boxIn_keep hb).2.1).1⟩
      | .step u .box, hb =>
          exact ⟨u, .box, rfl, rfl, (reach_ppathC inferInstance (Ctx.boxIn_box hb).2).1⟩
      | .root _, hb => cases hb
      | .step _ .fst, hb => cases hb
      | .step _ .snd, hb => cases hb
      | .step _ .dia, hb => cases hb
      | .step _ .here, hb => cases hb
    have hne : ¬ (s = .keep ∧ (VarSymb.root u.rt).ext u.path = z) := by
      rintro ⟨rfl, hu'⟩
      rw [← eq_root_ext] at hu'
      exact hv₁ (hu' ▸ rfl)
    unfold pullIdxK
    rw [VarSymb.ext_path, VarSymb.ext_rt,
      show (VarSymb.step u s).path ++ p = u.path ++ s :: p by
        change (u.path ++ [s]) ++ p = _
        simp,
      Step.splitLvl_append hu hs p]
    simp only [VarSymb.rt, if_neg hne]
    simp only [← eq_root_ext, List.cons_append]
  · obtain ⟨-, rfl, -⟩ := Ctx.diaIn_at hd
    rw [Subst.at_nonproj _ rfl, pullSK_keep] at hw ⊢
    have hw' : w = .step x .keep := hw.symm
    subst hw'
    rw [pullSK_at]
    exact (atBody_keepFst hF hx hk).symm
  · obtain ⟨-, rfl, -⟩ := Ctx.diaIn_at hd
    rw [Subst.at_nonproj _ rfl, pullSK_keep] at hw
    have hw' : w = .step x .keep := hw.symm
    subst hw'
    refine ⟨_, Ctx.witT_of hT hO (ref_keep_diaIn hF hx), ?_⟩
    have := Ctx.ref_diaIn_content hx
    rw [VarSymb.content_keepOpt hk] at this
    exact (Ctx.ref_nonproj _ rfl).symm.trans this

end PullSK

/-! ## Keeping the pulled-back view along the view tuple's edge -/

theorem sig_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') {T : VarType} {p q : Σ b, Term σ Γ T b}
    (e : p = q) : (⟨_, Term.mono h p.2⟩ : Σ b, Term σ Γ' T b) = ⟨_, Term.mono h q.2⟩ := by
  subst e
  rfl

theorem applyG_sig {A B : VarType} (g : GFunc σ A B) {Γ : Ctx} {a b : Ann A}
    {s : Term σ Γ A a} {t : Term σ Γ A b} (e : (⟨a, s⟩ : Σ c, Term σ Γ A c) = ⟨b, t⟩) :
    Canon.applyG g s = Canon.applyG g t := by
  cases e
  rfl

/-- `fst` of a weakened, shifted, weakened pair whose first component is an η-expansion. -/
theorem sig_fst_mono_shift_mono {Γ₁ Γ₂ Γ₃ Γ₄ : Ctx} (B : Γ₁.Le Γ₂) (C : Ctx.Shifts 0 Γ₂ Γ₃)
    (A : Γ₃.Le Γ₄) {Z Y : VarType} {b : Ann Y} (w : VarSymb) (h : Γ₁.ref w = some Z)
    (t : Term σ Γ₁ Y b) :
    (⟨_, (Canon.applyG GFunc.fst
        (Term.mono A (Term.shift C (Term.mono B (Term.pair (Term.eta w Z h) t))))).2⟩ :
        Σ c, Term σ Γ₄ Z c) =
      ⟨_, Term.eta (w.shift 0) Z (A.ref (C.ty _ _ (B.ref h)))⟩ := by
  change (⟨_, Term.mono A (Term.shift C (Term.mono B (Term.eta w Z h)))⟩ : Σ c, Term σ Γ₄ Z c) = _
  rw [Term.mono_eta]
  refine (sig_mono A (Term.shift_eta C w Z _)).trans ?_
  change (⟨_, Term.mono A (Term.eta (w.shift 0) Z _)⟩ : Σ c, Term σ Γ₄ Z c) = _
  rw [Term.mono_eta]

/-- The edge's entry at the identity content of a root lifted to a view tuple, inside the kept
    view: the tuple's body. -/
theorem at_keep_at_viewTupleK (hF : ModalSys.Four = true) (hk : ModalSys.keepOpt = true)
    {l : List Entry} {Δ : Ctx}
    (hle : (ctxOfE l).Le Δ) {z x : VarSymb} {Z : VarType}
    (hz : (ctxOfE l).ref z = some (.VTypeDia Z)) (E : Subst σ Δ)
    (hent : E.at (.step x .keep) =
      .tm (Term.mono hle (GArrow.viewTupleK (σ := σ) hF l z Z hz).2.2.2)) :
    (E.dia (.step x .keep) z).at (.step (.step (.step x .keep) .keep) .at) =
      .tm (.pair (Term.eta z.content Z (Ctx.ref_diaIn_content (hle.ref hz)))
        (itemsTm (σ := σ) (boxItems l) fun e he =>
          (hle.diaIn z).ref ((Ctx.le_boxIn_diaIn _ z).ref (boxItems_ref hF l e he))).2) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, -⟩ := ModalSys.keepOnly_flags hk'
  rw [Subst.at_nonproj _ rfl]
  change (if h : ModalSys.keepOpt = true ∧
      VarSymb.step (.step x .keep) .keep = VarSymb.step (.step x .keep) .keep then
    (E.at (.step x .keep)).keptAt h.1 z else .hide) = _
  rw [dif_pos ⟨hk, rfl⟩, hent]
  unfold SubE.keptAt
  change ((SubE.tm (Term.diatm z ⟨Z, hle.ref hz⟩ (Term.mono (hle.diaIn z) _))).keepE.atBody
    (.step z .keep)).mono _ = _
  rw [SubE.keepE_dia _ _ _ hF]
  change (if h : ModalSys.T = true ∧ ModalSys.Opt = true ∧ VarSymb.step z .keep = .step z .keep
    then SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' h
      (Ctx.exists_keep_dia hF ⟨Z, hle.ref hz⟩)) (Term.shift _ _))
    else .hide).mono _ = _
  rw [dif_pos ⟨hT, hO, rfl⟩]
  change SubE.tm (Term.mono _ _) = _
  refine SubE.tm_of_sig ?_
  have e := Term.collapse_shift_same (Ctx.shifts_diaIn_keep hF Δ z)
    (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ (Ctx.exists_keep_dia hF ⟨Z, hle.ref hz⟩))
    (Ctx.le_diaIn_optInT hk Δ z) (Ctx.shiftCollapseId_keepOpt hk Δ z)
    (Term.mono (hle.diaIn z) (Term.pair (Term.eta z.content Z (Ctx.ref_diaIn_content hz))
      (Term.mono (Ctx.le_boxIn_diaIn _ z) (itemsTm (σ := σ) (boxItems l) (boxItems_ref hF l)).2)))
  refine (sig_mono (Ctx.le_optInT_diaIn hk Δ z) e).trans ?_
  change (⟨_, Term.pair (Term.mono _ (Term.mono _ (Term.mono _ (Term.eta _ Z _))))
    (Term.mono _ (Term.mono _ (Term.mono _ (Term.mono _ _))))⟩ : Σ b, Term σ _ _ b) = _
  rw [Term.mono_eta, Term.mono_eta, Term.mono_eta, Term.mono_mono, Term.mono_mono,
    Term.mono_mono]
  exact sig_pair rfl (mono_itemsTm _ _ _ _)

/-- ⭐**Keeping a pulled-back view term along a view tuple's edge gives it back** under `keepOpt`
    (the `◇`-lift alone): the edge sends `x.keep` to `z`'s view tuple; read at the shifted
    pull-back, `z.keep`'s image `◇_{x.keep}(x.keep.keep.at.fst)` becomes `η(z.keep)`, the identity
    content `η(x.content.fst)` becomes `η(z.keep.at)`, and each item its η-expansion. -/
theorem subst_shift_pullSK (hF : ModalSys.Four = true) (hk : ModalSys.keepOpt = true)
    {l l' : List Entry} {Δ : Ctx}
    (hle : (ctxOfE l).Le Δ) {z x : VarSymb} {Z : VarType}
    (hz : (ctxOfE l).ref z = some (.VTypeDia Z))
    (hx : (ctxOfE l').ref x = some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))))
    {ι : VarSymb → VarSymb} (E : Subst σ Δ) (hE : Subst.Ok (ctxOfE l').boxIn E)
    (hcE : Subst.Coh ι (ctxOfE l').boxIn E)
    (hent : E.at (.step x .keep) =
      .tm (Term.mono hle (GArrow.viewTupleK (σ := σ) hF l z Z hz).2.2.2))
    {A : VarType} {a : Ann A} (u : Term σ ((ctxOfE l).diaIn z) A a) :
    (⟨_, Term.subst ι E hE hcE (Term.diatm (.step x .keep) (Ctx.exists_keep_dia hF ⟨_, hx⟩)
        (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
          (Term.subst (pullIdxK hF l z x hx) (pullSK hF l z x hx) (ok_pullSK hF hx hz hk)
            (coh_pullSK hF hx hz hk) u)))⟩ : Σ b, Term σ Δ (.VTypeDia A) b) =
      ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
  have hxk : (ctxOfE l').boxIn.ref (.step x .keep) =
      some (.VTypeDia (.VTypeProd Z (itemsTy (boxItems l)))) :=
    Ctx.ref_keep_of' hF hx VarType.keepable_dia
  have hwz : ι (.step x .keep) = z := by
    have := hcE _ _ hxk [] (by up_free)
    rw [hent] at this
    exact this.symm
  have C := Ctx.shifts_diaIn_keep hF (ctxOfE l') x
  have hlv := levels_diaIn_ctxOf' hx
  have hzΔ : Δ.ref z = some (.VTypeDia Z) := hle.ref hz
  have key : ∀ (y : VarSymb) (_hy : y = z) (P : ∃ Y, Δ.ref y = some (.VTypeDia Y))
      (p : Subst.Ok ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y))
      (q : Subst.Coh ι ((ctxOfE l').boxIn.diaIn (.step x .keep)) (E.dia (.step x .keep) y)),
      (⟨_, Term.diatm y P (Term.subst ι (E.dia (.step x .keep) y) p q
          (Term.shift (Ctx.shifts_diaIn_keep hF (ctxOfE l') x)
            (Term.subst (pullIdxK hF l z x hx) (pullSK hF l z x hx) (ok_pullSK hF hx hz hk)
              (coh_pullSK hF hx hz hk) u)))⟩ : Σ b, Term σ Δ (.VTypeDia A) b) =
        ⟨_, Term.mono hle (Term.diatm z ⟨Z, hz⟩ u)⟩ := by
    intro y hy P p q
    cases hy
    refine sig_diatm ?_
    have okA := Subst.ok_atShift C p
    have cohA := Subst.coh_atShiftT C p q hlv (hat_diaIn_keep hF _ x)
    have hcont : ∀ (q' : List Step), PPath q' →
        (Subst.atShift (E.dia (.step x .keep) z)).at (x.content.ext (.fst :: q')) =
          (SubE.tm (Term.eta z.content Z (Ctx.ref_diaIn_content hzΔ))).projs q' := by
      intro q' hq'
      have hq : PPath (.fst :: q') :=
        fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl) (hq' s)
      rw [Subst.at_atShift, VarSymb.content_keepOpt hk, shift_ext_ppath _ hq,
        show (VarSymb.step (.step x .keep) .at).shift 0 =
          VarSymb.step (.step (.step x .keep) .keep) .at from rfl,
        Subst.at_ext_ppath _ _ _ hq, at_keep_at_viewTupleK hF hk hle hz E hent]
      rfl
    have hsim : Subst.Sim ((ctxOfE l).diaIn z) (Subst.idS σ (Δ.diaIn z))
        ((pullSK hF l z x hx).comp (Subst.atShift (E.dia (.step x .keep) z)) okA cohA) := by
      refine Subst.sim_of (hwit := fun _ _ _ _ => by wit_refl) fun v T _ hv => ?_
      change SubE.Sim T (.ren v) ((pullSK hF l z x hx v).comp _ okA cohA)
      by_cases hv₂ : v = .step (.step z .keep) .at
      · subst hv₂
        obtain ⟨-, -, hzT⟩ := Ctx.diaIn_at hv
        rw [hz] at hzT
        cases hzT
        rw [pullSK_at]
        change SubE.Sim _ (.ren _) (SubE.tm (Term.subst _ _ okA cohA (Term.eta _ _ _)))
        rw [SubE.tm_eq_of_sig (Term.subst_eta_tm _ okA cohA _ (.step x.content .fst) _ _
          (hcont [] (fun _ h => nomatch h)))]
        exact SubE.sim_ren_eta' _ (VarSymb.content_keepOpt hk) rfl
      have hb := diaIn_boxIn_of_neK hv hv₂ hk
      by_cases hv₁ : v = .step z .keep
      · subst hv₁
        obtain ⟨-, hzT, -⟩ := Ctx.boxIn_keep hb
        rw [hz] at hzT
        cases hzT
        rw [pullSK_keep]
        change SubE.Sim _ (.ren _) (SubE.tm (Term.subst _ _ okA cohA (keepFst hF hx).2))
        have hΨ : (Subst.atShift (E.dia (.step x .keep) z)).at (.step x .keep) =
            .tm (Term.mono (Ctx.le_boxIn_diaIn Δ z)
              (Term.diatm (.step z .keep) (Ctx.exists_keep_dia hF ⟨Z, hzΔ⟩)
                (Term.shift (Ctx.shifts_diaIn_keep hF Δ z) (Term.mono (hle.diaIn z)
                  (Term.pair (Term.eta z.content Z (Ctx.ref_diaIn_content hz))
                    (Term.mono (Ctx.le_boxIn_diaIn _ z)
                      (itemsTm (σ := σ) (boxItems l) (boxItems_ref hF l)).2)))))) := by
          rw [Subst.at_atShift,
            show (VarSymb.step x .keep).shift 0 = VarSymb.step (.step x .keep) .keep from rfl,
            Subst.at_nonproj _ rfl]
          change (E.at (.step x .keep)).keepE.mono (Ctx.le_boxIn_diaIn Δ z) = _
          rw [hent]
          change (SubE.tm (Term.diatm z ⟨Z, hzΔ⟩ (Term.mono (hle.diaIn z) _))).keepE.mono _ = _
          rw [SubE.keepE_dia _ _ _ hF]
          rfl
        have h₁ := (Canon.applyG_subst (.diaMap .fst) _ okA cohA
          (Term.eta (.step x .keep) _ (ref_keep_diaIn hF hx))).symm.trans
          (applyG_sig (.diaMap .fst) (Term.subst_eta_tm _ okA cohA _ _ _ _ hΨ))
        rw [keepFst, SubE.tm_eq_of_sig h₁]
        have hzk : (Δ.diaIn z).ref (.step z .keep) = some (.VTypeDia Z) := ref_keep_diaIn hF hzΔ
        have hc : z.content.shift 0 = VarSymb.content (.step z .keep) := by
          rw [VarSymb.content_keepOpt hk, VarSymb.content_keepOpt hk]
          rfl
        convert SubE.Sim.ren_eta (σ := σ) (.step z .keep) hzk using 1
        exact SubE.tm_eq_of_sig (sig_diatm ((sig_fst_mono_shift_mono _ _ _ _ _ _).trans
          (Term.eta_congr hc Z _ _)))
      have hm := mem_boxItems hb
      have hany : (boxItems l).any (·.1 == v) = true :=
        List.any_eq_true.mpr ⟨_, hm, by simp⟩
      have hlt := findIdx_lt_boxItems hm
      rw [pullSK_item hF hx hv₁ hv₂ hany]
      change SubE.Sim T (.ren _) ((Subst.atShift (E.dia (.step x .keep) z)).at _)
      have hq : PPath (.snd :: itemPath ((boxItems l).findIdx (·.1 == v))) :=
        fun s hs => (List.mem_cons.mp hs).elim (fun e => e ▸ rfl) (itemPath_ppath _ s)
      rw [Subst.at_atShift, VarSymb.content_keepOpt hk, shift_ext_ppath _ hq,
        show (VarSymb.step (.step x .keep) .at).shift 0 =
          VarSymb.step (.step (.step x .keep) .keep) .at from rfl,
        Subst.at_ext_ppath _ _ _ hq, at_keep_at_viewTupleK hF hk hle hz E hent]
      change SubE.Sim T (.ren v) ((SubE.tm (itemsTm (σ := σ) (boxItems l) _).2).projs
        (itemPath _))
      rw [projs_itemsTm _ _ _ hlt]
      refine SubE.sim_ren_eta' _ (getElem_findIdx_boxItems hm) ?_
      have e := boxItems_spec hF l _ (List.getElem_mem hlt)
      rw [getElem_findIdx_boxItems hm, hb] at e
      exact (Option.some.inj e).symm
    exact (Term.subst_shift C _ p q _ okA cohA (Subst.preShift_atShift _ _) _).trans
      ((Term.subst_comp_sig (pullSK hF l z x hx) _ (Subst.idS σ (Δ.diaIn z))
        (ok_pullSK hF hx hz hk) (coh_pullSK hF hx hz hk) okA cohA
        (Subst.ok_idS_le (hle.diaIn z)) (Subst.coh_idS_le (hle.diaIn z)) hsim u).trans
        (Term.subst_idS_mono (hle.diaIn z) _ _ u))
  exact key _ hwz _ _ _

end GArrow

end V12M
