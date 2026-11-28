import QML.QML_v12m_SubstComp

/-!
# QML v12m — weakening substituted formulas

* `mono_subst`: weakening a substituted formula is substituting the weakened entries.
-/

namespace V12M

variable [ModalSys]

theorem SubE.toWit_mono {σ : Signature} {Δ Δ' : Ctx} (h : Δ.Le Δ') :
    ∀ e : SubE σ Δ, (e.mono h).toWit = e.toWit.mono h.boxIn
  | .ren _ => rfl
  | .hide => rfl
  | .tm (.diatm z hz b) => by
      change (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then _ else WitE.hide) =
        WitE.mono h.boxIn (if hO : ModalSys.Opt = true ∧ ModalSys.keepOpt = false then _
          else WitE.hide)
      split_ifs with hO
      · change WitE.tm z _ = WitE.tm z _
        rw [Term.mono_mono, Term.mono_mono]
      · rfl
  | .tm (.var _ _) => rfl
  | .tm (.func _) => rfl
  | .tm .unit => rfl
  | .tm (.pair _ _) => rfl
  | .tm (.boxtm _) => rfl

/-- A home inclusion is an inclusion of contexts. -/
theorem Ctx.HomeIncl.le {H H' : Ctx} (hi : Ctx.HomeIncl H (some H')) : H.Le H' :=
  let ⟨a, b, c⟩ := Ctx.HomeIncl.some_iff.mp hi
  ⟨a, b, fun _ => c⟩

/-- A home level weakened. -/
def SubstLevel.mono {σ : Signature} {H H' : Ctx} (l : SubstLevel σ H) (h : H.Le H') :
    SubstLevel σ H' :=
  ⟨fun v => (l.ty v).mono h, fun y => (l.wit y).mono h⟩

/-- Homes above a home `H` weakened along a home inclusion, level by level. -/
def SubstStack.monoC {σ : Signature} : (H : Ctx) → {o' : Option Ctx} → Ctx.HomeIncl H o' →
    SubstStack σ (some H) → SubstStack σ o'
  | _, none, _, _ => PUnit.unit
  | ⟨_, _, _, _, none, _⟩, some H', hi, st =>
      SubstStack.push (st.top.map fun l => l.mono (Ctx.HomeIncl.le hi))
        (SubstStack.absent σ H'.home)
  | ⟨_, _, _, _, some H₂, _⟩, some _, hi, st =>
      SubstStack.push (st.top.map fun l => l.mono (Ctx.HomeIncl.le hi))
        (SubstStack.monoC H₂ (Ctx.HomeIncl.some_iff.mp hi).2.2 st.rest)
termination_by structural H => H

/-- ⭐**A substitution's homes weakened** along a target inclusion (`HomeRel`'s form): absent
    where there was no home. -/
def SubstStack.monoO {σ : Signature} : (o : Option Ctx) → {o' : Option Ctx} →
    (match o with | none => True | some H => Ctx.HomeIncl H o') → SubstStack σ o → SubstStack σ o'
  | none, o', _, _ => SubstStack.absent σ o'
  | some H, _, hi, st => SubstStack.monoC H hi st

namespace Subst

variable {σ : Signature} {Δ Δ' : Ctx}

/-- Weaken every entry, and the homes level by level (docs §12.67, 3g part 7). -/
def mono (θ : Subst σ Δ) (h : Δ.Le Δ') : Subst σ Δ' where
  ty v := (θ v).mono h
  wit y := (θ.wit y).mono h
  home hU := SubstStack.monoO Δ.home (h.home hU) (θ.home hU)

instance noOptVal_mono (θ : Subst σ Δ) [hθ : θ.NoOptVal] (h : Δ.Le Δ') : (θ.mono h).NoOptVal :=
  ⟨fun y => WitE.noOpt_mono _ (hθ.noOpt y)⟩

theorem at_mono (θ : Subst σ Δ) (h : Δ.Le Δ') : ∀ v, (θ.mono h).at v = (θ.at v).mono h
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((θ.mono h).at v).proj s else (θ.mono h) (.step v s)) =
        SubE.mono h (if s.isStruct then (θ.at v).proj s else θ (.step v s))
      rw [at_mono θ h v]
      split_ifs
      · exact SubE.proj_mono h _ s
      · rfl

theorem mono_apply (θ : Subst σ Δ) (h : Δ.Le Δ') (v : VarSymb) :
    θ.mono h v = (θ v).mono h :=
  rfl

theorem ok_mono {Γ : Ctx} {θ : Subst σ Δ} (hθ : Ok Γ θ) (h : Δ.Le Δ') : Ok Γ (θ.mono h) :=
  ⟨fun v T hlp hv => SubE.okRef_mono h (hθ v T hlp hv),
    fun hO y X hy => WitE.okW_mono h (hθ.wit hO y X hy)⟩

theorem cohL_mono {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : CohL ι Γ θ)
    (h : Δ.Le Δ') : CohL ι Γ (θ.mono h) := by
  refine ⟨fun v T hv p _ => ?_, fun hO y X hy p hp _ => ?_, fun hO y X z hy hyd hz =>
      ?_,
    fun hO y X z hy hyd hz hwt => ?_,
    fun y X z hy hyd hz => openedT_of_mono h hc hy hyd (at_mono θ h y) rfl hz,
    fun y X z hy hyd hz => ?_⟩
  · rw [at_mono, SubE.idxAlong_mono]
    exact hc.ty v T hv p (by up_free)
  · rw [show (θ.mono h).wit y = (θ.wit y).mono h from rfl, WitE.idxAlong_mono]
    exact hc.wit hO y X hy p (by rw [← WitE.lands_mono h]; exact hp) (by up_free)
  · rw [show (θ.mono h).wit y = (θ.wit y).mono h from rfl] at hz ⊢
    rw [WitE.idxAlong_mono] at hz
    rw [show (θ.mono h) (.step y .dia) = (θ (.step y .dia)).mono h from rfl,
      ← WitE.optBody_mono, ← hc.opened hO y X z hy hyd hz]
    simp only [SubE.mono_mono]
  · rw [show (θ.mono h).wit y = (θ.wit y).mono h from rfl, WitE.idxAlong_mono] at hz
    rw [show (θ.mono h).wit y = (θ.wit y).mono h from rfl, WitE.isWit_mono] at hwt
    obtain ⟨Z, hZ, hZd⟩ := hc.openedTo hO y X z hy hyd hz hwt
    exact ⟨Z, h.wit _ _ hZ, h.ty _ _ hZd⟩
  · rw [at_mono, SubE.idxAlong_mono] at hz
    obtain ⟨Z, hZ, hZd⟩ := hc.openedToT y X z hy hyd hz
    exact ⟨Z, h.witT hZ, h.ty _ _ hZd⟩

/-- ⭐**Homes that fit, weakened, fit**: each level weakened along the home inclusion. -/
theorem homesFitC_monoC : (G H : Ctx) → {o' : Option Ctx} → (hi : Ctx.HomeIncl H o') →
    (st : SubstStack σ (some H)) → HomesFitC G (some H) st →
      HomesFitC G o' (SubstStack.monoC H hi st)
  | G, _, none, _, _, _ => by rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, oH, _⟩, some H', hi, st, hf => by
      rcases oH with _ | H₂
      all_goals
        revert hf
        simp only [HomesFitC, SubstStack.monoC, SubstStack.top_push]
        generalize st.top = t
        cases t with
        | none => intro _; trivial
        | some l =>
            intro hf
            obtain ⟨ι', ho, hc⟩ := hf
            exact ⟨ι', ⟨(ok_mono ho (Ctx.HomeIncl.le hi)).ty,
              (ok_mono ho (Ctx.HomeIncl.le hi)).wit⟩,
              CohL.congr (θ := (st.toSubst l).mono (Ctx.HomeIncl.le hi)) rfl rfl
                (cohL_mono hc (Ctx.HomeIncl.le hi))⟩
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, none, _⟩, some H', hi, st, hf => by
      revert hf
      simp only [HomesFitC, SubstStack.monoC, SubstStack.top_push, SubstStack.rest_push]
      generalize st.top = t
      cases t with
      | none => intro _; trivial
      | some l =>
          intro hf
          obtain ⟨⟨ι', ho, hc⟩, -⟩ := hf
          exact ⟨⟨ι', ⟨(ok_mono ho (Ctx.HomeIncl.le hi)).ty,
            (ok_mono ho (Ctx.HomeIncl.le hi)).wit⟩,
            CohL.congr (θ := (st.toSubst l).mono (Ctx.HomeIncl.le hi)) rfl rfl
              (cohL_mono hc (Ctx.HomeIncl.le hi))⟩, homesFitC_absent G₀ _⟩
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, some H₂, _⟩, some H', hi, st, hf => by
      revert hf
      simp only [HomesFitC, SubstStack.monoC, SubstStack.top_push, SubstStack.rest_push]
      generalize st.top = t
      cases t with
      | none => intro _; trivial
      | some l =>
          intro hf
          obtain ⟨⟨ι', ho, hc⟩, hr⟩ := hf
          exact ⟨⟨ι', ⟨(ok_mono ho (Ctx.HomeIncl.le hi)).ty,
            (ok_mono ho (Ctx.HomeIncl.le hi)).wit⟩,
            CohL.congr (θ := (st.toSubst l).mono (Ctx.HomeIncl.le hi)) rfl rfl
              (cohL_mono hc (Ctx.HomeIncl.le hi))⟩,
            homesFitC_monoC G₀ H₂ (Ctx.HomeIncl.some_iff.mp hi).2.2 st.rest hr⟩
termination_by structural G => G

/-- Homes that fit, weakened along the target's inclusion, fit. -/
theorem homesFit_mono {Γ : Ctx} {θ : Subst σ Δ} (hf : HomesFit Γ θ) (h : Δ.Le Δ') :
    HomesFit Γ (θ.mono h) := by
  intro hU
  have hf' := hf hU
  have hi := h.home hU
  revert hf'
  change (match Γ.home with | none => True | some G => HomesFitC G Δ.home (θ.home hU)) →
    (match Γ.home with
      | none => True
      | some G => HomesFitC G Δ'.home (SubstStack.monoO Δ.home hi (θ.home hU)))
  cases Γ.home with
  | none => intro _; trivial
  | some G =>
      intro hf'
      revert hi hf'
      generalize θ.home hU = st
      revert st
      unfold Ctx.HomeRel
      cases Δ.home with
      | none => intro _ _ _; exact homesFitC_absent G _
      | some H => intro st hi hf'; exact homesFitC_monoC G H hi st hf'

theorem coh_mono {ι : VarSymb → VarSymb} {Γ : Ctx} {θ : Subst σ Δ} (hc : Coh ι Γ θ)
    (h : Δ.Le Δ') : Coh ι Γ (θ.mono h) :=
  ⟨cohL_mono hc.toCohL h, homesFit_mono hc.home h⟩

theorem sim_box_mono {Γ : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ') :
    Sim Γ.boxIn (θ.box.mono h.boxIn) ((θ.mono h).box) := by
  refine sim_of ?_ fun _ y X _ => by
    change WitE.Sim X (WitE.mono h.boxIn (θ.at y).toWit) ((θ.mono h).at y).toWit
    rw [at_mono, SubE.toWit_mono]
    exact .refl _
  intro v T _ hv
  match v with
  | .step u .box =>
      change SubE.Sim T (((θ.at u).unbox).mono h.boxIn) ((θ.mono h).at u).unbox
      rw [at_mono, SubE.unbox_mono]
      exact .refl _
  | .step u .keep =>
      change SubE.Sim T (((θ.at u).keepE).mono h.boxIn) ((θ.mono h).at u).keepE
      rw [at_mono, SubE.keepE_mono]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- Entering `□` and weakening commute on the homes: the pushed level weakened, and the homes
    above it weakened alike. -/
theorem box_mono_home (θ : Subst σ Δ) (h : Δ.Le Δ') (hU : ModalSys.upOn = true) :
    (θ.box.mono h.boxIn).home hU = ((θ.mono h).box).home hU := by
  rcases Δ with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem dia_mono_home (θ : Subst σ Δ) (h : Δ.Le Δ') (x ιx : VarSymb)
    (hU : ModalSys.upOn = true) :
    ((θ.dia x ιx).mono (h.diaIn ιx)).home hU = ((θ.mono h).dia x ιx).home hU := by
  rcases Δ with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem sim_dia_mono {Γ : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ') (x ιx : VarSymb) :
    Sim (Γ.diaIn x) ((θ.dia x ιx).mono (h.diaIn ιx)) ((θ.mono h).dia x ιx) := by
  refine sim_of ?_ fun _ y X _ => by
    change WitE.Sim X (WitE.mono (h.diaIn ιx) (WitE.mono (Ctx.le_boxIn_diaIn Δ ιx)
      (θ.at y).toWit)) (WitE.mono (Ctx.le_boxIn_diaIn Δ' ιx) ((θ.mono h).at y).toWit)
    rw [at_mono, SubE.toWit_mono, WitE.mono_mono, WitE.mono_mono]
    exact .refl _
  intro v T _ hv
  match v with
  | .step u .dia =>
      change SubE.Sim T (SubE.mono (h.diaIn ιx) (if u = x then (θ.at x).diaBody ιx else SubE.hide))
        (if u = x then ((θ.mono h).at x).diaBody ιx else SubE.hide)
      by_cases hux : u = x
      · rw [if_pos hux, if_pos hux, at_mono, SubE.diaBody_mono]
        exact .refl _
      · rw [if_neg hux, if_neg hux]
        exact .refl _
  | .step u .at =>
      change SubE.Sim T (SubE.mono (h.diaIn ιx)
          (if h' : ModalSys.keepOpt = true ∧ u = .step x .keep then (θ.at x).keptAt h'.1 ιx
            else SubE.hide))
        (if h' : ModalSys.keepOpt = true ∧ u = .step x .keep then ((θ.mono h).at x).keptAt h'.1 ιx
          else SubE.hide)
      by_cases hux : ModalSys.keepOpt = true ∧ u = .step x .keep
      · rw [dif_pos hux, dif_pos hux, at_mono, SubE.keptAt_mono]
        exact .refl _
      · rw [dif_neg hux, dif_neg hux]
        exact .refl _
  | .step u .box =>
      change SubE.Sim T (SubE.mono (h.diaIn ιx) (((θ.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ ιx)))
        ((((θ.mono h).at u).unbox).mono (Ctx.le_boxIn_diaIn Δ' ιx))
      rw [at_mono, SubE.unbox_mono, SubE.mono_mono, SubE.mono_mono]
      exact .refl _
  | .step u .keep =>
      change SubE.Sim T (SubE.mono (h.diaIn ιx) (((θ.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ ιx)))
        ((((θ.mono h).at u).keepE).mono (Ctx.le_boxIn_diaIn Δ' ιx))
      rw [at_mono, SubE.keepE_mono, SubE.mono_mono, SubE.mono_mono]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem sim_under_mono {Γ : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ') {d d' : ℕ} (T : VarType)
    (h₀ : Δ (.root (.bnd d')) = none) (h₁ : Δ' (.root (.bnd d')) = none) :
    Sim (Γ.insert (.bnd d) T) ((θ.under d d' T h₀).mono (h.insert _ T))
      ((θ.mono h).under d d' T h₁) := by
  refine sim_of ?_ fun _ y X _ => by
    change WitE.Sim X (WitE.mono (h.insert _ T) (WitE.mono (Ctx.le_insert h₀ T) (θ.wit y)))
      (WitE.mono (Ctx.le_insert h₁ T) (WitE.mono h (θ.wit y)))
    rw [WitE.mono_mono, WitE.mono_mono]
    exact .refl _
  intro v U _ _
  change SubE.Sim U (SubE.mono _ (θ.under d d' T h₀ v)) _
  by_cases hvr : v = .root (.bnd d)
  · rw [show (θ.mono h).under d d' T h₁ v = .ren (.root (.bnd d')) from if_pos hvr,
      show θ.under d d' T h₀ v = .ren (.root (.bnd d')) from if_pos hvr]
    exact .refl _
  · rw [show (θ.mono h).under d d' T h₁ v = ((θ v).mono h).mono (Ctx.le_insert h₁ T) from
        if_neg hvr,
      show θ.under d d' T h₀ v = (θ v).mono (Ctx.le_insert h₀ T) from if_neg hvr,
      SubE.mono_mono, SubE.mono_mono]
    exact .refl _

theorem sim_optIn_mono {Γ : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ') (y z : VarSymb) :
    Sim (Γ.optIn y) ((θ.optIn y z).mono (h.optIn z)) ((θ.mono h).optIn y z) := by
  refine sim_of ?_ fun _ y' X _ => by
    change WitE.Sim X (WitE.mono (h.optIn z) (WitE.mono (Ctx.le_optIn Δ z) (θ.wit y')))
      (WitE.mono (Ctx.le_optIn Δ' z) (WitE.mono h (θ.wit y')))
    rw [WitE.mono_mono, WitE.mono_mono]
    exact .refl _
  intro v U _ _
  change SubE.Sim U (SubE.mono (h.optIn z) (θ.optIn y z v)) ((θ.mono h).optIn y z v)
  by_cases hc : v = .step y .dia
  · subst hc
    rw [optIn_content, optIn_content, WitE.optBody_mono h z]
    exact .refl _
  · rw [optIn_ne θ z hc, optIn_ne (θ.mono h) z hc,
      show (θ.mono h) v = (θ v).mono h from rfl, SubE.mono_mono, SubE.mono_mono]
    exact .refl _

theorem sim_optVal_mono {Γ : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ') (y : VarSymb) :
    Sim (Γ.optIn y) ((θ.optVal y).mono h) ((θ.mono h).optVal y) := by
  refine sim_of ?_ fun _ y' X _ => .refl _
  intro v U _ _
  change SubE.Sim U (SubE.mono h (θ.optVal y v)) ((θ.mono h).optVal y v)
  by_cases hc : v = .step y .dia
  · subst hc
    rw [optVal_content, optVal_content, show (θ.mono h).wit y = (θ.wit y).mono h from rfl,
      WitE.valBody_mono]
    exact .refl _
  · rw [optVal_ne θ hc, optVal_ne (θ.mono h) hc]
    exact .refl _

theorem sim_optInT_mono {Γ : Ctx} (θ : Subst σ Δ) (h : Δ.Le Δ') (y z : VarSymb) :
    Sim (Γ.optInT y) ((θ.optInT y z).mono (h.optInT z)) ((θ.mono h).optInT y z) := by
  refine sim_of ?_ fun _ y' X _ => by
    change WitE.Sim X (WitE.mono (h.optInT z) (WitE.mono (Ctx.le_optInT Δ z) (θ.wit y')))
      (WitE.mono (Ctx.le_optInT Δ' z) (WitE.mono h (θ.wit y')))
    rw [WitE.mono_mono, WitE.mono_mono]
    exact .refl _
  intro v U _ _
  change SubE.Sim U (SubE.mono (h.optInT z) (θ.optInT y z v)) ((θ.mono h).optInT y z v)
  by_cases hc : v = .step y .at
  · subst hc
    rw [optInT_content, optInT_content, at_mono, SubE.atBody_mono h z]
    exact .refl _
  · rw [optInT_ne θ z hc, optInT_ne (θ.mono h) z hc,
      show (θ.mono h) v = (θ v).mono h from rfl, SubE.mono_mono, SubE.mono_mono]
    exact .refl _

end Subst

/-! ## Weakening a substituted formula -/

theorem SubE.toVar_congr {σ : Signature} {Δ : Ctx} {e e' : SubE σ Δ} (he : e = e')
    (h : e.OkRef .Var) (h' : e'.OkRef .Var) : e.toVar h = e'.toVar h' := by
  subst he
  rfl

theorem SubE.toVar_mono {σ : Signature} {Δ Δ' : Ctx} (hle : Δ.Le Δ') :
    ∀ (e : SubE σ Δ) (h : e.OkRef .Var),
      Term.mono hle (e.toVar h) = (e.mono hle).toVar (SubE.okRef_mono hle h)
  | .ren _, _ => rfl
  | .tm (.var _ _), _ => rfl
  | .tm (.func _), _ => rfl
  | .tm .unit, h => nomatch h
  | .tm (.pair _ _), h => nomatch h
  | .tm (.boxtm _), h => nomatch h
  | .tm (.diatm _ _ _), h => nomatch h
  | .hide, h => False.elim h

/-- Congruence with one annotation map: an equation of terms. -/
theorem Term.subst_congr_eq {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx}
    (θ θ' : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hθ' : Subst.Ok Γ θ') (hc : Subst.Coh ι Γ θ)
    (hc' : Subst.Coh ι Γ θ') (hs : Subst.SimT Γ θ θ') {T : VarType} {a : Ann T}
    (t : Term σ Γ T a) : Term.subst ι θ hθ hc t = Term.subst ι θ' hθ' hc' t :=
  eq_of_heq (Sigma.mk.inj (Term.subst_congr θ θ' hθ hθ' hc hc' hs t)).2

mutual
  theorem Func.mono_subst {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ Δ' : Ctx}
      (h : Δ.Le Δ') (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
      {n : ℕ} → (f : Func σ Γ n) →
      Func.mono h (Func.subst ι θ hθ hc f) =
        Func.subst ι (θ.mono h) (Subst.ok_mono hθ h) (Subst.coh_mono hc h) f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.mono h (Func.subst ι θ hθ hc g))
          (Term.mono h (Term.subst ι θ hθ hc t)) = _
        rw [Func.mono_subst h θ hθ hc g, Term.mono_subst h θ hθ hc t]
        rfl
    termination_by structural _ f => f

  theorem Term.mono_subst {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ Δ' : Ctx}
      (h : Δ.Le Δ') (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
      Term.mono h (Term.subst ι θ hθ hc t) =
        Term.subst ι (θ.mono h) (Subst.ok_mono hθ h) (Subst.coh_mono hc h) t
    | _, _, .var v _ =>
        (SubE.toVar_mono h _ _).trans (SubE.toVar_congr (Subst.at_mono θ h v).symm _ _)
    | _, _, .func f => by
        change Term.func (Func.mono h (Func.subst ι θ hθ hc f)) = _
        rw [Func.mono_subst h θ hθ hc f]
        rfl
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change Term.pair (Term.mono h (Term.subst ι θ hθ hc s))
          (Term.mono h (Term.subst ι θ hθ hc t)) = _
        rw [Term.mono_subst h θ hθ hc s, Term.mono_subst h θ hθ hc t]
        rfl
    | _, _, .boxtm t => by
        change Term.boxtm (Term.mono h.boxIn
          (Term.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t)) = _
        rw [Term.mono_subst h.boxIn θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t]
        exact congrArg Term.boxtm (Term.subst_congr_eq _ _
          (Subst.ok_mono (Subst.ok_box hθ) h.boxIn) (Subst.ok_box (Subst.ok_mono hθ h))
          (Subst.coh_mono (Subst.coh_box hθ hc) h.boxIn)
          (Subst.coh_box (Subst.ok_mono hθ h) (Subst.coh_mono hc h)) (Subst.sim_box_mono θ h).ty t)
    | _, _, .diatm x hx t => by
        have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
        have hw' : ((θ.mono h).at x).idxAlong [] = ι x :=
          hx.elim fun _ hX => Subst.coh_mono hc h x _ hX [] (by up_free)
        change Term.diatm (ι x) _ (Term.mono (h.diaIn (ι x))
          (Term.subst ι (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) t)) = _
        rw [Term.mono_subst (h.diaIn (ι x)) (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw)
          (Subst.coh_dia hθ hc hx) t]
        exact congrArg (Term.diatm (ι x) _) (Term.subst_congr_eq _ _
          (Subst.ok_mono (Subst.ok_dia hθ hx hw) (h.diaIn (ι x)))
          (Subst.ok_dia (Subst.ok_mono hθ h) hx hw')
          (Subst.coh_mono (Subst.coh_dia hθ hc hx) (h.diaIn (ι x)))
          (Subst.coh_dia (Subst.ok_mono hθ h) (Subst.coh_mono hc h) hx)
          (Subst.sim_dia_mono θ h x (ι x)).ty t)
    termination_by structural _ _ t => t
end

theorem Rel.mono_subst {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ Δ' : Ctx}
    (h : Δ.Le Δ') (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) :
    {n : ℕ} → (ρ : Rel σ Γ n) →
    Rel.mono h (Rel.subst ι θ hθ hc ρ) =
      Rel.subst ι (θ.mono h) (Subst.ok_mono hθ h) (Subst.coh_mono hc h) ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.mono h (Rel.subst ι θ hθ hc ρ))
        (Term.mono h (Term.subst ι θ hθ hc t)) = _
      rw [Rel.mono_subst h θ hθ hc ρ, Term.mono_subst h θ hθ hc t]
      rfl

/-! ## An opened witness one level out is its witness entry shifted (from `SubstTwice`) -/

section OpenedEq

variable {σ : Signature}

/-- Weakening into a witness's view commutes with the shift one level out. -/
theorem Term.mono_shift {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') (u : VarSymb) {A : VarType}
    {a : Ann A} (t : Term σ H A a) :
    Term.mono (Ctx.le_optIn Δ' u.upShift) (Term.subst VarSymb.upShift (Subst.shiftS Δ')
        (Subst.ok_shiftS hS) (Subst.coh_shiftS hS) t) =
      Term.subst VarSymb.upShift (Subst.shiftS (Δ'.optIn u.upShift)) (Subst.ok_shiftS (hS.optIn u))
        (Subst.coh_shiftS (hS.optIn u)) (Term.mono (Ctx.le_optIn H u) t) := by
  rw [Term.subst_mono, Term.mono_subst]
  exact Term.subst_congr_eq _ _ _ _ _ _
    (fun v _ _ => by
      rw [Subst.at_mono, Subst.at_shiftS, Subst.at_shiftS]
      exact .refl _) t

/-- ⭐**At a coherent level an opened witness's image one level out is its entry shifted**: the
    opened clause makes the content's entry the witness's body, so reading it off the content
    (`witOpened`) gives what shifting the witness entry gives. -/
theorem Subst.witOpened_eq {H Δ' G : Ctx} (hS : Subst.ShiftFits H Δ') (l : SubstLevel σ H)
    {ι' : VarSymb → VarSymb} (hl : Subst.Ok G l.toSubstA) (hlc : Subst.CohL ι' G l.toSubstA)
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : G.wit y = some X)
    (hyd : G (.step y .dia) = some X) :
    Subst.witOpened hS l y = (l.wit y).upShiftW hS := by
  have hop : (l.ty (.step y .dia)).mono (Ctx.le_optIn H ((l.wit y).idxAlong [])) =
      (l.wit y).optBody ((l.wit y).idxAlong []) := hlc.opened hO y X _ hy hyd rfl
  rcases Subst.opened_shape l hl hlc hO hy hyd with ⟨w, -, hwe, -⟩ |
      ⟨w, a, b, s, -, hwe, hse⟩ | ⟨a, t, s, hwe, hse⟩
  · unfold Subst.witOpened
    rw [hwe]
    rfl
  · unfold Subst.witOpened
    rw [hwe, hse] at hop ⊢
    have e : (WitE.tm w b : WitE σ H).optBody ((WitE.tm w b : WitE σ H).idxAlong []) =
        SubE.tm b := by
      change (if h : w = w then _ else _) = _
      rw [dif_pos rfl, Term.mono_refl]
    rw [e] at hop
    change SubE.tm (Term.mono (Ctx.le_optIn H w) s) = SubE.tm b at hop
    injection hop with _ _ hb
    subst hb
    change WitE.tm w.upShift (Term.mono _ (Term.subst _ _ _ _ s)) =
      WitE.tm w.upShift (Term.subst _ _ _ _ (Term.mono _ s))
    rw [Term.mono_shift hS]
  · unfold Subst.witOpened
    rw [hwe, hse] at hop ⊢
    change SubE.tm (Term.mono _ s) = SubE.tm (Term.mono _ t) at hop
    injection hop with _ _ hst
    obtain rfl := Term.mono_inj _ hst
    rfl

/-- ⭐**`θ.up` at a home witness one level out** is the home level's witness entry shifted, at a
    coherent level (`witOpened_eq` for an opened one). -/
theorem Subst.up_wit_shift_of {Δ : Ctx} (θ : Subst σ Δ) (Γ : Ctx) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (l : SubstLevel σ Δ.homeD)
    {ι' : VarSymb → VarSymb} (hl : Subst.Ok Γ.homeD l.toSubstA)
    (hlc : Subst.CohL ι' Γ.homeD l.toSubstA) (hO : ModalSys.Opt = true) {y : VarSymb}
    {X : VarType} (hy : Γ.homeD.wit y = some X) :
    (θ.up Γ hU hF hfr l).wit y.upShift = (l.wit y).upShiftW (Subst.ShiftFits.upFrom Δ Δ.homeD) := by
  rw [Subst.up_wit_shift]
  split_ifs with ho
  · have hyd : Γ.homeD (.step y .dia) = some X := by
      rcases Γ.homeD.wit_dia y X hy with h | h
      · rw [h] at ho; cases ho
      · exact h
    exact Subst.witOpened_eq _ l hl hlc hO hy hyd
  · rfl

end OpenedEq

theorem WFF.subst_mono {σ : Signature} : {ι : VarSymb → VarSymb} → {Γ Γ' Δ : Ctx} → {d d' : ℕ} →
    (h : Γ.Le Γ') → (θ : Subst σ Δ) → (hθ : Subst.Ok Γ' θ) → (hc : Subst.Coh ι Γ' θ) →
    (hΓ : Γ.SlotsFrom d) → (hΓ' : Γ'.SlotsFrom d) → (hΔ : Δ.SlotsFrom d') → (φ : WFF σ Γ d) →
    WFF.subst ι θ hθ hc hΓ' hΔ (WFF.mono h φ) =
      WFF.subst ι θ (hθ.restrict h) (hc.restrict h) hΓ hΔ φ
  | _, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .atom ρ =>
      congrArg WFF.atom (Rel.subst_mono h θ hθ hc ρ)
  | _, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .eq t s =>
      congrArg₂ WFF.eq (Term.subst_mono h θ hθ hc t) (Term.subst_mono h θ hθ hc s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .and φ ψ =>
      congrArg₂ WFF.and (WFF.subst_mono h θ hθ hc hΓ hΓ' hΔ φ)
        (WFF.subst_mono h θ hθ hc hΓ hΓ' hΔ ψ)
  | _, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .or φ ψ =>
      congrArg₂ WFF.or (WFF.subst_mono h θ hθ hc hΓ hΓ' hΔ φ)
        (WFF.subst_mono h θ hθ hc hΓ hΓ' hΔ ψ)
  | _, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.subst_mono h θ hθ hc hΓ hΓ' hΔ φ)
        (WFF.subst_mono h θ hθ hc hΓ hΓ' hΔ ψ)
  | _, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΓ', hΔ, .all T φ =>
      congrArg (WFF.all T) (WFF.subst_mono (h.insert _ T) (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ' T hΔ.root)
        (hΓ.insert T) (hΓ'.insert T) (hΔ.insert T) φ)
  | _, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΓ', hΔ, .ex T φ =>
      congrArg (WFF.ex T) (WFF.subst_mono (h.insert _ T) (θ.under d d' T hΔ.root)
        (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ' T hΔ.root)
        (hΓ.insert T) (hΓ'.insert T) (hΔ.insert T) φ)
  | _, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .box φ =>
      congrArg WFF.box (WFF.subst_mono h.boxIn θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc)
        hΓ.boxIn hΓ'.boxIn hΔ.boxIn φ)
  | ι, _, Γ', _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .dia x hx φ =>
      have hx' : ∃ X, Γ'.ref x = some (.VTypeDia X) := hx.imp fun _ hX => h.ref hX
      congrArg (WFF.dia (ι x) _)
        (WFF.subst_mono (h.diaIn x) (θ.dia x (ι x))
          (Subst.ok_dia hθ hx' (hx'.elim fun _ hX => hc x _ hX [] (by up_free)))
              (Subst.coh_dia hθ hc hx')
          (hΓ.diaIn x) (hΓ'.diaIn x) (hΔ.diaIn (ι x)) φ)
  | ι, _, Γ', _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .optx hO .arrow y hy φ => by
      have hy' : ∃ X, Γ'.wit y = some X := hy.imp fun _ hX => h.wit _ _ hX
      change WFF.subst ι θ hθ hc hΓ' hΔ (.optx hO .arrow y hy' (WFF.mono (h.optIn y) φ)) = _
      by_cases hwt : (θ.wit y).isWit = true
      · rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ hwt,
          WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ hwt]
        exact congrArg (WFF.optx hO .arrow (ι y) _)
          (WFF.subst_mono (h.optIn y) (θ.optIn y (ι y))
            (hy'.elim fun X hX => Subst.ok_optIn hθ hO hX
              (hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)) hwt)
            (hy'.elim fun _ hX => Subst.coh_optIn hθ hc hO hX hwt)
            (hΓ.optIn y) (hΓ'.optIn y) (hΔ.optIn (ι y)) φ)
      · have hwt₀ : (θ.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
        by_cases hv : (θ.wit y).isVal = true
        · rw [WFF.subst_optx_val _ _ _ _ _ _ hO y _ _ hwt₀ hv,
            WFF.subst_optx_val _ _ _ _ _ _ hO y _ _ hwt₀ hv]
          exact WFF.subst_mono (h.optIn y) (θ.optVal y)
            (hy'.elim fun _ hX => Subst.ok_optVal hθ hO hX hv)
            (hy'.elim fun _ hX => Subst.coh_optVal hθ hc hO hX hv)
            (hΓ.optIn y) (hΓ'.optIn y) hΔ φ
        · have hv₀ : (θ.wit y).isVal = false := Bool.eq_false_iff.mpr hv
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO y _ _ hwt₀ hv₀,
            WFF.subst_optx_absent _ _ _ _ _ _ hO y _ _ hwt₀ hv₀]
  | _, Γ, Γ', _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .up hU hh φ => by
      change WFF.subst _ θ hθ hc hΓ' hΔ (.up hU (h.home_isSome hU hh) (WFF.mono (h.up hU) φ)) = _
      by_cases hTF : ModalSys.T = false ∧ ModalSys.Four = false
      · cases hl : (θ.home hU).topD with
        | none =>
            rw [WFF.subst_up_none _ _ _ _ _ hU _ _ hl, WFF.subst_up_none _ _ _ _ _ hU hh φ hl]
        | some l =>
            obtain ⟨⟨_, hlo', hlc'⟩, -, -⟩ := Subst.up_data hc hU (h.home_isSome hU hh) hl
            obtain ⟨⟨_, hlo, hlc⟩, -, -⟩ := Subst.up_data (hc.restrict h) hU hh hl
            rw [WFF.subst_up_of _ _ _ _ _ hU _ _ hTF.1 hTF.2 hl,
              WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl]
            refine congrArg (WFF.up hU _) ((WFF.subst_mono (h.up hU) _ _ _
              (hΓ.up (Ctx.HomeSlotsI.slots hU)) _ _ φ).trans ?_)
            refine WFF.subst_congr (θ.up Γ' hU hTF.2 _ l) (θ.up Γ hU hTF.2 _ l) _ _ _ _ _ _
              (Subst.sim_of (fun _ _ _ _ => .refl _) (fun hO y X hy => ?_)) φ
              (Subst.SimHomes.of_eq fun _ => rfl)
            change (Γ.upFrom Γ.homeD).wit y = some X at hy
            rw [Ctx.upFrom_wit] at hy
            cases hb : y.backOf with
            | some x =>
                obtain rfl := VarSymb.eq_of_backOf hb
                rw [Subst.up_wit_backW, Subst.up_wit_backW]
                exact .refl _
            | none =>
                rw [hb] at hy
                cases hu : y.upUnshift with
                | none => rw [hu] at hy; cases hy
                | some y₀ =>
                    rw [hu, Option.bind_some] at hy
                    obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
                    have hy' : Γ'.homeD.wit y₀ = some X :=
                      (Ctx.upFrom_wit_upShift Γ' Γ'.homeD y₀).symm.trans ((h.up hU).wit _ _
                        ((Ctx.upFrom_wit_upShift Γ Γ.homeD y₀).trans hy))
                    rw [Subst.up_wit_shift_of θ Γ' hU hTF.2 _ l hlo' hlc' hO hy',
                      Subst.up_wit_shift_of θ Γ hU hTF.2 _ l hlo hlc hO hy]
                    exact .refl _
      · rw [WFF.subst_up_TF _ _ _ _ _ hU _ _ hTF, WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF]
  | ι, _, Γ', _, _, _, h, θ, hθ, hc, hΓ, hΓ', hΔ, .optx hO .ident y hy φ =>
      have hy' : ∃ X, Γ'.witT y = some X := hy.imp fun _ hX => h.witT hX
      congrArg (WFF.optx hO .ident (ι y) _)
        (WFF.subst_mono (h.optInT y) (θ.optInT y (ι y))
          (hy'.elim fun _ hX => Subst.ok_optInT hθ hX (hc y _ (Ctx.witT_spec hX).2.2 []
              (by up_free)))
          (hy'.elim fun _ hX => Subst.coh_optInT hθ hc hX)
          (hΓ.optInT y) (hΓ'.optInT y) (hΔ.optInT (ι y)) φ)
  | _, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .here hT s t _ =>
      WFF.here_congr' hT (Term.subst_mono h θ hθ hc s) (Term.subst_mono h θ hθ hc t)
  | _, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .back hB L s t =>
      WFF.back_congr' hB L (Term.subst_mono h θ hθ hc s) (Term.subst_mono h θ hθ hc t)
  | _, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΓ', hΔ, .retS hB S t Φ =>
      WFF.retS_congr' hB S (Term.subst_mono h θ hθ hc t)
        (WFF.subst_mono (h.boxIn.insert _ _) (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ'.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΓ'.boxIn.insert _) (hΔ.boxIn.insert _) Φ)
  | ι, _, Γ', _, d, d', h, θ, hθ, hc, hΓ, hΓ', hΔ, .retxS hB y hy S t Φ =>
      have hy' : ∃ Y, Γ'.ref y = some (.VTypeDia Y) := hy.imp fun _ hY => h.ref hY
      have hw : (θ.at y).idxAlong [] = ι y := hy'.elim fun _ hY => hc y _ hY [] (by up_free)
      WFF.retxS_congr' hB _ _ S (Term.subst_mono h θ hθ hc t)
        (WFF.subst_mono ((h.diaIn y).insert _ _)
          ((θ.dia y (ι y)).under d d' _ (hΔ.diaIn (ι y)).root)
          (Subst.ok_under (Subst.ok_dia hθ hy' hw) _ (hΔ.diaIn (ι y)).root)
          (Subst.coh_under (Subst.ok_dia hθ hy' hw) (Subst.coh_dia hθ hc hy') (hΓ'.diaIn y) _
            (hΔ.diaIn (ι y)).root)
          ((hΓ.diaIn y).insert _) ((hΓ'.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) Φ)
  | _, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΓ', hΔ, .link hV hF t Φ =>
      WFF.link_congr' hV hF (Term.subst_mono h θ hθ hc t)
        (WFF.subst_mono (h.boxIn.insert _ _) (θ.box.under d d' _ hΔ.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ'.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΓ'.boxIn.insert _) (hΔ.boxIn.insert _) Φ)
  | ι, _, Γ', _, d, d', h, θ, hθ, hc, hΓ, hΓ', hΔ, .linkx hV hF y hy t Φ =>
      have hy' : ∃ Y, Γ'.ref y = some (.VTypeDia Y) := hy.imp fun _ hY => h.ref hY
      have hw : (θ.at y).idxAlong [] = ι y := hy'.elim fun _ hY => hc y _ hY [] (by up_free)
      WFF.linkx_congr' hV hF _ _ (Term.subst_mono h θ hθ hc t)
        (WFF.subst_mono ((h.diaIn y).insert _ _)
          ((θ.dia y (ι y)).under d d' _ (hΔ.diaIn (ι y)).root)
          (Subst.ok_under (Subst.ok_dia hθ hy' hw) _ (hΔ.diaIn (ι y)).root)
          (Subst.coh_under (Subst.ok_dia hθ hy' hw) (Subst.coh_dia hθ hc hy') (hΓ'.diaIn y) _
            (hΔ.diaIn (ι y)).root)
          ((hΓ.diaIn y).insert _) ((hΓ'.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) Φ)

/-! ## Weakening through `⇑`'s images (docs §12.67, 3g part 7) -/

section MonoUp

variable {σ : Signature}

/-- An entry one level out, weakened, is the weakened entry one level out. -/
theorem SubE.upShiftE_monoG {H H' Δ₁ Δ₂ : Ctx} (hS : Subst.ShiftFits H Δ₁)
    (hS' : Subst.ShiftFits H' Δ₂) (hle : H.Le H') (h' : Δ₁.Le Δ₂) :
    ∀ e : SubE σ H, (e.upShiftE hS).mono h' = (e.mono hle).upShiftE hS'
  | .hide => rfl
  | .ren _ => rfl
  | .tm t => by
      change SubE.tm (Term.mono h' (Term.subst _ _ _ _ t)) =
        SubE.tm (Term.subst _ _ _ _ (Term.mono hle t))
      rw [Term.mono_subst, Term.subst_mono]
      exact congrArg SubE.tm (Term.subst_congr_eq _ _ _ _ _ _
        (fun v _ _ => by
          rw [Subst.at_mono, Subst.at_shiftS, Subst.at_shiftS]
          exact .refl _) t)

theorem WitE.upShiftW_monoG {H H' Δ₁ Δ₂ : Ctx} (hS : Subst.ShiftFits H Δ₁)
    (hS' : Subst.ShiftFits H' Δ₂) (hle : H.Le H') (h' : Δ₁.Le Δ₂) :
    ∀ w : WitE σ H, (w.upShiftW hS).mono h' = (w.mono hle).upShiftW hS'
  | .hide => rfl
  | .absent => rfl
  | .ren _ => rfl
  | .tm z b => by
      change WitE.tm z.upShift (Term.mono (h'.optIn z.upShift) (Term.subst _ _ _ _ b)) =
        WitE.tm z.upShift (Term.subst _ _ _ _ (Term.mono (hle.optIn z) b))
      rw [Term.mono_subst, Term.subst_mono]
      exact congrArg (WitE.tm _) (Term.subst_congr_eq _ _ _ _ _ _
        (fun v _ _ => by
          rw [Subst.at_mono, Subst.at_shiftS, Subst.at_shiftS]
          exact .refl _) b)
  | .val t => by
      change WitE.val (Term.mono h' (Term.subst _ _ _ _ t)) =
        WitE.val (Term.subst _ _ _ _ (Term.mono hle t))
      rw [Term.mono_subst, Term.subst_mono]
      exact congrArg WitE.val (Term.subst_congr_eq _ _ _ _ _ _
        (fun v _ _ => by
          rw [Subst.at_mono, Subst.at_shiftS, Subst.at_shiftS]
          exact .refl _) t)

/-- A back image, weakened, is the weakened entry's back image. -/
theorem SubE.backUp_monoG {Δ Δ' : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) (hfr' : Δ'.UpFresh) (h : Δ.Le Δ') (h' : Δ.up.Le Δ'.up) :
    ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
      (e.backUp hU hF hfr).mono h' = (e.mono h).backUp hU hF hfr'
  | .ren _, _, _ => rfl
  | .tm (.boxtm s), _, _ => by
      change SubE.tm (Term.mono h' (Term.subst (Subst.retIdx Δ) (Subst.retS Δ.up) _ _ s)) =
        SubE.tm (Term.subst (Subst.retIdx Δ') (Subst.retS Δ'.up) _ _ (Term.mono h.boxIn s))
      rw [Term.mono_subst, Term.subst_mono]
      refine SubE.tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _ (Subst.simT_of fun v T _ _ => ?_) s)
      change SubE.Sim T (((Subst.retS _) v).mono h') ((Subst.retS _) v)
      rcases v with _ | ⟨u, s⟩
      · exact .refl _
      · cases s <;> exact .refl _
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.diatm _ _ _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- A back witness, weakened, is the weakened entry's back witness. -/
theorem SubE.toBackWit_monoG {Δ Δ' : Ctx} (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (hfr' : Δ'.UpFresh) (h : Δ.Le Δ')
    (h' : Δ.up.Le Δ'.up) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
      (e.toBackWit hU hF hfr).mono h' = (e.mono h).toBackWit hU hF hfr'
  | .ren _, _, _ => rfl
  | .tm (.diatm z hz b), _, _ => by
      change WitE.tm (.step z (.up .back 0)) (Term.mono (h'.optIn _) (Term.subst
          (Subst.retIdx Δ) (Subst.retS (Δ.up.optIn (.step z (.up .back 0)))) _ _ b)) =
        WitE.tm (.step z (.up .back 0)) (Term.subst (Subst.retIdx Δ')
          (Subst.retS (Δ'.up.optIn (.step z (.up .back 0)))) _ _ (Term.mono (h.diaIn z) b))
      rw [Term.mono_subst, Term.subst_mono]
      refine WitE.tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _
        (Subst.simT_of fun v T _ _ => ?_) b)
      change SubE.Sim T (((Subst.retS _) v).mono _) ((Subst.retS _) v)
      rcases v with _ | ⟨u, s⟩
      · exact .refl _
      · cases s <;> exact .refl _
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- The levels above the top of weakened homes are the weakened levels above the top. -/
theorem SubstStack.monoO_restD : ∀ (o : Option Ctx) {o' : Option Ctx}
    (hi : match o with | none => True | some H => Ctx.HomeIncl H o')
    (hi' : match (o.getD Ctx.empty).home with
      | none => True | some H => Ctx.HomeIncl H (o'.getD Ctx.empty).home)
    (st : SubstStack σ o),
    SubstStack.monoO (o.getD Ctx.empty).home hi' st.restD = (SubstStack.monoO o hi st).restD
  | none, none, _, _, _ => rfl
  | none, some H', _, _, _ => by rcases H' with ⟨_, _, _, _, _ | _, _⟩ <;> rfl
  | some _, none, hi, _, _ => (Ctx.HomeIncl.none_false _ hi).elim
  | some H, some H', _, _, _ => by
      rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rcases H' with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

namespace Subst

/-- The top home level of a weakened substitution is the weakened top level. -/
theorem mono_topD (θ : Subst σ Δ) (h : Δ.Le Δ') (hU : ModalSys.upOn = true)
    {l : SubstLevel σ Δ.homeD} (hl : (θ.home hU).topD = some l) :
    ∃ hle : Δ.homeD.Le Δ'.homeD, ((θ.mono h).home hU).topD = some (l.mono hle) := by
  rcases Δ with ⟨_, _, _, _, _ | H, _⟩
  · cases hl
  obtain ⟨H', hH', hi⟩ := h.home_some hU rfl
  rcases Δ' with ⟨_, _, _, _, _ | H'', _⟩
  · cases hH'
  cases hH'
  refine ⟨Ctx.HomeIncl.le hi, ?_⟩
  change ((θ.home hU).top) = some l at hl
  rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rcases H' with ⟨_, _, _, _, _ | _, _⟩ <;>
    exact (congrArg (Option.map _) hl).trans rfl

theorem mono_topD_none (θ : Subst σ Δ) (h : Δ.Le Δ') (hU : ModalSys.upOn = true)
    (hl : (θ.home hU).topD = none) : ((θ.mono h).home hU).topD = none := by
  rcases Δ with ⟨_, _, _, _, _ | H, _⟩ <;> rcases Δ' with ⟨_, _, _, _, _ | H', _⟩
  · rfl
  · change (SubstStack.absent σ (some H')).top = none
    rcases H' with ⟨_, _, _, _, _ | _, _⟩ <;> rfl
  · obtain ⟨_, hH', _⟩ := h.home_some hU rfl
    cases hH'
  · change (θ.home hU).top = none at hl
    rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rcases H' with ⟨_, _, _, _, _ | _, _⟩ <;>
      exact (congrArg (Option.map _) hl).trans rfl

/-- A home level's coherence at its own level is coherence: its homes are absent, which fit. -/
theorem cohL_toCoh {G H : Ctx} {l : SubstLevel σ H} {ι' : VarSymb → VarSymb}
    (h : CohL ι' G l.toSubstA) : Coh ι' G l.toSubstA :=
  ⟨h, fun _ => by
    rcases G with ⟨_, _, _, _, _ | G₀, _⟩
    · trivial
    · exact homesFitC_absent G₀ _⟩

end Subst

end MonoUp


theorem WFF.mono_subst {σ : Signature} : {ι : VarSymb → VarSymb} → {Γ Δ Δ' : Ctx} →
    {d d' : ℕ} → (h : Δ.Le Δ') → (θ : Subst σ Δ) → (hθ : Subst.Ok Γ θ) →
    (hc : Subst.Coh ι Γ θ) → (hΓ : Γ.SlotsFrom d) → (hΔ : Δ.SlotsFrom d') →
    (hΔ' : Δ'.SlotsFrom d') → (φ : WFF σ Γ d) →
    WFF.mono h (WFF.subst ι θ hθ hc hΓ hΔ φ) =
      WFF.subst ι (θ.mono h) (Subst.ok_mono hθ h) (Subst.coh_mono hc h) hΓ hΔ' φ
  | _, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .atom ρ =>
      congrArg WFF.atom (Rel.mono_subst h θ hθ hc ρ)
  | _, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .eq t s =>
      congrArg₂ WFF.eq (Term.mono_subst h θ hθ hc t) (Term.mono_subst h θ hθ hc s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .top => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, .bot => rfl
  | _, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .and φ ψ =>
      congrArg₂ WFF.and (WFF.mono_subst h θ hθ hc hΓ hΔ hΔ' φ)
        (WFF.mono_subst h θ hθ hc hΓ hΔ hΔ' ψ)
  | _, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .or φ ψ =>
      congrArg₂ WFF.or (WFF.mono_subst h θ hθ hc hΓ hΔ hΔ' φ)
        (WFF.mono_subst h θ hθ hc hΓ hΔ hΔ' ψ)
  | _, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .imp φ ψ =>
      congrArg₂ WFF.imp (WFF.mono_subst h θ hθ hc hΓ hΔ hΔ' φ)
        (WFF.mono_subst h θ hθ hc hΓ hΔ hΔ' ψ)
  | ι, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΔ, hΔ', .all T φ => by
      change WFF.all T (WFF.mono (h.insert _ T) (WFF.subst (VarSymb.shiftSlot ι d d')
        (θ.under d d' T hΔ.root) (Subst.ok_under hθ T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (hΓ.insert T) (hΔ.insert T) φ)) = _
      rw [WFF.mono_subst (h.insert _ T) (θ.under d d' T hΔ.root) (Subst.ok_under hθ T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (hΓ.insert T) (hΔ.insert T) (hΔ'.insert T) φ]
      exact congrArg (WFF.all T) (WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_under_mono θ h T hΔ.root hΔ'.root) φ)
  | ι, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΔ, hΔ', .ex T φ => by
      change WFF.ex T (WFF.mono (h.insert _ T) (WFF.subst (VarSymb.shiftSlot ι d d')
        (θ.under d d' T hΔ.root) (Subst.ok_under hθ T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (hΓ.insert T) (hΔ.insert T) φ)) = _
      rw [WFF.mono_subst (h.insert _ T) (θ.under d d' T hΔ.root) (Subst.ok_under hθ T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (hΓ.insert T) (hΔ.insert T) (hΔ'.insert T) φ]
      exact congrArg (WFF.ex T) (WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_under_mono θ h T hΔ.root hΔ'.root) φ)
  | ι, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .box φ => by
      change WFF.box (WFF.mono h.boxIn (WFF.subst ι θ.box (Subst.ok_box hθ)
        (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn φ)) = _
      rw [WFF.mono_subst h.boxIn θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn
        hΔ.boxIn hΔ'.boxIn φ]
      exact congrArg WFF.box (WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_box_mono θ h) φ
        (Subst.SimHomes.of_eq (Subst.box_mono_home θ h)))
  | ι, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .dia x hx φ => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      change WFF.dia (ι x) _ (WFF.mono (h.diaIn (ι x)) (WFF.subst ι (θ.dia x (ι x))
        (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) (hΔ.diaIn (ι x)) φ)) = _
      rw [WFF.mono_subst (h.diaIn (ι x)) (θ.dia x (ι x)) (Subst.ok_dia hθ hx hw)
        (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) (hΔ.diaIn (ι x)) (hΔ'.diaIn (ι x)) φ]
      exact congrArg (WFF.dia (ι x) _) (WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_dia_mono θ h x (ι x)) φ (Subst.SimHomes.of_eq (Subst.dia_mono_home θ h x (ι x))))
  | ι, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .optx hO .arrow y hy φ => by
      obtain ⟨X, hX⟩ := hy
      have hm : ∀ b : Bool, (θ.wit y).isWit = b → ((θ.mono h).wit y).isWit = b :=
        fun b hb => (WitE.isWit_mono h _).trans hb
      have hmv : ∀ b : Bool, (θ.wit y).isVal = b → ((θ.mono h).wit y).isVal = b :=
        fun b hb => (WitE.isVal_mono h _).trans hb
      by_cases hwt : (θ.wit y).isWit = true
      · have hw : (θ.wit y).idxAlong [] = ι y := hc.wit hO y X hX [] (WitE.lands_nil hwt)
          (by up_free)
        rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ hwt,
          WFF.subst_optx_wit _ _ _ _ _ _ hO y _ _ (hm true hwt)]
        change WFF.optx hO .arrow (ι y) _ (WFF.mono (h.optIn (ι y))
          (WFF.subst ι (θ.optIn y (ι y)) (Subst.ok_optIn hθ hO hX hw hwt)
            (Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y) (hΔ.optIn (ι y)) φ)) = _
        rw [WFF.mono_subst (h.optIn (ι y)) (θ.optIn y (ι y)) (Subst.ok_optIn hθ hO hX hw hwt)
          (Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y) (hΔ.optIn (ι y)) (hΔ'.optIn (ι y)) φ]
        exact congrArg (WFF.optx hO .arrow (ι y) _) (WFF.subst_congr _ _ _ _ _ _ _ _
          (Subst.sim_optIn_mono θ h y (ι y)) φ)
      · have hwt₀ : (θ.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
        by_cases hv : (θ.wit y).isVal = true
        · rw [WFF.subst_optx_val _ _ _ _ _ _ hO y _ _ hwt₀ hv,
            WFF.subst_optx_val _ _ _ _ _ _ hO y _ _ (hm false hwt₀) (hmv true hv),
            WFF.mono_subst h (θ.optVal y) (Subst.ok_optVal hθ hO hX hv)
              (Subst.coh_optVal hθ hc hO hX hv) (hΓ.optIn y) hΔ hΔ' φ]
          exact WFF.subst_congr _ _ _ _ _ _ _ _ (Subst.sim_optVal_mono θ h y) φ
        · have hv₀ : (θ.wit y).isVal = false := Bool.eq_false_iff.mpr hv
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO y _ _ hwt₀ hv₀,
            WFF.subst_optx_absent _ _ _ _ _ _ hO y _ _ (hm false hwt₀) (hmv false hv₀)]
          rfl
  | _, Γ, Δ, Δ', _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .up hU hh φ => by
      by_cases hTF : ModalSys.T = false ∧ ModalSys.Four = false
      · cases hl : (θ.home hU).topD with
        | none =>
            rw [WFF.subst_up_none _ _ _ _ _ hU hh φ hl,
              WFF.subst_up_none _ _ _ _ _ hU hh φ (Subst.mono_topD_none θ h hU hl)]
            rfl
        | some l =>
            obtain ⟨hle, hl'⟩ := Subst.mono_topD θ h hU hl
            obtain ⟨⟨ι', hlo, hlc⟩, -, -⟩ := Subst.up_data hc hU hh hl
            have hlo' : Subst.Ok Γ.homeD (l.mono hle).toSubstA :=
              ⟨(Subst.ok_mono hlo hle).1, (Subst.ok_mono hlo hle).2⟩
            have hlc' : Subst.CohL ι' Γ.homeD (l.mono hle).toSubstA :=
              Subst.CohL.congr (θ := l.toSubstA.mono hle) rfl rfl
                (Subst.coh_mono (Subst.cohL_toCoh hlc) hle).toCohL
            rw [WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl,
              WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl']
            refine congrArg (WFF.up hU _) ((WFF.mono_subst (h.up hU) _ _ _
              (hΓ.up (Ctx.HomeSlotsI.slots hU)) (hΔ.up (Ctx.HomeSlotsI.slots hU))
              (hΔ'.up (Ctx.HomeSlotsI.slots hU)) φ).trans ?_)
            refine WFF.subst_congr ((θ.up Γ hU hTF.2 _ l).mono (h.up hU))
              ((θ.mono h).up Γ hU hTF.2 _ (l.mono hle)) _ _ _ _ _ _
              (Subst.sim_of (fun v T _ hv => ?_) (fun hO y X hy => ?_)) φ
              (Subst.SimHomes.of_eq fun _ => SubstStack.monoO_restD _ _ _ _)
            · rcases Ctx.upFrom_cases (Γ := Γ) (H := Γ.homeD) hv with ⟨v', rfl, -⟩ | ⟨n, rfl, hn⟩
              · change SubE.Sim T (((θ.up Γ hU hTF.2 _ l).ty v'.upShift).mono (h.up hU))
                  (((θ.mono h).up Γ hU hTF.2 _ (l.mono hle)).ty v'.upShift)
                rw [Subst.up_ty_shift, Subst.up_ty_shift, SubE.upShiftE_monoG _ _ hle (h.up hU)]
                exact .refl _
              · change SubE.Sim T
                  (((θ.up Γ hU hTF.2 _ l).ty (.step n (.up .back 0))).mono (h.up hU))
                  (((θ.mono h).up Γ hU hTF.2 _ (l.mono hle)).ty (.step n (.up .back 0)))
                rw [Subst.up_ty_back, Subst.up_ty_back, Subst.at_mono,
                  SubE.backUp_monoG hU hTF.2 _ _ h (h.up hU)
                    (Subst.okRef_at hθ (Ctx.backTy_ref hn).2)]
                exact .refl _
            · change (Γ.upFrom Γ.homeD).wit y = some X at hy
              rw [Ctx.upFrom_wit] at hy
              cases hb : y.backOf with
              | some x =>
                  rw [hb] at hy
                  obtain rfl := VarSymb.eq_of_backOf hb
                  change WitE.Sim X
                    (((θ.up Γ hU hTF.2 _ l).wit (.step x (.up .back 0))).mono (h.up hU))
                    (((θ.mono h).up Γ hU hTF.2 _ (l.mono hle)).wit (.step x (.up .back 0)))
                  rw [Subst.up_wit_backW, Subst.up_wit_backW, Subst.at_mono,
                    SubE.toBackWit_monoG hU hTF.2 _ _ h (h.up hU)
                      (Subst.okRef_at hθ (Ctx.backWit_ref hy).2)]
                  exact .refl _
              | none =>
                  rw [hb] at hy
                  cases hu : y.upUnshift with
                  | none => rw [hu] at hy; cases hy
                  | some y₀ =>
                      rw [hu, Option.bind_some] at hy
                      obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
                      change WitE.Sim X (((θ.up Γ hU hTF.2 _ l).wit y₀.upShift).mono (h.up hU))
                        (((θ.mono h).up Γ hU hTF.2 _ (l.mono hle)).wit y₀.upShift)
                      rw [Subst.up_wit_shift_of θ Γ hU hTF.2 _ l hlo hlc hO hy,
                        Subst.up_wit_shift_of (θ.mono h) Γ hU hTF.2 _ (l.mono hle) hlo' hlc' hO hy,
                        WitE.upShiftW_monoG _ _ hle (h.up hU)]
                      exact .refl _
      · rw [WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF, WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF]
        rfl
  | ι, _, _, _, _, _, h, θ, hθ, hc, hΓ, hΔ, hΔ', .optx hO .ident y hy φ => by
      obtain ⟨X, hX⟩ := hy
      have hw : (θ.at y).idxAlong [] = ι y := hc y _ (Ctx.witT_spec hX).2.2 [] (by up_free)
      change WFF.optx hO .ident (ι y) _ (WFF.mono (h.optInT (ι y)) (WFF.subst ι
        (θ.optInT y (ι y)) (Subst.ok_optInT hθ hX hw) (Subst.coh_optInT hθ hc hX) (hΓ.optInT y)
        (hΔ.optInT (ι y)) φ)) = _
      rw [WFF.mono_subst (h.optInT (ι y)) (θ.optInT y (ι y)) (Subst.ok_optInT hθ hX hw)
        (Subst.coh_optInT hθ hc hX) (hΓ.optInT y) (hΔ.optInT (ι y)) (hΔ'.optInT (ι y)) φ]
      exact congrArg (WFF.optx hO .ident (ι y) _) (WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_optInT_mono θ h y (ι y)) φ)
  | ι, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .here hT s t hO =>
      WFF.here_congr' hT (Term.mono_subst h θ hθ hc s) (Term.mono_subst h θ hθ hc t)
  | ι, _, _, _, _, _, h, θ, hθ, hc, _, _, _, .back hB L s t =>
      WFF.back_congr' hB L (Term.mono_subst h θ hθ hc s) (Term.mono_subst h θ hθ hc t)
  | ι, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΔ, hΔ', .retS hB S t Φ => by
      change WFF.retS hB S (Term.mono h (Term.subst ι θ hθ hc t))
        (WFF.mono (h.boxIn.insert _ _) (WFF.subst (VarSymb.shiftSlot ι d d')
          (θ.box.under d d' _ hΔ.boxIn.root) (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) Φ)) = _
      rw [WFF.mono_subst (h.boxIn.insert _ _) (θ.box.under d d' _ hΔ.boxIn.root)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (hΔ'.boxIn.insert _) Φ]
      refine WFF.retS_congr' hB S (Term.mono_subst h θ hθ hc t) ?_
      have hok := Subst.ok_mono (Subst.ok_box hθ) h.boxIn
      have hcoh := Subst.coh_mono (Subst.coh_box hθ hc) h.boxIn
      refine (WFF.subst_congr _ ((θ.box.mono h.boxIn).under d d' _ hΔ'.boxIn.root) _
        (Subst.ok_under hok _ hΔ'.boxIn.root) _ (Subst.coh_under hok hcoh hΓ.boxIn _ hΔ'.boxIn.root)
        _ _ (Subst.sim_under_mono θ.box h.boxIn _ hΔ.boxIn.root hΔ'.boxIn.root) Φ).trans ?_
      exact WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_under (Subst.sim_box_mono θ h) _ hΔ'.boxIn.root) Φ
  | ι, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΔ, hΔ', .retxS hB y hy S t Φ => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hok₀ := Subst.ok_dia hθ hy hw
      have hc₀ := Subst.coh_dia hθ hc hy
      have hr := (hΔ.diaIn (ι y)).root
      have hr' := (hΔ'.diaIn (ι y)).root
      change WFF.retxS hB (ι y) _ S (Term.mono h (Term.subst ι θ hθ hc t))
        (WFF.mono ((h.diaIn (ι y)).insert _ _) (WFF.subst (VarSymb.shiftSlot ι d d')
          ((θ.dia y (ι y)).under d d' _ hr) (Subst.ok_under hok₀ _ hr)
          (Subst.coh_under hok₀ hc₀ (hΓ.diaIn y) _ hr)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) Φ)) = _
      rw [WFF.mono_subst ((h.diaIn (ι y)).insert _ _) ((θ.dia y (ι y)).under d d' _ hr)
        (Subst.ok_under hok₀ _ hr) (Subst.coh_under hok₀ hc₀ (hΓ.diaIn y) _ hr)
        ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) ((hΔ'.diaIn (ι y)).insert _) Φ]
      refine WFF.retxS_congr' hB _ _ S (Term.mono_subst h θ hθ hc t) ?_
      have hok := Subst.ok_mono hok₀ (h.diaIn (ι y))
      have hcoh := Subst.coh_mono hc₀ (h.diaIn (ι y))
      refine (WFF.subst_congr _ (((θ.dia y (ι y)).mono (h.diaIn (ι y))).under d d' _ hr') _
        (Subst.ok_under hok _ hr') _ (Subst.coh_under hok hcoh (hΓ.diaIn y) _ hr')
        _ _ (Subst.sim_under_mono (θ.dia y (ι y)) (h.diaIn (ι y)) _ hr hr') Φ).trans ?_
      exact WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_under (Subst.sim_dia_mono θ h y (ι y)) _ hr') Φ
  | ι, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΔ, hΔ', .link hV hF t Φ => by
      change WFF.link hV hF (Term.mono h (Term.subst ι θ hθ hc t))
        (WFF.mono (h.boxIn.insert _ _) (WFF.subst (VarSymb.shiftSlot ι d d')
          (θ.box.under d d' _ hΔ.boxIn.root) (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) Φ)) = _
      rw [WFF.mono_subst (h.boxIn.insert _ _) (θ.box.under d d' _ hΔ.boxIn.root)
        (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.root)
        (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.root)
        (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) (hΔ'.boxIn.insert _) Φ]
      refine WFF.link_congr' hV hF (Term.mono_subst h θ hθ hc t) ?_
      have hok := Subst.ok_mono (Subst.ok_box hθ) h.boxIn
      have hcoh := Subst.coh_mono (Subst.coh_box hθ hc) h.boxIn
      refine (WFF.subst_congr _ ((θ.box.mono h.boxIn).under d d' _ hΔ'.boxIn.root) _
        (Subst.ok_under hok _ hΔ'.boxIn.root) _ (Subst.coh_under hok hcoh hΓ.boxIn _ hΔ'.boxIn.root)
        _ _ (Subst.sim_under_mono θ.box h.boxIn _ hΔ.boxIn.root hΔ'.boxIn.root) Φ).trans ?_
      exact WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_under (Subst.sim_box_mono θ h) _ hΔ'.boxIn.root) Φ
  | ι, _, _, _, d, d', h, θ, hθ, hc, hΓ, hΔ, hΔ', .linkx hV hF y hy t Φ => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hok₀ := Subst.ok_dia hθ hy hw
      have hc₀ := Subst.coh_dia hθ hc hy
      have hr := (hΔ.diaIn (ι y)).root
      have hr' := (hΔ'.diaIn (ι y)).root
      change WFF.linkx hV hF (ι y) _ (Term.mono h (Term.subst ι θ hθ hc t))
        (WFF.mono ((h.diaIn (ι y)).insert _ _) (WFF.subst (VarSymb.shiftSlot ι d d')
          ((θ.dia y (ι y)).under d d' _ hr) (Subst.ok_under hok₀ _ hr)
          (Subst.coh_under hok₀ hc₀ (hΓ.diaIn y) _ hr)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) Φ)) = _
      rw [WFF.mono_subst ((h.diaIn (ι y)).insert _ _) ((θ.dia y (ι y)).under d d' _ hr)
        (Subst.ok_under hok₀ _ hr) (Subst.coh_under hok₀ hc₀ (hΓ.diaIn y) _ hr)
        ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _) ((hΔ'.diaIn (ι y)).insert _) Φ]
      refine WFF.linkx_congr' hV hF _ _ (Term.mono_subst h θ hθ hc t) ?_
      have hok := Subst.ok_mono hok₀ (h.diaIn (ι y))
      have hcoh := Subst.coh_mono hc₀ (h.diaIn (ι y))
      refine (WFF.subst_congr _ (((θ.dia y (ι y)).mono (h.diaIn (ι y))).under d d' _ hr') _
        (Subst.ok_under hok _ hr') _ (Subst.coh_under hok hcoh (hΓ.diaIn y) _ hr')
        _ _ (Subst.sim_under_mono (θ.dia y (ι y)) (h.diaIn (ι y)) _ hr hr') Φ).trans ?_
      exact WFF.subst_congr _ _ _ _ _ _ _ _
        (Subst.sim_under (Subst.sim_dia_mono θ h y (ι y)) _ hr') Φ

end V12M
