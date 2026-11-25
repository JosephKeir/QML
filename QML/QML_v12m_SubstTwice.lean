import QML.QML_v12m_ShiftSubst

/-!
# QML v12m — substituting twice

`θ₁ : Γ → Δ₁` followed by `θ₂ : Δ₁ → Δ₂` is `θ₃ : Γ → Δ₂` whenever `θ₃` agrees up to η with the
composite entries `θ₁.comp θ₂` (an address goes to its `θ₂` entry, a term is substituted by `θ₂`).
`θ₃` carries its own annotation map, so the composite never needs one.

Under T, the `here` component of a composite term entry is handled by `Term.collapse_subst`: the
`□` view of a substitution corresponds, across the collapse, to the substitution itself
(`Subst.corr_box_self`).
-/

namespace V12M

variable [ModalSys]

/-! ## The `□` view collapses onto the substitution -/

theorem SubE.proj_here_eq {σ : Signature} {Δ : Ctx} (hT : ModalSys.T = true) :
    ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
      e.proj .here = e.unbox.collapse (Ctx.collapses_boxIn_self hT Δ)
  | .ren w, _, _ => by
      change SubE.ren (.step w .here) = SubE.ren (w.inner.collapse 0)
      rw [VarSymb.inner_collapse_zero]
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t => exact SubE.proj_boxtm_here t hT

/-- Under T and 4, a kept entry collapsed onto the current level is the entry. -/
theorem SubE.keepE_collapse_self {σ : Signature} {Δ : Ctx} (hT : ModalSys.T = true)
    (hF : ModalSys.Four = true) :
    ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
      e.keepE.collapse (Ctx.collapses_boxIn_self hT Δ) = e
  | .ren _, _, _ => rfl
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          rw [SubE.keepE_tm _ hF]
          exact SubE.tm_eq_of_sig (sig_boxtm ((Term.collapse_shift_self (m := 0)
            (Ctx.shifts_boxIn_boxIn hF Δ) (Ctx.collapses_boxIn_self hT Δ).boxIn
            (Ctx.Le.refl _) t).trans (congrArg (Sigma.mk _) (Term.mono_refl _ t))))

/-- `SubE.keepE_collapse_self` at any keepable type. -/
theorem SubE.keepE_collapse_self' {σ : Signature} {Δ : Ctx} (hT : ModalSys.T = true)
    (hF : ModalSys.Four = true) :
    ∀ {e : SubE σ Δ} {T : VarType}, T.keepable = true → e.OkRef T →
      e.keepE.collapse (Ctx.collapses_boxIn_self hT Δ) = e
  | .ren _, _, _, _ => rfl
  | .hide, _, _, he => False.elim he
  | .tm (T := U) s, T, hk, he => by
      have hU : U = T := he
      subst hU
      cases U with
      | VTypeBox A => exact SubE.keepE_collapse_self hT hF (e := .tm s) rfl
      | VTypeDia A =>
          cases s with
          | diatm y hy t =>
              rw [SubE.keepE_dia _ _ _ hF]
              exact SubE.tm_eq_of_sig (sig_diatm ((Term.collapse_shift_self (m := 0)
                (Ctx.shifts_diaIn_keep hF Δ y)
                ((Ctx.collapses_boxIn_self hT Δ).diaIn (.step y .keep))
                (Ctx.Le.refl _) t).trans (congrArg (Sigma.mk _) (Term.mono_refl _ t))))
      | _ => cases hk

theorem Subst.corr_box_self {σ : Signature} {Γ Δ : Ctx} (hT : ModalSys.T = true)
    {θ : Subst σ Δ} (hθ : Subst.Ok Γ θ) :
    Subst.Corr Γ.boxIn (Ctx.collapses_boxIn_self hT Δ) θ.box θ := by
  refine Subst.corr_of (Subst.ok_box hθ) ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      have hu := Ctx.boxIn_step_box hv
      change SubE.Sim T (θ.at (.step u .here)) ((θ.at u).unbox.collapse _)
      rw [show θ.at (.step u .here) = (θ.at u).proj .here from if_pos rfl,
        SubE.proj_here_eq hT (Subst.okRef_at hθ hu)]
      exact .refl _
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      change SubE.Sim T (θ.at u) ((θ.at u).keepE.collapse _)
      rw [SubE.keepE_collapse_self' hT hF hk (Subst.okRef_at hθ hu)]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

/-- A witness entry's content one view in, collapsed back at level 0, is the entry's identity
    content (M2). -/
theorem SubE.toWit_optBody_collapse_self {σ : Signature} {Δ : Ctx} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {z : VarSymb} {Z : VarType} (hz : Δ.boxIn.wit z = some Z) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z →
      (e.toWit.optBody z).collapse ((Ctx.collapses_boxIn_self hT Δ).optIn_zero hO hz) =
        e.atBody z
  | .ren w, _, _, hw => by
      have hw' : w = z := hw
      subst hw'
      change SubE.ren ((VarSymb.step w .dia).collapse 0) = SubE.ren (.step w .at)
      rw [VarSymb.collapse_dia_zero_opt hO]
  | .tm (.diatm x hx b), _, _, hw => by
      have hxz : x = z := hw
      subst hxz
      have hk := (Ctx.boxIn_wit.mp hz).2.1
      obtain ⟨Y, hY⟩ := id hx
      rw [show (SubE.tm (Term.diatm x hx b) : SubE σ Δ).toWit =
          WitE.tm x (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b) from dif_pos ⟨hO, hk⟩,
        show (WitE.tm x (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b) :
            WitE σ Δ.boxIn).optBody x =
          SubE.tm (Term.mono (Ctx.Le.refl _) (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY) b))
          from dif_pos rfl, Term.mono_refl,
        show (SubE.tm (Term.diatm x hx b) : SubE σ Δ).atBody x =
          SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) b)
          from dif_pos ⟨hT, hO, rfl⟩]
      change SubE.tm (Term.collapse _ (Term.mono _ b)) = _
      rw [Term.collapse_mono (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) _ _ (Ctx.Le.refl _) b,
        Term.mono_refl]
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

/-- ⭐At the T rule the `□` view's witnesses correspond to the possible objects' identity
    contents (M2). -/
theorem Subst.corrW_box_self {σ : Signature} {Γ Δ : Ctx} (hT : ModalSys.T = true)
    {θ : Subst σ Δ} (hθ : Subst.Ok Γ θ) :
    Subst.CorrW Γ.boxIn (Ctx.collapses_boxIn_self hT Δ) θ.box θ := by
  intro y X hy hO z hzi
  obtain ⟨-, hk, hr⟩ := Ctx.boxIn_wit.mp hy
  have he := Subst.okRef_at hθ hr
  have hzi' : (θ.at y).idxAlong [] = z := (SubE.idxAlong_toWit hO hk [] he).symm.trans hzi
  refine ⟨SubE.isWit_toWit hO hk he, hzi', ?_⟩
  obtain ⟨Z, hZ⟩ := WitE.wit_of (SubE.okW_toWit hO hk he) (SubE.isWit_toWit hO hk he) hzi
  refine ⟨Z, hZ, ?_⟩
  change SubE.Sim X ((θ.at y).atBody z) (((θ.at y).toWit.optBody z).collapse _)
  rw [SubE.toWit_optBody_collapse_self hT hO hZ he hzi']
  exact .refl _

/-- A possible object's content one view in, collapsed at level 0 onto its identity view, is its
    identity content (M2). -/
theorem SubE.diaBody_collapse_zero {σ : Signature} {Δ : Ctx} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {z : VarSymb} {Y : VarType} (hz : Δ.ref z = some (.VTypeDia Y)) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = z →
      (e.diaBody z).collapse (Ctx.collapses_diaIn_optInT hT hO Δ hz) = e.atBody z
  | .ren w, _, _, hw => by
      have hw' : w = z := hw
      subst hw'
      change SubE.ren ((VarSymb.step w .dia).collapse 0) = SubE.ren (.step w .at)
      rw [VarSymb.collapse_dia_zero_opt hO]
  | .tm (.diatm x hx b), _, _, hw => by
      have hxz : x = z := hw
      subst hxz
      rw [SubE.diaBody_diatm, show (SubE.tm (Term.diatm x hx b) : SubE σ Δ).atBody x =
        SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) b)
        from dif_pos ⟨hT, hO, rfl⟩]
      rfl
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

/-- A necessary object's content in the `◇_z` view, collapsed onto `z`'s identity view, is its
    value here (M2). -/
theorem SubE.unbox_collapse_zero {σ : Signature} {Δ : Ctx} (hT : ModalSys.T = true)
    (hO : ModalSys.Opt = true) {z : VarSymb} {Y : VarType} (hz : Δ.ref z = some (.VTypeDia Y)) :
    ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
      (e.unbox.mono (Ctx.le_boxIn_diaIn Δ z)).collapse (Ctx.collapses_diaIn_optInT hT hO Δ hz) =
        (e.proj .here).mono (Ctx.le_optInT Δ z)
  | .ren w, _, _ => by
      change SubE.ren ((VarSymb.inner w).collapse 0) = SubE.ren (.step w .here)
      rw [VarSymb.inner_collapse_zero]
  | .tm (.boxtm t), _, _ => by
      rw [SubE.proj_boxtm_here _ hT]
      exact congrArg SubE.tm (Term.collapse_mono (Ctx.collapses_boxIn_self hT Δ) _ _ _ t)
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.diatm _ _ _), _, he => nomatch he
  | .hide, _, he => False.elim he

/-- ⭐**The kept identity content, collapsed at the identity, is the identity content** (T and
    4 with `Opt`, docs §12.53): keep along the identity is the identity. -/
theorem SubE.keptAt_collapse_zero {σ : Signature} {Δ : Ctx} (hk : ModalSys.keepOpt = true)
    {z : VarSymb} {Y : VarType} (hz : Δ.ref z = some (.VTypeDia Y)) {e : SubE σ Δ}
    {X : VarType} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = z) :
    (e.keptAt hk z).collapse (Ctx.collapses_diaIn_optInT
      (ModalSys.keepOnly_flags (ModalSys.keepOpt_flags hk).1).1 (ModalSys.keepOpt_flags hk).2
      Δ hz) = e.atBody z := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  have hzk : Δ.boxIn.witT (.step z .keep) = some Y :=
    Ctx.witT_of hT hO (Ctx.ref_keep_of' hF hz VarType.keepable_dia)
  have hek := SubE.okRef_keepE' hF VarType.keepable_dia he
  have hwk : e.keepE.idxAlong [] = .step z .keep := by
    rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia he, SubE.idxAlong_keep_dia he, hw]
  unfold SubE.keptAt
  rw [SubE.collapse_mono ((Ctx.collapses_boxIn_self hT Δ).optInT hzk) _ _ (Ctx.Le.refl _),
    SubE.atBody_collapse (Ctx.collapses_boxIn_self hT Δ) hzk hek hwk,
    SubE.keepE_collapse_self' hT hF VarType.keepable_dia he]
  have key : ∀ (z' : VarSymb) (_ : z' = z) (M : (Δ.optInT z').Le (Δ.optInT z)),
      (e.atBody z').mono M = e.atBody z := by
    intro z' hz' M
    subst hz'
    cases e.atBody z' with
    | hide => rfl
    | ren _ => rfl
    | tm t => exact congrArg SubE.tm (Term.mono_refl _ t)
  exact key _ VarSymb.collapse_keep_zero _

/-- ⭐At level 0 the `◇_z` view of a substitution corresponds to its identity view (M2). -/
theorem Subst.corr_dia_optInT {σ : Signature} {ι₂ : VarSymb → VarSymb} {Δ₁ Δ₂ : Ctx}
    (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) {θ₂ : Subst σ Δ₂}
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) {x₁ : VarSymb} {X₁ : VarType}
    (hx₁ : Δ₁.ref x₁ = some (.VTypeDia X₁)) {z₂ : VarSymb} (hw₂ : (θ₂.at x₁).idxAlong [] = z₂)
    {Y : VarType} (hz₂ : Δ₂.ref z₂ = some (.VTypeDia Y)) :
    Subst.Corr (Δ₁.diaIn x₁) (Ctx.collapses_diaIn_optInT hT hO Δ₂ hz₂) (θ₂.dia x₁ z₂)
      (θ₂.optInT x₁ z₂) := by
  have hxT : Δ₁.witT x₁ = some X₁ := Ctx.witT_of hT hO hx₁
  refine Subst.corr_of (Subst.ok_dia hθ₂ ⟨X₁, hx₁⟩ hw₂) ?_
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, hu⟩ := Ctx.diaIn_dia hv
      rw [hx₁] at hu
      cases hu
      rw [VarSymb.collapse_dia_zero_opt hO, Subst.at_nonproj _ rfl, Subst.optInT_content]
      change SubE.Sim _ _ ((if u = u then (θ₂.at u).diaBody z₂ else SubE.hide).collapse _)
      rw [if_pos rfl, SubE.diaBody_collapse_zero hT hO hz₂ (Subst.okRef_at hθ₂ hx₁) hw₂]
      exact .refl _
  | .step u .box =>
      have hu := Ctx.boxIn_step_box (Γ := Δ₁) hv
      rw [VarSymb.collapse_level_zero rfl (by decide) (by decide)]
      change SubE.Sim T (((θ₂.optInT x₁ z₂).at u).proj .here)
        ((((θ₂.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ₂ z₂)).collapse _)
      rw [Subst.at_optInT_of hc₂ hxT hw₂ u _ hu, SubE.proj_mono,
        SubE.unbox_collapse_zero hT hO hz₂ (Subst.okRef_at hθ₂ hu)]
      exact .refl _
  | .step u .keep =>
      obtain ⟨hF, hu, hkp⟩ := Ctx.boxIn_keep (Γ := Δ₁) hv
      rw [VarSymb.collapse_keep_zero]
      change SubE.Sim T ((θ₂.optInT x₁ z₂).at u)
        ((((θ₂.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ₂ z₂)).collapse _)
      rw [Subst.at_optInT_of hc₂ hxT hw₂ u _ hu,
        SubE.collapse_mono (Ctx.collapses_boxIn_self hT Δ₂) _ _ (Ctx.le_optInT Δ₂ z₂),
        SubE.keepE_collapse_self' hT hF hkp (Subst.okRef_at hθ₂ hu)]
      exact .refl _
  | .step u .at =>
      obtain ⟨hk, rfl, hu⟩ := Ctx.diaIn_at hv
      rw [hx₁] at hu
      cases hu
      rw [VarSymb.collapse_at, VarSymb.collapse_keep_zero, Subst.at_nonproj _ rfl,
        Subst.optInT_content]
      change SubE.Sim _ _ ((if h : ModalSys.keepOpt = true ∧ VarSymb.step x₁ .keep =
        .step x₁ .keep then (θ₂.at x₁).keptAt h.1 z₂ else SubE.hide).collapse _)
      rw [dif_pos ⟨hk, rfl⟩, SubE.keptAt_collapse_zero hk hz₂ (Subst.okRef_at hθ₂ hx₁) hw₂]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

namespace SubE

variable {σ : Signature} {ι₂ : VarSymb → VarSymb} {Δ₁ Δ₂ : Ctx}

/-- Push an entry over `Δ₁` through `θ₂`. -/
def comp (θ₂ : Subst σ Δ₂) (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) :
    SubE σ Δ₁ → SubE σ Δ₂
  | .hide => .hide
  | .ren w => θ₂.at w
  | .tm s => .tm (Term.subst ι₂ θ₂ hθ₂ hc₂ s)

theorem toVar_tmSelf {Δ : Ctx} :
    ∀ (s : Term σ Δ .Var .var) (h : (SubE.tm s).OkRef .Var), (SubE.tm s).toVar h = s
  | .var _ _, _ => rfl
  | .func _, _ => rfl

variable (θ₂ : Subst σ Δ₂) (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂)

theorem okRef_comp : ∀ {e : SubE σ Δ₁} {T : VarType}, e.OkRef T → (e.comp θ₂ hθ₂ hc₂).OkRef T
  | .ren _, _, he => Subst.okRef_at hθ₂ he
  | .tm _, _, he => he
  | .hide, _, he => False.elim he

theorem toVar_comp : ∀ (e : SubE σ Δ₁) (he : e.OkRef .Var),
    Term.subst ι₂ θ₂ hθ₂ hc₂ (e.toVar he) = (e.comp θ₂ hθ₂ hc₂).toVar (okRef_comp θ₂ hθ₂ hc₂ he)
  | .ren _, _ => rfl
  | .tm (.var _ _), _ => (toVar_tmSelf _ _).symm
  | .tm (.func _), _ => (toVar_tmSelf _ _).symm
  | .tm .unit, h => nomatch h
  | .tm (.pair _ _), h => nomatch h
  | .tm (.boxtm _), h => nomatch h
  | .tm (.diatm _ _ _), h => nomatch h
  | .hide, h => False.elim h

theorem idxAlong_comp : ∀ {e : SubE σ Δ₁} {X : VarType}, e.OkRef (.VTypeDia X) →
    (e.comp θ₂ hθ₂ hc₂).idxAlong [] = ι₂ (e.idxAlong [])
  | .ren w, _, he => hc₂ w _ he [] (by up_free)
  | .tm (.diatm _ _ _), _, _ => rfl
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => False.elim he

theorem proj_comp : ∀ {e : SubE σ Δ₁} {U T : VarType} {s : Step}, e.OkRef U →
    s.isStruct = true → U.step s = some T →
    (e.comp θ₂ hθ₂ hc₂).proj s = (e.proj s).comp θ₂ hθ₂ hc₂
  | .ren w, _, _, s, _, hs, _ => by
      change (θ₂.at w).proj s = θ₂.at (.step w s)
      change _ = (if s.isStruct then (θ₂.at w).proj s else θ₂ (.step w s))
      rw [if_pos hs]
  | .hide, _, _, _, he, _, _ => False.elim he
  | .tm (T := U') s₀, U, T, s, he, hs, hst => by
      have hU : U' = U := he
      subst hU
      cases s with
      | fst =>
          cases s₀ <;> (try cases hst)
          rfl
      | snd =>
          cases s₀ <;> (try cases hst)
          rfl
      | box => cases hs
      | dia => cases hs
      | keep => cases hs
      | up _ _ => cases hs
      | «at» => cases hs
      | here =>
          cases s₀ with
          | boxtm t =>
              obtain ⟨hT, hAT⟩ := VarType.step_here hst
              subst hAT
              change (SubE.tm (Term.boxtm (Term.subst ι₂ θ₂.box (Subst.ok_box hθ₂)
                  (Subst.coh_box hθ₂ hc₂) t))).proj .here =
                ((SubE.tm (Term.boxtm t)).proj .here).comp θ₂ hθ₂ hc₂
              rw [proj_boxtm_here _ hT, proj_boxtm_here _ hT]
              exact tm_eq_of_sig (Term.collapse_subst (Ctx.collapses_boxIn_self hT Δ₁)
                (Ctx.collapses_boxIn_self hT Δ₂) θ₂.box (Subst.ok_box hθ₂)
                (Subst.coh_box hθ₂ hc₂) θ₂ hθ₂ hc₂ (Subst.corr_box_self hT hθ₂) t)
          | _ => cases hst

theorem unbox_comp (hk : ModalSys.keepOnly = false) : ∀ {e : SubE σ Δ₁} {A : VarType},
    e.OkRef (.VTypeBox A) →
    (e.comp θ₂ hθ₂ hc₂).unbox = e.unbox.comp θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
  | .ren w, _, _ => by
      change (θ₂.at w).unbox = θ₂.box.at w.inner
      rw [VarSymb.inner_box hk]
      rfl
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s
      rfl

theorem keepE_comp (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ₁} {A : VarType},
    e.OkRef (.VTypeBox A) →
    (e.comp θ₂ hθ₂ hc₂).keepE = e.keepE.comp θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
  | .ren _, _, _ => rfl
  | .hide, _, he => False.elim he
  | .tm (T := U) s, A, he => by
      have hU : U = .VTypeBox A := he
      subst hU
      cases s with
      | boxtm t =>
          change (SubE.tm (Term.boxtm (Term.subst ι₂ θ₂.box (Subst.ok_box hθ₂)
              (Subst.coh_box hθ₂ hc₂) t))).keepE =
            ((SubE.tm (Term.boxtm t)).keepE).comp θ₂.box (Subst.ok_box hθ₂)
              (Subst.coh_box hθ₂ hc₂)
          rw [keepE_tm _ hF, keepE_tm _ hF]
          exact tm_eq_of_sig (sig_boxtm (Term.shift_subst (Ctx.shifts_boxIn_boxIn hF Δ₁)
            (Ctx.shifts_boxIn_boxIn hF Δ₂) θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
            θ₂.box.box (Subst.ok_box (Subst.ok_box hθ₂))
            (Subst.coh_box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂))
            (Subst.shiftCorr_box_box hF hθ₂) t))

/-- `keepE_comp` at any keepable type: the kept witness `y.keep` goes to `(ι₂ y).keep`
    (coherence at the `keep` step), and the shifted body is substituted by the `◇_{y.keep}` view
    of `θ₂.box` (`Subst.shiftCorr_dia_keep`). -/
theorem keepE_comp' (hF : ModalSys.Four = true) : ∀ {e : SubE σ Δ₁} {T : VarType},
    T.keepable = true → e.OkRef T →
    (e.comp θ₂ hθ₂ hc₂).keepE = e.keepE.comp θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
  | .ren _, _, _, _ => rfl
  | .hide, _, _, he => False.elim he
  | .tm (T := U) s, T, hk, he => by
      have hU : U = T := he
      subst hU
      cases U with
      | VTypeBox A => exact keepE_comp θ₂ hθ₂ hc₂ hF (e := .tm s) rfl
      | VTypeDia A =>
          cases s with
          | diatm y hy t =>
              obtain ⟨X, hX⟩ := hy
              have hw : (θ₂.at y).idxAlong [] = ι₂ y := hc₂ y _ hX [] (by up_free)
              have hwk : (θ₂.box.at (.step y .keep)).idxAlong [] = .step (ι₂ y) .keep := by
                change ((θ₂.at y).keepE).idxAlong [] = _
                rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia (Subst.okRef_at hθ₂ hX),
                  SubE.idxAlong_keep_dia (Subst.okRef_at hθ₂ hX), hw]
              have hk₂ : ι₂ (.step y .keep) = .step (ι₂ y) .keep := by
                have h := hc₂ y _ hX [.keep] (by up_free)
                rw [SubE.idxAlong_keep_dia (Subst.okRef_at hθ₂ hX), hw] at h
                exact h.symm
              obtain ⟨X₂, hy₂⟩ := SubE.ref_witness (Subst.okRef_at hθ₂ hX) hw
              have hyk : ∃ X', Δ₁.boxIn.ref (.step y .keep) = some (.VTypeDia X') :=
                ⟨X, Ctx.ref_keep_of' hF hX VarType.keepable_dia⟩
              change (SubE.tm (Term.diatm (ι₂ y) _ (Term.subst ι₂ (θ₂.dia y (ι₂ y))
                  (Subst.ok_dia hθ₂ ⟨X, hX⟩ hw) (Subst.coh_dia hθ₂ hc₂ ⟨X, hX⟩) t))).keepE =
                ((SubE.tm (Term.diatm y ⟨X, hX⟩ t)).keepE).comp θ₂.box (Subst.ok_box hθ₂)
                  (Subst.coh_box hθ₂ hc₂)
              rw [keepE_dia _ _ _ hF, keepE_dia _ _ _ hF]
              refine SubE.tm_eq_of_sig (Eq.symm ((Term.subst_diatm_sig θ₂.box
                (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) hyk _ hk₂ hwk
                (Subst.ok_dia (Subst.ok_box hθ₂) hyk hwk)
                (hk₂ ▸ Subst.coh_dia (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) hyk)
                ⟨X₂, Ctx.ref_keep_of' hF hy₂ VarType.keepable_dia⟩).trans (sig_diatm ?_)))
              exact (Term.shift_subst (Ctx.shifts_diaIn_keep hF Δ₁ y)
                (Ctx.shifts_diaIn_keep hF Δ₂ (ι₂ y)) (θ₂.dia y (ι₂ y))
                (Subst.ok_dia hθ₂ ⟨X, hX⟩ hw) (Subst.coh_dia hθ₂ hc₂ ⟨X, hX⟩) _ _ _
                (Subst.shiftCorr_dia_keep hF hθ₂ ⟨X, hX⟩ hw) t).symm
      | _ => cases hk

theorem diaBody_comp {x₁ : VarSymb} (hx₁ : ∃ X, Δ₁.ref x₁ = some (.VTypeDia X))
    (hw : (θ₂.at x₁).idxAlong [] = ι₂ x₁) :
    ∀ {e : SubE σ Δ₁} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = x₁ →
    (e.diaBody x₁).comp (θ₂.dia x₁ (ι₂ x₁)) (Subst.ok_dia hθ₂ hx₁ hw)
        (Subst.coh_dia hθ₂ hc₂ hx₁) =
      (e.comp θ₂ hθ₂ hc₂).diaBody (ι₂ x₁)
  | .ren w, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      change (θ₂.dia w (ι₂ w)) (.step w .dia) = (θ₂.at w).diaBody (ι₂ w)
      change (if w = w then (θ₂.at w).diaBody (ι₂ w) else SubE.hide) = _
      rw [if_pos rfl]
  | .tm (.diatm y hy u), _, _, hyx => by
      have hyx' : y = x₁ := hyx
      subst hyx'
      rw [diaBody_diatm]
      change _ = SubE.diaBody (ι₂ y)
        (SubE.tm (Term.diatm (ι₂ y) _ (Term.subst ι₂ (θ₂.dia y (ι₂ y)) _ _ u)))
      exact (diaBody_diatm _ _ _).symm
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

/-- Weakening before `θ₂'` is weakening after `θ₂`, when `θ₂'` is `θ₂` weakened. -/
theorem comp_mono {Δ₁' Δ₂' : Ctx} (h : Δ₁.Le Δ₁') (h₂ : Δ₂.Le Δ₂') {ι₂' : VarSymb → VarSymb}
    (θ₂' : Subst σ Δ₂') (hθ₂' : Subst.Ok Δ₁' θ₂') (hc₂' : Subst.Coh ι₂' Δ₁' θ₂')
    (heq : ∀ w T, Δ₁.ref w = some T → θ₂'.at w = (θ₂.at w).mono h₂) :
    ∀ {e : SubE σ Δ₁} {T : VarType}, e.OkRef T →
      (e.mono h).comp θ₂' hθ₂' hc₂' = (e.comp θ₂ hθ₂ hc₂).mono h₂
  | .ren w, T, he => heq w T he
  | .hide, _, _ => rfl
  | .tm s, _, _ => by
      change SubE.tm (Term.subst ι₂' θ₂' hθ₂' hc₂' (Term.mono h s)) =
        SubE.tm (Term.mono h₂ (Term.subst ι₂ θ₂ hθ₂ hc₂ s))
      rw [Term.subst_mono, Term.mono_subst]
      exact tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _
        (fun w T hw => by rw [heq w T hw, Subst.at_mono]; exact .refl _) s)

/-- ⭐**A substituted possible object's identity content**: the entry's identity content pushed
    through `θ₂`'s identity view is the pushed entry's identity content (M2). -/
theorem atBody_comp (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) (θ₂ : Subst σ Δ₂)
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) {x₁ : VarSymb} {X₁ : VarType}
    (hx₁ : Δ₁.witT x₁ = some X₁) (hw₂ : (θ₂.at x₁).idxAlong [] = ι₂ x₁) :
    ∀ {e : SubE σ Δ₁} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = x₁ →
      (e.atBody x₁).comp (θ₂.optInT x₁ (ι₂ x₁)) (Subst.ok_optInT hθ₂ hx₁ hw₂)
          (Subst.coh_optInT hθ₂ hc₂ hx₁) =
        (e.comp θ₂ hθ₂ hc₂).atBody (ι₂ x₁)
  | .ren w, _, _, hw => by
      have hw' : w = x₁ := hw
      subst hw'
      change (θ₂.optInT w (ι₂ w)).at (.step w .at) = (θ₂.at w).atBody (ι₂ w)
      rw [Subst.at_nonproj _ rfl, Subst.optInT_content]
  | .tm (.diatm x hx b), _, _, hw => by
      have hxz : x = x₁ := hw
      subst hxz
      obtain ⟨X₀, hr⟩ := id hx
      obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ₂ hr) hw₂
      rw [show (SubE.tm (Term.diatm x hx b) : SubE σ Δ₁).atBody x =
        SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) b)
        from dif_pos ⟨hT, hO, rfl⟩]
      change SubE.tm (Term.subst ι₂ _ _ _ _) =
        (SubE.tm (Term.diatm (ι₂ x) _ (Term.subst ι₂ (θ₂.dia x (ι₂ x))
          (Subst.ok_dia hθ₂ hx hw₂) (Subst.coh_dia hθ₂ hc₂ hx) b))).atBody (ι₂ x)
      rw [show (SubE.tm (Term.diatm (ι₂ x) ⟨Y, hY⟩ (Term.subst ι₂ (θ₂.dia x (ι₂ x))
          (Subst.ok_dia hθ₂ hx hw₂) (Subst.coh_dia hθ₂ hc₂ hx) b)) : SubE σ Δ₂).atBody (ι₂ x) =
        SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT hT hO Δ₂ hY)
          (Term.subst ι₂ (θ₂.dia x (ι₂ x)) (Subst.ok_dia hθ₂ hx hw₂) (Subst.coh_dia hθ₂ hc₂ hx) b))
        from dif_pos ⟨hT, hO, rfl⟩]
      exact tm_eq_of_sig (Term.collapse_subst (Ctx.collapses_diaIn_optInT hT hO Δ₁ hr)
        (Ctx.collapses_diaIn_optInT hT hO Δ₂ hY) (θ₂.dia x (ι₂ x)) (Subst.ok_dia hθ₂ hx hw₂)
        (Subst.coh_dia hθ₂ hc₂ hx) (θ₂.optInT x (ι₂ x)) (Subst.ok_optInT hθ₂ hx₁ hw₂)
        (Subst.coh_optInT hθ₂ hc₂ hx₁)
        (Subst.corr_dia_optInT hT hO hθ₂ hc₂ hr hw₂ hY) b).symm
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => False.elim he

end SubE

/-- `θ.dia` weakened into the witness view is the witness view of `θ.box`: the content's entry is
    the body either way (`SubE.toWit_optBody`). -/
theorem Subst.simT_dia_box_optIn {σ : Signature} {Δ₁ Δ₂ : Ctx} {θ₂ : Subst σ Δ₂}
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false)
    {z ιz : VarSymb} {Z : VarType}
    (hZ : Δ₁.ref z = some (.VTypeDia Z)) (L : (Δ₂.diaIn ιz).Le (Δ₂.boxIn.optIn ιz)) :
    Subst.SimT (Δ₁.diaIn z) ((θ₂.dia z ιz).mono L) (θ₂.box.optIn z ιz) := by
  refine Subst.simT_of ?_
  intro v T _ hv
  match v with
  | .step u .dia =>
      obtain ⟨-, rfl, hu⟩ := Ctx.diaIn_dia hv
      rw [hZ] at hu
      cases hu
      change SubE.Sim Z (SubE.mono L (if u = u then (θ₂.at u).diaBody ιz else SubE.hide))
        (θ₂.box.optIn u ιz (.step u .dia))
      rw [if_pos rfl, Subst.optIn_content]
      change SubE.Sim Z _ (((θ₂.at u).toWit).optBody ιz)
      rw [SubE.toWit_optBody hO hk ιz (Subst.okRef_at hθ₂ hZ) L]
      exact .refl _
  | .step u .at =>
      have := (Ctx.diaIn_at hv).1
      rw [hk] at this
      cases this
  | .step u .box =>
      change SubE.Sim T (SubE.mono L (((θ₂.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ₂ ιz)))
        (θ₂.box.optIn z ιz (.step u .box))
      rw [Subst.optIn_ne θ₂.box ιz (fun h => by cases h)]
      change SubE.Sim T _ (((θ₂.at u).unbox).mono _)
      simp only [SubE.mono_mono]
      exact .refl _
  | .step u .keep =>
      change SubE.Sim T (SubE.mono L (((θ₂.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ₂ ιz)))
        (θ₂.box.optIn z ιz (.step u .keep))
      rw [Subst.optIn_ne θ₂.box ιz (fun h => by cases h)]
      change SubE.Sim T _ (((θ₂.at u).keepE).mono _)
      simp only [SubE.mono_mono]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem SubE.mono_rfl {σ : Signature} {Δ : Ctx} (h : Δ.Le Δ) : ∀ e : SubE σ Δ, e.mono h = e
  | .hide => rfl
  | .ren _ => rfl
  | .tm s => congrArg SubE.tm (Term.mono_refl h s)

theorem WitE.mono_rfl {σ : Signature} {Δ : Ctx} (h : Δ.Le Δ) : ∀ e : WitE σ Δ, e.mono h = e
  | .hide => rfl
  | .ren _ => rfl
  | .tm z b => congrArg (WitE.tm z) (Term.mono_refl _ b)
  | .absent => rfl
  | .val t => congrArg WitE.val (Term.mono_refl _ t)

theorem WitE.val_eq_of_sig {σ : Signature} {Δ : Ctx} {A : VarType} {a a' : Ann A}
    {t : Term σ Δ A a} {t' : Term σ Δ A a'}
    (h : (⟨a, t⟩ : Σ c, Term σ Δ A c) = ⟨a', t'⟩) : WitE.val t = WitE.val t' := by
  cases h
  rfl

namespace WitE

variable {σ : Signature} {ι₂ : VarSymb → VarSymb} {Δ₁ Δ₂ : Ctx}

/-- Push a witness entry over `Δ₁` through `θ₂`: a witness to its entry, a body substituted in the
    witness's view (or, where `θ₂` reads the witness as an optional value, the body read at it),
    its new name the index map's (as `SubE.comp`); an optional value to the value pushed. -/
def comp (θ₂ : Subst σ Δ₂) (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) :
    WitE σ Δ₁ → WitE σ Δ₂
  | .hide => .hide
  | .ren z => θ₂.wit z
  | .tm z b =>
      if h : ModalSys.Opt = true ∧ (Δ₁.wit z).isSome = true then
        if hw : (θ₂.wit z).isWit = true then
          .tm (ι₂ z) (Term.subst ι₂ (θ₂.optIn z (ι₂ z))
            (Subst.ok_optIn hθ₂ h.1 (Option.some_get h.2).symm
              (hc₂.wit h.1 z _ (Option.some_get h.2).symm [] (WitE.lands_nil hw) (by up_free)) hw)
            (Subst.coh_optIn hθ₂ hc₂ h.1 (Option.some_get h.2).symm hw) b)
        else if hv : (θ₂.wit z).isVal = true then
          .val (Term.subst ι₂ (θ₂.optVal z)
            (Subst.ok_optVal hθ₂ h.1 (Option.some_get h.2).symm hv)
            (Subst.coh_optVal hθ₂ hc₂ h.1 (Option.some_get h.2).symm hv) b)
        else .absent
      else .hide
  | .absent => .absent
  | .val t => .val (Term.subst ι₂ θ₂ hθ₂ hc₂ t)

variable (θ₂ : Subst σ Δ₂) (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂)

theorem comp_tm (hO : ModalSys.Opt = true) {z : VarSymb} {X : VarType} (hz : Δ₁.wit z = some X)
    {A : VarType} {a : Ann A} (b : Term σ (Δ₁.optIn z) A a) (hw : (θ₂.wit z).isWit = true) :
    (WitE.tm z b).comp θ₂ hθ₂ hc₂ = .tm (ι₂ z) (Term.subst ι₂ (θ₂.optIn z (ι₂ z))
      (Subst.ok_optIn hθ₂ hO hz (hc₂.wit hO z X hz [] (WitE.lands_nil hw) (by up_free)) hw)
      (Subst.coh_optIn hθ₂ hc₂ hO hz hw) b) :=
  (dif_pos ⟨hO, by rw [hz]; rfl⟩).trans (dif_pos hw)

theorem comp_tm_val (hO : ModalSys.Opt = true) {z : VarSymb} {X : VarType}
    (hz : Δ₁.wit z = some X) {A : VarType} {a : Ann A} (b : Term σ (Δ₁.optIn z) A a)
    (hw : (θ₂.wit z).isWit = false) (hv : (θ₂.wit z).isVal = true) :
    (WitE.tm z b).comp θ₂ hθ₂ hc₂ = .val (Term.subst ι₂ (θ₂.optVal z)
      (Subst.ok_optVal hθ₂ hO hz hv) (Subst.coh_optVal hθ₂ hc₂ hO hz hv) b) :=
  by
    change dite _ _ _ = _
    rw [dif_pos ⟨hO, by rw [hz]; rfl⟩,
      dif_neg (show ¬ (θ₂.wit z).isWit = true by rw [hw]; decide), dif_pos hv]

theorem comp_tm_absent (hO : ModalSys.Opt = true) {z : VarSymb} {X : VarType}
    (hz : Δ₁.wit z = some X) {A : VarType} {a : Ann A} (b : Term σ (Δ₁.optIn z) A a)
    (hw : (θ₂.wit z).isWit = false) (hv : (θ₂.wit z).isVal = false) :
    (WitE.tm z b).comp θ₂ hθ₂ hc₂ = .absent :=
  by
    change dite _ _ _ = _
    rw [dif_pos ⟨hO, by rw [hz]; rfl⟩,
      dif_neg (show ¬ (θ₂.wit z).isWit = true by rw [hw]; decide),
      dif_neg (show ¬ (θ₂.wit z).isVal = true by rw [hv]; decide)]

/-- An entry landing on the witness `x₁`, pushed through `θ₂`, is of the kind of `θ₂`'s entry
    there. -/
theorem comp_kind (hO : ModalSys.Opt = true) {x₁ : VarSymb} {X₁ : VarType}
    (hx₁ : Δ₁.wit x₁ = some X₁) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X → e.isWit = true → e.idxAlong [] = x₁ →
      (e.comp θ₂ hθ₂ hc₂).isWit = (θ₂.wit x₁).isWit ∧
        (e.comp θ₂ hθ₂ hc₂).isVal = (θ₂.wit x₁).isVal
  | .ren w, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      exact ⟨rfl, rfl⟩
  | .tm w b, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      have hok := hθ₂.wit hO w X₁ hx₁
      revert hok
      cases hθ : θ₂.wit w with
      | hide => intro h; exact False.elim h
      | ren z =>
          intro _
          have hw : (θ₂.wit w).isWit = true := by rw [hθ]; rfl
          rw [comp_tm θ₂ hθ₂ hc₂ hO hx₁ b hw]
          exact ⟨rfl, rfl⟩
      | tm z c =>
          intro _
          have hw : (θ₂.wit w).isWit = true := by rw [hθ]; rfl
          rw [comp_tm θ₂ hθ₂ hc₂ hO hx₁ b hw]
          exact ⟨rfl, rfl⟩
      | absent =>
          intro _
          rw [comp_tm_absent θ₂ hθ₂ hc₂ hO hx₁ b (by rw [hθ]; rfl) (by rw [hθ]; rfl)]
          exact ⟨rfl, rfl⟩
      | val t =>
          intro _
          rw [comp_tm_val θ₂ hθ₂ hc₂ hO hx₁ b (by rw [hθ]; rfl) (by rw [hθ]; rfl)]
          exact ⟨rfl, rfl⟩
  | .absent, _, _, h, _ => nomatch h
  | .val _, _, _, h, _ => nomatch h
  | .hide, _, he, _, _ => False.elim he

/-- An entry landing on `x₁`, pushed where `θ₂` reads `x₁` as a present value, is a present
    value. -/
theorem isVal_comp (hO : ModalSys.Opt = true) {x₁ : VarSymb} {X₁ : VarType}
    (hx₁ : Δ₁.wit x₁ = some X₁) (hv₂ : (θ₂.wit x₁).isVal = true) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X → e.isWit = true → e.idxAlong [] = x₁ →
      (e.comp θ₂ hθ₂ hc₂).isVal = true
  | .ren w, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      exact hv₂
  | .tm w b, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      have hw₀ : (θ₂.wit w).isWit = false := by
        obtain ⟨A, a, t, he⟩ := WitE.exists_val hv₂
        rw [he]; rfl
      rw [comp_tm_val θ₂ hθ₂ hc₂ hO hx₁ b hw₀ hv₂]
      rfl
  | .absent, _, _, h, _ => nomatch h
  | .val _, _, _, h, _ => nomatch h
  | .hide, _, he, _, _ => False.elim he

/-- The pushed entry lands on a witness exactly when the entry does and `θ₂` keeps its witness;
    it is a present value when the entry is one or `θ₂` reads its witness as one. -/
theorem isWit_comp : ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X →
    (e.comp θ₂ hθ₂ hc₂).isWit = true → e.isWit = true
  | .ren _, _, _, _ => rfl
  | .tm _ _, _, _, _ => rfl
  | .absent, _, _, h => nomatch h
  | .val _, _, _, h => nomatch h
  | .hide, _, he, _ => False.elim he

theorem idxAlong_comp (hO : ModalSys.Opt = true) : ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X →
    (e.comp θ₂ hθ₂ hc₂).isWit = true → (e.comp θ₂ hθ₂ hc₂).idxAlong [] = ι₂ (e.idxAlong [])
  | .ren z, X, he, hw => hc₂.wit hO z X he [] (WitE.lands_nil hw) (by up_free)
  | .tm z b, _, he, hw => by
      obtain ⟨Z, hZ⟩ := he.1
      by_cases hw₂ : (θ₂.wit z).isWit = true
      · rw [comp_tm θ₂ hθ₂ hc₂ hO hZ b hw₂]
        rfl
      · have hw₂' : (θ₂.wit z).isWit = false := Bool.eq_false_iff.mpr hw₂
        by_cases hv₂ : (θ₂.wit z).isVal = true
        · rw [comp_tm_val θ₂ hθ₂ hc₂ hO hZ b hw₂' hv₂] at hw
          cases hw
        · rw [comp_tm_absent θ₂ hθ₂ hc₂ hO hZ b hw₂' (Bool.eq_false_iff.mpr hv₂)] at hw
          cases hw
  | .absent, _, _, hw => nomatch hw
  | .val _, _, _, hw => nomatch hw
  | .hide, _, he, _ => False.elim he

/-- Weakening before `θ₂'` is weakening after `θ₂`, when `θ₂'` is `θ₂` weakened (as
    `SubE.comp_mono`). -/
theorem comp_mono (hO : ModalSys.Opt = true) {Δ₁' Δ₂' : Ctx} (h : Δ₁.Le Δ₁') (h₂ : Δ₂.Le Δ₂')
    {ι₂' : VarSymb → VarSymb} (θ₂' : Subst σ Δ₂') (hθ₂' : Subst.Ok Δ₁' θ₂')
    (hc₂' : Subst.Coh ι₂' Δ₁' θ₂')
    (heq : ∀ w T, Δ₁.ref w = some T → θ₂'.at w = (θ₂.at w).mono h₂)
    (hweq : ∀ z X, Δ₁.wit z = some X → θ₂'.wit z = (θ₂.wit z).mono h₂) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X →
      (e.mono h).comp θ₂' hθ₂' hc₂' = (e.comp θ₂ hθ₂ hc₂).mono h₂
  | .hide, _, _ => rfl
  | .ren z, X, he => hweq z X he
  | .absent, _, _ => rfl
  | .val t, _, _ => by
      change WitE.val (Term.subst ι₂' θ₂' hθ₂' hc₂' (Term.mono h t)) =
        WitE.val (Term.mono h₂ (Term.subst ι₂ θ₂ hθ₂ hc₂ t))
      rw [Term.subst_mono, Term.mono_subst]
      exact val_eq_of_sig (Term.subst_congr _ _ _ _ _ _
        (fun w T hw => by rw [heq w T hw, Subst.at_mono]; exact .refl _) t)
  | .tm z b, _, he => by
      obtain ⟨Z, hZ⟩ := he.1
      have hZ' : Δ₁'.wit z = some Z := h.wit z Z hZ
      have hm : ∀ c : Bool, (θ₂.wit z).isWit = c → (θ₂'.wit z).isWit = c := fun c hc => by
        rw [hweq z Z hZ, WitE.isWit_mono]; exact hc
      have hmv : ∀ c : Bool, (θ₂.wit z).isVal = c → (θ₂'.wit z).isVal = c := fun c hc => by
        rw [hweq z Z hZ, WitE.isVal_mono]; exact hc
      change (WitE.tm z (Term.mono (h.optIn z) b)).comp θ₂' hθ₂' hc₂' = _
      by_cases hw : (θ₂.wit z).isWit = true
      · have hι : ι₂' z = ι₂ z := by
          have h' := hc₂'.wit hO z Z hZ' [] (WitE.lands_nil (hm true hw)) (by up_free)
          rw [hweq z Z hZ, WitE.idxAlong_mono, hc₂.wit hO z Z hZ [] (WitE.lands_nil hw)
              (by up_free)] at h'
          exact h'.symm
        rw [comp_tm θ₂' hθ₂' hc₂' hO hZ' _ (hm true hw), comp_tm θ₂ hθ₂ hc₂ hO hZ b hw]
        have key : ∀ (z' : VarSymb) (_hz : z' = ι₂ z)
            (p : Subst.Ok (Δ₁'.optIn z) (θ₂'.optIn z z'))
            (q : Subst.Coh ι₂' (Δ₁'.optIn z) (θ₂'.optIn z z')),
            WitE.tm z' (Term.subst ι₂' (θ₂'.optIn z z') p q (Term.mono (h.optIn z) b)) =
              (WitE.tm (ι₂ z) (Term.subst ι₂ (θ₂.optIn z (ι₂ z))
                (Subst.ok_optIn hθ₂ hO hZ (hc₂.wit hO z Z hZ [] (WitE.lands_nil hw)
                    (by up_free)) hw)
                (Subst.coh_optIn hθ₂ hc₂ hO hZ hw) b)).mono h₂ := by
          intro z' hz p q
          subst hz
          change _ = WitE.tm (ι₂ z) (Term.mono (h₂.optIn (ι₂ z)) _)
          refine WitE.tm_eq_of_sig ?_
          rw [Term.subst_mono, Term.mono_subst]
          refine Term.subst_congr _ _ _ _ _ _ (Subst.simT_of fun v T hlp hv => ?_) b
          change SubE.Sim T (θ₂'.optIn z (ι₂ z) v)
            (SubE.mono (h₂.optIn (ι₂ z)) (θ₂.optIn z (ι₂ z) v))
          by_cases hc : v = .step z .dia
          · subst hc
            rw [Subst.optIn_content, Subst.optIn_content, hweq z Z hZ, ← WitE.optBody_mono]
            exact .refl _
          · rw [Ctx.optIn_ne hc] at hv
            rw [Subst.optIn_ne θ₂' _ hc, Subst.optIn_ne θ₂ _ hc, ← Subst.at_nonproj θ₂' hlp,
              heq v T ((Ctx.ref_nonproj Δ₁ hlp).trans hv), Subst.at_nonproj θ₂ hlp]
            simp only [SubE.mono_mono]
            exact .refl _
        exact key (ι₂' z) hι _ _
      · have hw₀ : (θ₂.wit z).isWit = false := Bool.eq_false_iff.mpr hw
        by_cases hv : (θ₂.wit z).isVal = true
        · rw [comp_tm_val θ₂' hθ₂' hc₂' hO hZ' _ (hm false hw₀) (hmv true hv),
            comp_tm_val θ₂ hθ₂ hc₂ hO hZ b hw₀ hv]
          change _ = WitE.val (Term.mono h₂ _)
          refine WitE.val_eq_of_sig ?_
          rw [Term.subst_mono, Term.mono_subst]
          refine Term.subst_congr _ _ _ _ _ _ (Subst.simT_of fun v T hlp hv' => ?_) b
          change SubE.Sim T (θ₂'.optVal z v) (SubE.mono h₂ (θ₂.optVal z v))
          by_cases hc : v = .step z .dia
          · subst hc
            rw [Subst.optVal_content, Subst.optVal_content, hweq z Z hZ, WitE.valBody_mono]
            exact .refl _
          · rw [Ctx.optIn_ne hc] at hv'
            rw [Subst.optVal_ne θ₂' hc, Subst.optVal_ne θ₂ hc, ← Subst.at_nonproj θ₂' hlp,
              heq v T ((Ctx.ref_nonproj Δ₁ hlp).trans hv'), Subst.at_nonproj θ₂ hlp]
            exact .refl _
        · have hv₀ : (θ₂.wit z).isVal = false := Bool.eq_false_iff.mpr hv
          rw [comp_tm_absent θ₂' hθ₂' hc₂' hO hZ' _ (hm false hw₀) (hmv false hv₀),
            comp_tm_absent θ₂ hθ₂ hc₂ hO hZ b hw₀ hv₀]
          rfl

/-- The content of a re-opened witness, pushed through `θ₂`'s witness view, is the content of the
    pushed witness (as `SubE.diaBody_comp`). -/
theorem optBody_comp (hO : ModalSys.Opt = true) {x₁ : VarSymb} {X₁ : VarType}
    (hx₁ : Δ₁.wit x₁ = some X₁) (hwt : (θ₂.wit x₁).isWit = true) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X → e.isWit = true → e.idxAlong [] = x₁ →
      (e.optBody x₁).comp (θ₂.optIn x₁ (ι₂ x₁))
          (Subst.ok_optIn hθ₂ hO hx₁ (hc₂.wit hO x₁ X₁ hx₁ [] (WitE.lands_nil hwt)
              (by up_free)) hwt)
          (Subst.coh_optIn hθ₂ hc₂ hO hx₁ hwt) =
        (e.comp θ₂ hθ₂ hc₂).optBody (ι₂ x₁)
  | .ren w, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      change (θ₂.optIn w (ι₂ w)) (.step w .dia) = (θ₂.wit w).optBody (ι₂ w)
      exact Subst.optIn_content θ₂ w (ι₂ w)
  | .tm w b, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      rw [show (WitE.tm w b : WitE σ Δ₁).optBody w = SubE.tm (Term.mono (Ctx.Le.refl _) b)
          from dif_pos rfl, Term.mono_refl, comp_tm θ₂ hθ₂ hc₂ hO hx₁ b hwt,
        show (WitE.tm (ι₂ w) (Term.subst ι₂ (θ₂.optIn w (ι₂ w))
            (Subst.ok_optIn hθ₂ hO hx₁ (hc₂.wit hO w X₁ hx₁ [] (WitE.lands_nil hwt)
                (by up_free)) hwt)
            (Subst.coh_optIn hθ₂ hc₂ hO hx₁ hwt) b) : WitE σ Δ₂).optBody (ι₂ w) =
          SubE.tm (Term.mono (Ctx.Le.refl _) (Term.subst ι₂ (θ₂.optIn w (ι₂ w))
            (Subst.ok_optIn hθ₂ hO hx₁ (hc₂.wit hO w X₁ hx₁ [] (WitE.lands_nil hwt)
                (by up_free)) hwt)
            (Subst.coh_optIn hθ₂ hc₂ hO hx₁ hwt) b)) from dif_pos rfl, Term.mono_refl]
      rfl
  | .absent, _, _, h, _ => nomatch h
  | .val _, _, _, h, _ => nomatch h
  | .hide, _, he, _, _ => False.elim he

end WitE

/-- The witness entry of a pushed entry is the pushed witness entry, one view in. -/
theorem SubE.toWit_comp {σ : Signature} {ι₂ : VarSymb → VarSymb} {Δ₁ Δ₂ : Ctx}
    (θ₂ : Subst σ Δ₂) (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂)
    (hO : ModalSys.Opt = true) (hk : ModalSys.keepOpt = false) :
    ∀ {e : SubE σ Δ₁} {X : VarType}, e.OkRef (.VTypeDia X) →
      (e.comp θ₂ hθ₂ hc₂).toWit = e.toWit.comp θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
  | .ren _, _, _ => rfl
  | .tm (.diatm z hz b), _, _ => by
      obtain ⟨Z, hZ⟩ := hz
      have hw : (θ₂.at z).idxAlong [] = ι₂ z := hc₂ z _ hZ [] (by up_free)
      obtain ⟨Y, hY⟩ := SubE.ref_witness (Subst.okRef_at hθ₂ hZ) hw
      have hzb : Δ₁.boxIn.wit z = some Z := Ctx.boxIn_wit.mpr ⟨hO, hk, hZ⟩
      change SubE.toWit (SubE.tm (Term.diatm (ι₂ z) ⟨Y, hY⟩ (Term.subst ι₂ (θ₂.dia z (ι₂ z))
          (Subst.ok_dia hθ₂ ⟨Z, hZ⟩ hw) (Subst.coh_dia hθ₂ hc₂ ⟨Z, hZ⟩) b))) =
        WitE.comp θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
          (SubE.toWit (SubE.tm (Term.diatm z ⟨Z, hZ⟩ b)))
      rw [show SubE.toWit (SubE.tm (Term.diatm (ι₂ z) ⟨Y, hY⟩ (Term.subst ι₂ (θ₂.dia z (ι₂ z))
            (Subst.ok_dia hθ₂ ⟨Z, hZ⟩ hw) (Subst.coh_dia hθ₂ hc₂ ⟨Z, hZ⟩) b))) =
          WitE.tm (ι₂ z) (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hY)
            (Term.subst ι₂ (θ₂.dia z (ι₂ z))
              (Subst.ok_dia hθ₂ ⟨Z, hZ⟩ hw) (Subst.coh_dia hθ₂ hc₂ ⟨Z, hZ⟩) b))
            from dif_pos ⟨hO, hk⟩,
        show SubE.toWit (SubE.tm (Term.diatm z ⟨Z, hZ⟩ b)) =
          WitE.tm z (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hZ) b) from dif_pos ⟨hO, hk⟩,
        WitE.comp_tm θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) hO hzb _
          (SubE.isWit_toWit hO hk (Subst.okRef_at hθ₂ hZ))]
      refine congrArg (WitE.tm (ι₂ z)) ?_
      rw [Term.mono_subst, Term.subst_mono]
      exact Term.subst_congr_eq _ _ _ _ _ _
        (Subst.simT_dia_box_optIn hθ₂ hO hk hZ (Ctx.le_diaIn_boxIn_optIn hO hY)) b
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => False.elim he

namespace Subst

variable {σ : Signature} {ι₁ ι₂ ι₃ : VarSymb → VarSymb} {Γ Δ₁ Δ₂ : Ctx}

/-- A home level's coherence, read off the home clause, with the level's own index map. -/
theorem cohA {G H : Ctx} {l : SubstLevel σ H}
    (h : ∃ ι', Ok G l.toSubstA ∧ CohL ι' G l.toSubstA) :
    Coh (canonIdx G l.toSubstA) G l.toSubstA :=
  ⟨h.choose_spec.2.canon, fun _ => by
    rcases G with ⟨_, _, _, _, _ | G₀⟩
    · trivial
    · exact homesFitC_absent G₀ _⟩

open Classical in
/-- Two home levels composed: present where both are and the second fits the first's home
    (decided classically, as the home clause has it). -/
noncomputable def compO {G H : Ctx} :
    Option (SubstLevel σ G) → Option (SubstLevel σ H) → Option (SubstLevel σ H)
  | some l₁, some l₂ =>
      if h : ∃ ι', Ok G l₂.toSubstA ∧ CohL ι' G l₂.toSubstA then
        some ⟨fun v => (l₁.ty v).comp l₂.toSubstA h.choose_spec.1 (cohA h),
          fun y => (l₁.wit y).comp l₂.toSubstA h.choose_spec.1 (cohA h)⟩
      else none
  | _, _ => none

/-- Two substitutions' homes composed, level by level above the first's target home `G`. -/
noncomputable def compStackC : (G : Ctx) → {o : Option Ctx} → SubstStack σ (some G) →
    SubstStack σ o → SubstStack σ o
  | _, none, _, _ => PUnit.unit
  | ⟨_, _, _, _, none⟩, some H, st₁, st₂ =>
      SubstStack.push (H := H) (compO st₁.top st₂.top) (SubstStack.absent σ H.home)
  | ⟨_, _, _, _, some G₀⟩, some H, st₁, st₂ =>
      SubstStack.push (H := H) (compO st₁.top st₂.top) (compStackC G₀ st₁.rest st₂.rest)
termination_by structural G => G

/-- ⭐**Two substitutions' homes composed** (docs §12.67, 3g), level by level; absent where the
    first has no home. -/
noncomputable def compStack : (o₁ : Option Ctx) → {o₂ : Option Ctx} → SubstStack σ o₁ →
    SubstStack σ o₂ → SubstStack σ o₂
  | none, o₂, _, _ => SubstStack.absent σ o₂
  | some G, _, st₁, st₂ => compStackC G st₁ st₂

/-- The composite entries, and with `⇑` in force the composite homes. -/
noncomputable def comp (θ₁ : Subst σ Δ₁) (θ₂ : Subst σ Δ₂) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) : Subst σ Δ₂ where
  ty v := (θ₁ v).comp θ₂ hθ₂ hc₂
  wit y := (θ₁.wit y).comp θ₂ hθ₂ hc₂
  home hU := compStack Δ₁.home (θ₁.home hU) (θ₂.home hU)

theorem at_comp {θ₁ : Subst σ Δ₁} (hθ₁ : Ok Γ θ₁) (θ₂ : Subst σ Δ₂) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) :
    ∀ {v : VarSymb} {T : VarType}, Γ.ref v = some T →
      (θ₁.comp θ₂ hθ₂ hc₂).at v = (θ₁.at v).comp θ₂ hθ₂ hc₂ := by
  intro v
  induction v with
  | root r => intro T _; rfl
  | step v s ih =>
      intro T hv
      simp only [Ctx.ref] at hv
      simp only [Subst.at]
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U =>
            rw [hU] at hv
            rw [ih hU]
            exact SubE.proj_comp θ₂ hθ₂ hc₂ (okRef_at hθ₁ hU) hs hv
      · rfl

theorem at_eq_mono_of {Δ Δ' : Ctx} {θ : Subst σ Δ} {θ' : Subst σ Δ'} (h : Δ'.Le Δ)
    (hvis : ∀ v T, v.lastProj = false → Γ v = some T → θ v = (θ' v).mono h) :
    ∀ v T, Γ.ref v = some T → θ.at v = (θ'.at v).mono h := by
  intro v
  induction v with
  | root r => intro T hv; exact hvis _ _ rfl hv
  | step v s ih =>
      intro T hv
      simp only [Ctx.ref] at hv
      simp only [Subst.at]
      split_ifs at hv ⊢ with hs
      · cases hU : Γ.ref v with
        | none => rw [hU] at hv; cases hv
        | some U => rw [ih U hU, SubE.proj_mono]
      · exact hvis _ _ (show (VarSymb.step v s).lastProj = false from Bool.eq_false_iff.mpr hs) hv

theorem dia_eq_box_mono (θ₂ : Subst σ Δ₂) (x₁ y : VarSymb) :
    ∀ v T, Δ₁.boxIn.ref v = some T →
      (θ₂.dia x₁ y).at v = (θ₂.box.at v).mono (Ctx.le_boxIn_diaIn Δ₂ y) :=
  at_eq_mono_of _ fun v T _ hv => by
    match v with
    | .step u .box => rfl
    | .step u .keep => rfl
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv

/-- Under T and 4 with `Opt`, `θ.dia` restricted to the identity view of the kept object is that
    view of `θ.box` (docs §12.53). -/
theorem dia_eq_optInT_mono (hk : ModalSys.keepOpt = true) (θ₂ : Subst σ Δ₂) (x₁ y z : VarSymb)
    (hz : z = .step y .keep) (L : (Δ₂.boxIn.optInT z).Le (Δ₂.diaIn y)) :
    ∀ v T, (Δ₁.boxIn.optInT (.step x₁ .keep)).ref v = some T →
      (θ₂.dia x₁ y).at v = ((θ₂.box.optInT (.step x₁ .keep) z).at v).mono L := by
  subst hz
  refine at_eq_mono_of _ fun v T _ hv => ?_
  by_cases hc : v = .step (.step x₁ .keep) .at
  · subst hc
    change (if h : ModalSys.keepOpt = true ∧ VarSymb.step x₁ .keep = .step x₁ .keep then
        (θ₂.at x₁).keptAt h.1 y else SubE.hide) = _
    rw [dif_pos ⟨hk, rfl⟩, Subst.optInT_content]
    rfl
  · rw [Ctx.optInT_ne hc] at hv
    rw [Subst.optInT_ne _ _ hc]
    match v with
    | .step u .box =>
        change ((θ₂.at u).unbox).mono _ = ((((θ₂.at u).unbox)).mono _).mono _
        rw [SubE.mono_mono]
    | .step u .keep =>
        change ((θ₂.at u).keepE).mono _ = ((((θ₂.at u).keepE)).mono _).mono _
        rw [SubE.mono_mono]
    | .root _ => cases hv
    | .step _ .fst => cases hv
    | .step _ .snd => cases hv
    | .step _ .dia => cases hv
    | .step _ .here => cases hv
    | .step _ .at => cases hv

/-- ⭐**A substituted possible object's kept identity content** (T and 4 with `Opt`): pushing the
    content entry through `θ₂`'s `◇` view is the pushed entry's content entry (docs §12.53). -/
theorem _root_.V12M.SubE.keptAt_comp (hk : ModalSys.keepOpt = true) {θ₂ : Subst σ Δ₂}
    (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂) {x₁ : VarSymb} {X₁ : VarType}
    (hx₁ : Δ₁.ref x₁ = some (.VTypeDia X₁)) (hw : (θ₂.at x₁).idxAlong [] = ι₂ x₁)
    {e : SubE σ Δ₁} {X : VarType} (he : e.OkRef (.VTypeDia X)) (hex : e.idxAlong [] = x₁) :
    (e.keptAt hk x₁).comp (θ₂.dia x₁ (ι₂ x₁)) (ok_dia hθ₂ ⟨_, hx₁⟩ hw)
        (coh_dia hθ₂ hc₂ ⟨_, hx₁⟩) =
      (e.comp θ₂ hθ₂ hc₂).keptAt hk (ι₂ x₁) := by
  obtain ⟨hk', hO⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  have hxk : Δ₁.boxIn.witT (.step x₁ .keep) = some X₁ :=
    Ctx.witT_of hT hO (Ctx.ref_keep_of' hF hx₁ VarType.keepable_dia)
  have hι : ι₂ (.step x₁ .keep) = .step (ι₂ x₁) .keep := coh_keep_dia hθ₂ hc₂ hx₁
  have hwk : (θ₂.box.at (.step x₁ .keep)).idxAlong [] = ι₂ (.step x₁ .keep) := by
    rw [hι]; exact idx_box_keep_dia hF hθ₂ hc₂ hx₁
  have hek := SubE.okRef_keepE' hF VarType.keepable_dia he
  have hexk : e.keepE.idxAlong [] = .step x₁ .keep := by
    rw [SubE.idxAlong_keepE' hF [] VarType.keepable_dia he, SubE.idxAlong_keep_dia he, hex]
  have L₂ : (Δ₂.boxIn.optInT (ι₂ (.step x₁ .keep))).Le (Δ₂.diaIn (ι₂ x₁)) :=
    hι ▸ Ctx.le_optInT_diaIn hk Δ₂ (ι₂ x₁)
  unfold SubE.keptAt
  rw [SubE.comp_mono (θ₂.box.optInT (.step x₁ .keep) (ι₂ (.step x₁ .keep)))
      (ok_optInT (ok_box hθ₂) hxk hwk) (coh_optInT (ok_box hθ₂) (coh_box hθ₂ hc₂) hxk)
      (Ctx.le_optInT_diaIn hk Δ₁ x₁) L₂ _ _ _
      (dia_eq_optInT_mono hk θ₂ x₁ (ι₂ x₁) _ hι L₂) (SubE.okRef_atBody hT hO hek hexk),
    SubE.atBody_comp hT hO θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂) hxk hwk hek hexk,
    ← SubE.keepE_comp' θ₂ hθ₂ hc₂ hF VarType.keepable_dia he]
  have key : ∀ (z z' : VarSymb) (_ : z = z') (M₁ : (Δ₂.boxIn.optInT z).Le (Δ₂.diaIn (ι₂ x₁)))
      (M₂ : (Δ₂.boxIn.optInT z').Le (Δ₂.diaIn (ι₂ x₁))) (f : SubE σ Δ₂.boxIn),
      (f.atBody z).mono M₁ = (f.atBody z').mono M₂ := by
    intro z z' hz _ _ _; subst hz; rfl
  exact key _ _ hι _ _ _

theorem under_eq_mono (θ₂ : Subst σ Δ₂) {d₁ d₂ : ℕ} (hΔ₁ : Δ₁.SlotsFrom d₁) (T : VarType)
    (h : Δ₂ (.root (.bnd d₂)) = none) :
    ∀ v U, Δ₁.ref v = some U →
      (θ₂.under d₁ d₂ T h).at v = (θ₂.at v).mono (Ctx.le_insert h T) :=
  at_eq_mono_of _ fun v U _ hv => by
    have hvr : v ≠ .root (.bnd d₁) := fun he => by
      subst he
      rw [hΔ₁.root] at hv
      cases hv
    exact if_neg hvr

/-- `θ₂`'s witness view agrees with `θ₂` on `Δ₁`: at an opened witness's content by `Coh.opened`. -/
theorem optIn_eq_mono (θ₂ : Subst σ Δ₂) (hc₂ : Coh ι₂ Δ₁ θ₂) (hO : ModalSys.Opt = true)
    {x₁ : VarSymb} {X₁ : VarType} (hx₁ : Δ₁.wit x₁ = some X₁) (hwt : (θ₂.wit x₁).isWit = true) :
    ∀ v T, Δ₁.ref v = some T →
      (θ₂.optIn x₁ (ι₂ x₁)).at v = (θ₂.at v).mono (Ctx.le_optIn Δ₂ (ι₂ x₁)) :=
  at_eq_mono_of _ fun v T _ hv => by
    by_cases hc : v = .step x₁ .dia
    · subst hc
      rw [optIn_content]
      have hT : T = X₁ := by
        rcases Δ₁.wit_dia x₁ X₁ hx₁ with h | h
        · rw [h] at hv; cases hv
        · rw [h] at hv; exact (Option.some.inj hv).symm
      subst hT
      exact (hc₂.opened hO x₁ T (ι₂ x₁) hx₁ hv (hc₂.wit hO x₁ T hx₁ [] (WitE.lands_nil hwt)
          (by up_free))).symm
    · exact optIn_ne θ₂ _ hc

/-- The witness of a composite lands where the two index maps send it. -/
theorem idx_comp_wit {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁)
    (hc₁ : Coh ι₁ Γ θ₁) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂) (hc₃ : Coh ι₃ Γ θ₃)
    (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) (hwt : (θ₃.wit y).isWit = true) : ι₃ y = ι₂ (ι₁ y) :=
  have hwc : ((θ₁.wit y).comp θ₂ hθ₂ hc₂).isWit = true := ((hs.wit hO y X hy).isWit).symm.trans hwt
  have hw₁ := WitE.isWit_comp θ₂ hθ₂ hc₂ (hθ₁.wit hO y X hy) hwc
  calc ι₃ y = (θ₃.wit y).idxAlong [] := (hc₃.wit hO y X hy [] (WitE.lands_nil hwt)
      (by up_free)).symm
    _ = ((θ₁.wit y).comp θ₂ hθ₂ hc₂).idxAlong [] := (hs.wit hO y X hy).idx
    _ = ι₂ ((θ₁.wit y).idxAlong []) := WitE.idxAlong_comp θ₂ hθ₂ hc₂ hO (hθ₁.wit hO y X hy) hwc
    _ = ι₂ (ι₁ y) := by rw [hc₁.wit hO y X hy [] (WitE.lands_nil hw₁) (by up_free)]; rfl

theorem idx_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁) (hc₁ : Coh ι₁ Γ θ₁)
    (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂) (hc₃ : Coh ι₃ Γ θ₃)
    (hs : SimT Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) {x : VarSymb} (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) :
    ι₃ x = ι₂ (ι₁ x) := by
  obtain ⟨X, hX⟩ := hx
  have h₃ : (θ₃.at x).idxAlong [] = ι₃ x := hc₃ x _ hX [] (by up_free)
  have h₁ : (θ₁.at x).idxAlong [] = ι₁ x := hc₁ x _ hX [] (by up_free)
  rw [← h₃, (hs x _ hX).idx, at_comp hθ₁ θ₂ hθ₂ hc₂ hX,
    SubE.idxAlong_comp θ₂ hθ₂ hc₂ (okRef_at hθ₁ hX), h₁]

theorem simT_box_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hs : SimT Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) :
    SimT Γ.boxIn θ₃.box (θ₁.box.comp θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂)) := by
  refine simT_of ?_
  intro v T _ hv
  match v with
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box hv
      change SubE.Sim _ (θ₃.at u).unbox
        (((θ₁.at u).unbox).comp θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂))
      rw [← SubE.unbox_comp θ₂ hθ₂ hc₂ hk (okRef_at hθ₁ hu), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hu]
      exact (hs u _ hu).unbox
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep hv
      change SubE.Sim T (θ₃.at u).keepE
        (((θ₁.at u).keepE).comp θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂))
      rw [← SubE.keepE_comp' θ₂ hθ₂ hc₂ hF hk (okRef_at hθ₁ hu), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hu]
      exact (hs u _ hu).keepE' hF hk
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem sim_box_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) :
    Sim Γ.boxIn θ₃.box (θ₁.box.comp θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂)) := by
  refine { ty := simT_box_comp hθ₁ hθ₂ hc₂ hs.ty, wit := fun hO y X hy => ?_ }
  obtain ⟨_, hk, hu⟩ := Ctx.boxIn_wit.mp hy
  change WitE.Sim X (θ₃.at y).toWit
    (((θ₁.at y).toWit).comp θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂))
  rw [← SubE.toWit_comp θ₂ hθ₂ hc₂ hO hk (okRef_at hθ₁ hu), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hu]
  exact (hs y _ hu).toWit hO hk

theorem simT_dia_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁)
    (hc₁ : Coh ι₁ Γ θ₁) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hs : SimT Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hx₁ : ∃ X, Δ₁.ref (ι₁ x) = some (.VTypeDia X))
    (hw₂ : (θ₂.at (ι₁ x)).idxAlong [] = ι₂ (ι₁ x))
    (hw₃ : (θ₃.at x).idxAlong [] = ι₂ (ι₁ x)) :
    SimT (Γ.diaIn x) (θ₃.dia x (ι₂ (ι₁ x)))
      ((θ₁.dia x (ι₁ x)).comp (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (ok_dia hθ₂ hx₁ hw₂)
        (coh_dia hθ₂ hc₂ hx₁)) := by
  have hw₁ : (θ₁.at x).idxAlong [] = ι₁ x := hx.elim fun _ hX => hc₁ x _ hX [] (by up_free)
  refine simT_of ?_
  intro v T _ hv
  match v with
  | .step u .dia =>
      change SubE.Sim T (if u = x then (θ₃.at x).diaBody (ι₂ (ι₁ x)) else SubE.hide)
        ((if u = x then (θ₁.at x).diaBody (ι₁ x) else SubE.hide).comp
          (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (ok_dia hθ₂ hx₁ hw₂) (coh_dia hθ₂ hc₂ hx₁))
      by_cases hux : u = x
      · subst hux
        obtain ⟨X, hX⟩ := hx
        obtain ⟨hk, -, hX'⟩ := Ctx.diaIn_dia hv
        rw [hX'] at hX
        cases hX
        rw [if_pos rfl, if_pos rfl,
          SubE.diaBody_comp θ₂ hθ₂ hc₂ hx₁ hw₂ (okRef_at hθ₁ hX') hw₁,
          ← at_comp hθ₁ θ₂ hθ₂ hc₂ hX']
        exact (hs u _ hX').diaBody hk hw₃
      · rw [if_neg hux, if_neg hux]
        exact .refl _
  | .step u .at =>
      obtain ⟨hk, rfl, hX⟩ := Ctx.diaIn_at hv
      obtain ⟨X₁, hX₁⟩ := hx₁
      change SubE.Sim T
        (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (θ₃.at x).keptAt h.1 (ι₂ (ι₁ x)) else SubE.hide)
        ((if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep then
          (θ₁.at x).keptAt h.1 (ι₁ x) else SubE.hide).comp
          (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (ok_dia hθ₂ ⟨X₁, hX₁⟩ hw₂) (coh_dia hθ₂ hc₂ ⟨X₁, hX₁⟩))
      rw [dif_pos ⟨hk, rfl⟩, dif_pos ⟨hk, rfl⟩,
        SubE.keptAt_comp hk hθ₂ hc₂ hX₁ hw₂ (okRef_at hθ₁ hX) hw₁,
        ← at_comp hθ₁ θ₂ hθ₂ hc₂ hX]
      exact (hs x _ hX).keptAt hk hw₃
  | .step u .box =>
      obtain ⟨hk, hu⟩ := Ctx.boxIn_box (Γ := Γ) hv
      change SubE.Sim _ (((θ₃.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ₂ (ι₂ (ι₁ x))))
        ((((θ₁.at u).unbox).mono (Ctx.le_boxIn_diaIn Δ₁ (ι₁ x))).comp
          (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (ok_dia hθ₂ hx₁ hw₂) (coh_dia hθ₂ hc₂ hx₁))
      rw [SubE.comp_mono θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂)
          (Ctx.le_boxIn_diaIn Δ₁ (ι₁ x)) (Ctx.le_boxIn_diaIn Δ₂ (ι₂ (ι₁ x))) _ _ _
          (dia_eq_box_mono θ₂ (ι₁ x) (ι₂ (ι₁ x))) (SubE.okRef_unbox (okRef_at hθ₁ hu)),
        ← SubE.unbox_comp θ₂ hθ₂ hc₂ hk (okRef_at hθ₁ hu), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hu]
      exact (hs u _ hu).unbox.mono _
  | .step u .keep =>
      obtain ⟨hF, hu, hk⟩ := Ctx.boxIn_keep (Γ := Γ) hv
      change SubE.Sim T
        (((θ₃.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ₂ (ι₂ (ι₁ x))))
        ((((θ₁.at u).keepE).mono (Ctx.le_boxIn_diaIn Δ₁ (ι₁ x))).comp
          (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (ok_dia hθ₂ hx₁ hw₂) (coh_dia hθ₂ hc₂ hx₁))
      rw [SubE.comp_mono θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂)
          (Ctx.le_boxIn_diaIn Δ₁ (ι₁ x)) (Ctx.le_boxIn_diaIn Δ₂ (ι₂ (ι₁ x))) _ _ _
          (dia_eq_box_mono θ₂ (ι₁ x) (ι₂ (ι₁ x))) (SubE.okRef_keepE' hF hk (okRef_at hθ₁ hu)),
        ← SubE.keepE_comp' θ₂ hθ₂ hc₂ hF hk (okRef_at hθ₁ hu), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hu]
      exact ((hs u _ hu).keepE' hF hk).mono _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem sim_dia_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁)
    (hc₁ : Coh ι₁ Γ θ₁) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) (hx₁ : ∃ X, Δ₁.ref (ι₁ x) = some (.VTypeDia X))
    (hw₂ : (θ₂.at (ι₁ x)).idxAlong [] = ι₂ (ι₁ x))
    (hw₃ : (θ₃.at x).idxAlong [] = ι₂ (ι₁ x)) :
    Sim (Γ.diaIn x) (θ₃.dia x (ι₂ (ι₁ x)))
      ((θ₁.dia x (ι₁ x)).comp (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (ok_dia hθ₂ hx₁ hw₂)
        (coh_dia hθ₂ hc₂ hx₁)) := by
  have hw₁ : (θ₁.at x).idxAlong [] = ι₁ x := hx.elim fun _ hX => hc₁ x _ hX [] (by up_free)
  refine { ty := simT_dia_comp hθ₁ hc₁ hθ₂ hc₂ hs.ty hx hx₁ hw₂ hw₃, wit := fun hO y X hy => ?_ }
  obtain ⟨_, hk, hu⟩ := Ctx.boxIn_wit.mp hy
  change WitE.Sim X (((θ₃.at y).toWit).mono (Ctx.le_boxIn_diaIn Δ₂ (ι₂ (ι₁ x))))
    ((((θ₁.at y).toWit).mono (Ctx.le_boxIn_diaIn Δ₁ (ι₁ x))).comp
      (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (ok_dia hθ₂ hx₁ hw₂) (coh_dia hθ₂ hc₂ hx₁))
  rw [WitE.comp_mono θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂) hO (Ctx.le_boxIn_diaIn Δ₁ (ι₁ x))
      (Ctx.le_boxIn_diaIn Δ₂ (ι₂ (ι₁ x))) _ _ _ (dia_eq_box_mono θ₂ (ι₁ x) (ι₂ (ι₁ x)))
      (fun _ _ _ => rfl) (SubE.okW_toWit hO hk (okRef_at hθ₁ hu)),
    ← SubE.toWit_comp θ₂ hθ₂ hc₂ hO hk (okRef_at hθ₁ hu), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hu]
  exact ((hs y _ hu).toWit hO hk).mono _

theorem sim_under_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) {d d₁ d₂ : ℕ}
    (hΔ₁ : Δ₁.SlotsFrom d₁) (T : VarType) (h₁ : Δ₁ (.root (.bnd d₁)) = none)
    (h₂ : Δ₂ (.root (.bnd d₂)) = none) :
    Sim (Γ.insert (.bnd d) T) (θ₃.under d d₂ T h₂)
      ((θ₁.under d d₁ T h₁).comp (θ₂.under d₁ d₂ T h₂) (ok_under hθ₂ T h₂)
        (coh_under hθ₂ hc₂ hΔ₁ T h₂)) := by
  refine sim_of ?_ fun hO y X hy => ?_
  swap
  · change Γ.wit y = some X at hy
    change WitE.Sim X ((θ₃.wit y).mono (Ctx.le_insert h₂ T))
      (((θ₁.wit y).mono (Ctx.le_insert h₁ T)).comp (θ₂.under d₁ d₂ T h₂) (ok_under hθ₂ T h₂)
        (coh_under hθ₂ hc₂ hΔ₁ T h₂))
    rw [WitE.comp_mono θ₂ hθ₂ hc₂ hO (Ctx.le_insert h₁ T) (Ctx.le_insert h₂ T) _ _ _
      (under_eq_mono θ₂ hΔ₁ T h₂) (fun _ _ _ => rfl) (hθ₁.wit hO y X hy)]
    exact (hs.wit hO y X hy).mono _
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd d)
  · rw [show θ₃.under d d₂ T h₂ v = .ren (.root (.bnd d₂)) from if_pos hvr]
    change SubE.Sim U _ ((θ₁.under d d₁ T h₁ v).comp _ _ _)
    rw [show θ₁.under d d₁ T h₁ v = .ren (.root (.bnd d₁)) from if_pos hvr]
    change SubE.Sim U _ ((θ₂.under d₁ d₂ T h₂) (.root (.bnd d₁)))
    rw [show θ₂.under d₁ d₂ T h₂ (.root (.bnd d₁)) = .ren (.root (.bnd d₂)) from if_pos rfl]
    exact .refl _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show θ₃.under d d₂ T h₂ v = (θ₃ v).mono (Ctx.le_insert h₂ T) from if_neg hvr]
    change SubE.Sim U _ ((θ₁.under d d₁ T h₁ v).comp _ _ _)
    rw [show θ₁.under d d₁ T h₁ v = (θ₁ v).mono (Ctx.le_insert h₁ T) from if_neg hvr,
      SubE.comp_mono θ₂ hθ₂ hc₂ (Ctx.le_insert h₁ T) (Ctx.le_insert h₂ T) _ _ _
        (under_eq_mono θ₂ hΔ₁ T h₂) (hθ₁ v U hlp hv')]
    have h₃ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv')
    rw [at_nonproj θ₃ hlp, at_nonproj _ hlp] at h₃
    exact h₃.mono _

theorem sim_optIn_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁)
    (hc₁ : Coh ι₁ Γ θ₁) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {X₁ : VarType} (hx₁ : Δ₁.wit (ι₁ y) = some X₁)
    (hwt₁ : (θ₁.wit y).isWit = true) (hwt₂ : (θ₂.wit (ι₁ y)).isWit = true)
    (hw₃ : (θ₃.wit y).idxAlong [] = ι₂ (ι₁ y)) :
    Sim (Γ.optIn y) (θ₃.optIn y (ι₂ (ι₁ y)))
      ((θ₁.optIn y (ι₁ y)).comp (θ₂.optIn (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optIn hθ₂ hO hx₁ (hc₂.wit hO _ X₁ hx₁ [] (WitE.lands_nil hwt₂) (by up_free)) hwt₂)
        (coh_optIn hθ₂ hc₂ hO hx₁ hwt₂)) := by
  have hw₁ : (θ₁.wit y).idxAlong [] = ι₁ y := hc₁.wit hO y X hy [] (WitE.lands_nil hwt₁)
      (by up_free)
  refine sim_of ?_ fun hO' y' X' hy' => ?_
  swap
  · change WitE.Sim X' ((θ₃.wit y').mono (Ctx.le_optIn Δ₂ (ι₂ (ι₁ y))))
      (((θ₁.wit y').mono (Ctx.le_optIn Δ₁ (ι₁ y))).comp (θ₂.optIn (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optIn hθ₂ hO hx₁ (hc₂.wit hO _ X₁ hx₁ [] (WitE.lands_nil hwt₂) (by up_free)) hwt₂)
        (coh_optIn hθ₂ hc₂ hO hx₁ hwt₂))
    rw [WitE.comp_mono θ₂ hθ₂ hc₂ hO' (Ctx.le_optIn Δ₁ (ι₁ y)) (Ctx.le_optIn Δ₂ (ι₂ (ι₁ y)))
      _ _ _ (optIn_eq_mono θ₂ hc₂ hO hx₁ hwt₂) (fun _ _ _ => rfl) (hθ₁.wit hO' y' X' hy')]
    exact (hs.wit hO' y' X' hy').mono _
  intro v U hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    change SubE.Sim X (θ₃.optIn y (ι₂ (ι₁ y)) (.step y .dia))
      ((θ₁.optIn y (ι₁ y) (.step y .dia)).comp (θ₂.optIn (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optIn hθ₂ hO hx₁ (hc₂.wit hO _ X₁ hx₁ [] (WitE.lands_nil hwt₂) (by up_free)) hwt₂)
        (coh_optIn hθ₂ hc₂ hO hx₁ hwt₂))
    rw [optIn_content, optIn_content,
      WitE.optBody_comp θ₂ hθ₂ hc₂ hO hx₁ hwt₂ (hθ₁.wit hO y X hy) hwt₁ hw₁]
    exact (hs.wit hO y X hy).optBody hw₃
  · rw [Ctx.optIn_ne hc] at hv
    change SubE.Sim U (θ₃.optIn y (ι₂ (ι₁ y)) v)
      ((θ₁.optIn y (ι₁ y) v).comp (θ₂.optIn (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optIn hθ₂ hO hx₁ (hc₂.wit hO _ X₁ hx₁ [] (WitE.lands_nil hwt₂) (by up_free)) hwt₂)
        (coh_optIn hθ₂ hc₂ hO hx₁ hwt₂))
    rw [optIn_ne θ₃ _ hc, optIn_ne θ₁ _ hc,
      SubE.comp_mono θ₂ hθ₂ hc₂ (Ctx.le_optIn Δ₁ (ι₁ y)) (Ctx.le_optIn Δ₂ (ι₂ (ι₁ y))) _ _ _
        (optIn_eq_mono θ₂ hc₂ hO hx₁ hwt₂) (hθ₁ v U hlp hv)]
    have h₃ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [at_nonproj θ₃ hlp, at_nonproj _ hlp] at h₃
    exact h₃.mono _

/-- Where `θ₂` reads `θ₁`'s witness image as a present value, the body read there agrees with the
    composite's value. -/
theorem optBody_comp_val (θ₂ : Subst σ Δ₂) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hO : ModalSys.Opt = true) {x₁ : VarSymb} {X₁ : VarType} (hx₁ : Δ₁.wit x₁ = some X₁)
    (hv₂ : (θ₂.wit x₁).isVal = true) :
    ∀ {e : WitE σ Δ₁} {X : VarType}, e.OkW X → e.isWit = true → e.idxAlong [] = x₁ →
      (e.optBody x₁).comp (θ₂.optVal x₁) (ok_optVal hθ₂ hO hx₁ hv₂)
          (coh_optVal hθ₂ hc₂ hO hx₁ hv₂) =
        (e.comp θ₂ hθ₂ hc₂).valBody
  | .ren w, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      change (θ₂.optVal w) (.step w .dia) = (θ₂.wit w).valBody
      exact optVal_content θ₂ w
  | .tm w b, _, _, _, hwx => by
      have hwx' : w = x₁ := hwx
      subst hwx'
      have hw₀ : (θ₂.wit w).isWit = false := by
        obtain ⟨A, a, t, he⟩ := WitE.exists_val hv₂
        rw [he]; rfl
      rw [show (WitE.tm w b : WitE σ Δ₁).optBody w = SubE.tm (Term.mono (Ctx.Le.refl _) b)
          from dif_pos rfl, Term.mono_refl, WitE.comp_tm_val θ₂ hθ₂ hc₂ hO hx₁ b hw₀ hv₂]
      rfl
  | .absent, _, _, h, _ => nomatch h
  | .val _, _, _, h, _ => nomatch h
  | .hide, _, he, _, _ => False.elim he

/-- The composite's body read at a present value, `θ₁`'s value pushed. -/
theorem sim_optVal_comp₁ {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂}
    (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂) (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂))
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (hv₁ : (θ₁.wit y).isVal = true) :
    Sim (Γ.optIn y) (θ₃.optVal y) ((θ₁.optVal y).comp θ₂ hθ₂ hc₂) := by
  refine sim_of ?_ fun hO' y' X' hy' => hs.wit hO' y' X' hy'
  intro v U hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    change SubE.Sim X (θ₃.optVal y (.step y .dia))
      ((θ₁.optVal y (.step y .dia)).comp θ₂ hθ₂ hc₂)
    obtain ⟨A, a, t, he⟩ := WitE.exists_val hv₁
    have hsw := hs.wit hO y X hy
    change WitE.Sim X (θ₃.wit y) ((θ₁.wit y).comp θ₂ hθ₂ hc₂) at hsw
    rw [he] at hsw
    have h₃ := hsw.eq_of_isVal (hsw.isVal.trans rfl)
    rw [optVal_content, optVal_content, h₃, he]
    exact .refl _
  · rw [Ctx.optIn_ne hc] at hv
    change SubE.Sim U (θ₃.optVal y v) ((θ₁.optVal y v).comp θ₂ hθ₂ hc₂)
    rw [optVal_ne θ₃ hc, optVal_ne θ₁ hc]
    have h₃ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [at_nonproj θ₃ hlp, at_nonproj _ hlp] at h₃
    exact h₃

/-- The composite's body read at a present value of `θ₂`'s, at `θ₁`'s witness image. -/
theorem sim_optVal_comp₂ {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁)
    (hc₁ : Coh ι₁ Γ θ₁) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) {X₁ : VarType} (hx₁ : Δ₁.wit (ι₁ y) = some X₁)
    (hwt₁ : (θ₁.wit y).isWit = true) (hv₂ : (θ₂.wit (ι₁ y)).isVal = true) :
    Sim (Γ.optIn y) (θ₃.optVal y)
      ((θ₁.optIn y (ι₁ y)).comp (θ₂.optVal (ι₁ y)) (ok_optVal hθ₂ hO hx₁ hv₂)
        (coh_optVal hθ₂ hc₂ hO hx₁ hv₂)) := by
  have hw₁ : (θ₁.wit y).idxAlong [] = ι₁ y := hc₁.wit hO y X hy [] (WitE.lands_nil hwt₁)
      (by up_free)
  have heq : ∀ w T, Δ₁.ref w = some T →
      (θ₂.optVal (ι₁ y)).at w = (θ₂.at w).mono (Ctx.Le.refl Δ₂) := fun w T hw => by
    rw [at_optVal_of hc₂ hO hx₁ hv₂ w T hw, SubE.mono_rfl]
  refine sim_of ?_ fun hO' y' X' hy' => ?_
  swap
  · change WitE.Sim X' (θ₃.wit y')
      (((θ₁.wit y').mono (Ctx.le_optIn Δ₁ (ι₁ y))).comp (θ₂.optVal (ι₁ y))
        (ok_optVal hθ₂ hO hx₁ hv₂) (coh_optVal hθ₂ hc₂ hO hx₁ hv₂))
    rw [WitE.comp_mono θ₂ hθ₂ hc₂ hO' (Ctx.le_optIn Δ₁ (ι₁ y)) (Ctx.Le.refl Δ₂)
      _ _ _ heq (fun z _ _ => (WitE.mono_rfl _ _).symm) (hθ₁.wit hO' y' X' hy'), WitE.mono_rfl]
    exact hs.wit hO' y' X' hy'
  intro v U hlp hv
  by_cases hc : v = .step y .dia
  · subst hc
    rw [Ctx.optIn_content hy] at hv
    cases hv
    change SubE.Sim X (θ₃.optVal y (.step y .dia))
      ((θ₁.optIn y (ι₁ y) (.step y .dia)).comp (θ₂.optVal (ι₁ y))
        (ok_optVal hθ₂ hO hx₁ hv₂) (coh_optVal hθ₂ hc₂ hO hx₁ hv₂))
    rw [optVal_content, optIn_content,
      optBody_comp_val θ₂ hθ₂ hc₂ hO hx₁ hv₂ (hθ₁.wit hO y X hy) hwt₁ hw₁]
    have hsw := hs.wit hO y X hy
    change WitE.Sim X (θ₃.wit y) ((θ₁.wit y).comp θ₂ hθ₂ hc₂) at hsw
    have hvc := WitE.isVal_comp θ₂ hθ₂ hc₂ hO hx₁ hv₂ (hθ₁.wit hO y X hy) hwt₁ hw₁
    rw [hsw.eq_of_isVal (hsw.isVal.trans hvc)]
    exact .refl _
  · rw [Ctx.optIn_ne hc] at hv
    change SubE.Sim U (θ₃.optVal y v)
      ((θ₁.optIn y (ι₁ y) v).comp (θ₂.optVal (ι₁ y))
        (ok_optVal hθ₂ hO hx₁ hv₂) (coh_optVal hθ₂ hc₂ hO hx₁ hv₂))
    rw [optVal_ne θ₃ hc, optIn_ne θ₁ _ hc,
      SubE.comp_mono θ₂ hθ₂ hc₂ (Ctx.le_optIn Δ₁ (ι₁ y)) (Ctx.Le.refl Δ₂) _ _ _ heq
        (hθ₁ v U hlp hv), SubE.mono_rfl]
    have h₃ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [at_nonproj θ₃ hlp, at_nonproj _ hlp] at h₃
    exact h₃

theorem sim_optInT_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁)
    (hc₁ : Coh ι₁ Γ θ₁) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) {y : VarSymb} {X : VarType} (hy : Γ.witT y = some X)
    {X₁ : VarType} (hx₁ : Δ₁.witT (ι₁ y) = some X₁)
    (hw₂ : (θ₂.at (ι₁ y)).idxAlong [] = ι₂ (ι₁ y))
    (hw₃ : (θ₃.at y).idxAlong [] = ι₂ (ι₁ y)) :
    Sim (Γ.optInT y) (θ₃.optInT y (ι₂ (ι₁ y)))
      ((θ₁.optInT y (ι₁ y)).comp (θ₂.optInT (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optInT hθ₂ hx₁ hw₂) (coh_optInT hθ₂ hc₂ hx₁)) := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  have hw₁ : (θ₁.at y).idxAlong [] = ι₁ y := hc₁ y _ hr [] (by up_free)
  have heq : ∀ v T, Δ₁.ref v = some T →
      (θ₂.optInT (ι₁ y) (ι₂ (ι₁ y))).at v = (θ₂.at v).mono (Ctx.le_optInT Δ₂ (ι₂ (ι₁ y))) :=
    fun v T hv => at_optInT_of hc₂ hx₁ hw₂ v T hv
  refine sim_of ?_ fun hO' y' X' hy' => ?_
  swap
  · change WitE.Sim X' ((θ₃.wit y').mono (Ctx.le_optInT Δ₂ (ι₂ (ι₁ y))))
      (((θ₁.wit y').mono (Ctx.le_optInT Δ₁ (ι₁ y))).comp (θ₂.optInT (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optInT hθ₂ hx₁ hw₂) (coh_optInT hθ₂ hc₂ hx₁))
    rw [WitE.comp_mono θ₂ hθ₂ hc₂ hO' (Ctx.le_optInT Δ₁ (ι₁ y)) (Ctx.le_optInT Δ₂ (ι₂ (ι₁ y)))
      _ _ _ heq (fun _ _ _ => rfl) (hθ₁.wit hO' y' X' hy')]
    exact (hs.wit hO' y' X' hy').mono _
  intro v U hlp hv
  by_cases hc : v = .step y .at
  · subst hc
    rw [Ctx.optInT_content hy] at hv
    cases hv
    change SubE.Sim _ (θ₃.optInT y (ι₂ (ι₁ y)) (.step y .at))
      ((θ₁.optInT y (ι₁ y) (.step y .at)).comp (θ₂.optInT (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optInT hθ₂ hx₁ hw₂) (coh_optInT hθ₂ hc₂ hx₁))
    rw [optInT_content, optInT_content,
      SubE.atBody_comp hT hO θ₂ hθ₂ hc₂ hx₁ hw₂ (okRef_at hθ₁ hr) hw₁,
      ← at_comp hθ₁ θ₂ hθ₂ hc₂ hr]
    exact (hs y _ hr).atBody hT hO hw₃
  · rw [Ctx.optInT_ne hc] at hv
    change SubE.Sim U (θ₃.optInT y (ι₂ (ι₁ y)) v)
      ((θ₁.optInT y (ι₁ y) v).comp (θ₂.optInT (ι₁ y) (ι₂ (ι₁ y)))
        (ok_optInT hθ₂ hx₁ hw₂) (coh_optInT hθ₂ hc₂ hx₁))
    rw [optInT_ne θ₃ _ hc, optInT_ne θ₁ _ hc,
      SubE.comp_mono θ₂ hθ₂ hc₂ (Ctx.le_optInT Δ₁ (ι₁ y)) (Ctx.le_optInT Δ₂ (ι₂ (ι₁ y))) _ _ _
        heq (hθ₁ v U hlp hv)]
    have h₃ := hs v U ((Ctx.ref_nonproj Γ hlp).trans hv)
    rw [at_nonproj θ₃ hlp, at_nonproj _ hlp] at h₃
    exact h₃.mono _

end Subst

theorem SubE.Sim.okRef {σ : Signature} {Δ : Ctx} {T : VarType} {e e' : SubE σ Δ}
    (h : SubE.Sim T e e') (he : e.OkRef T) : e'.OkRef T := by
  cases h with
  | refl => exact he
  | eta_ren w h => exact h
  | ren_eta w h => exact rfl

/-! ## Substituting twice -/

/-! ## Pulling a substitution back along a renaming (docs §12.67, 3g) -/

namespace Subst

variable {σ : Signature} {Γ Γ' Δ : Ctx}

/-- ⭐**A substitution pulled back along a renaming**: each address to `θ`'s entry at its image
    under `r`, each witness to `θ`'s at its image under `rw`.  No home level is present (the
    renamings used, the shift and `ret`, change the level structure). -/
def pullRen (θ : Subst σ Δ) (r rw : VarSymb → VarSymb) : Subst σ Δ where
  ty v := θ.at (r v)
  wit y := θ.wit (rw y)
  home _ := SubstStack.absent σ Δ.home

/-- What a renaming of `Γ` into `Γ'` must do for the pull-back to fit and cohere, at `Γ`'s
    reachable addresses: `r` on addresses, `rw` on witnesses, `ρ` the renaming's index map (how
    extensions of an address are renamed; for the shift `upShift`, for `ret` `retIdx`). -/
structure RenFits (Γ Γ' : Ctx) (r rw ρ : VarSymb → VarSymb) : Prop where
  ref : ∀ v T, Γ.ref v = some T → Γ'.ref (r v) = some T
  proj : ∀ v s T, Γ.ref (.step v s) = some T → s.isStruct = true → r (.step v s) = .step (r v) s
  ext : ∀ v T, Γ.ref v = some T → ∀ p, Step.UpFree p → ρ (v.ext p) = (r v).ext p
  wit : ∀ y X, Γ.wit y = some X → Γ'.wit (rw y) = some X
  witExt : ∀ y X, Γ.wit y = some X → ∀ p, WitPath p → Step.UpFree p →
    ρ (y.ext p) = (rw y).ext p
  dia : ∀ y X, Γ.wit y = some X → Γ (.step y .dia) = some X → r (.step y .dia) = .step (rw y) .dia

theorem at_pullRen (θ : Subst σ Δ) {r rw ρ : VarSymb → VarSymb} (hr : RenFits Γ Γ' r rw ρ) :
    ∀ v T, Γ.ref v = some T → (θ.pullRen r rw).at v = θ.at (r v)
  | .root _, _, _ => rfl
  | .step v s, T, hv => by
      change (if s.isStruct then ((θ.pullRen r rw).at v).proj s else θ.at (r (.step v s))) = _
      split_ifs with hs
      · have hv₀ := hv
        rw [Ctx.ref_step_proj Γ v hs] at hv
        obtain ⟨U, hU, -⟩ := Option.bind_eq_some_iff.mp hv
        rw [at_pullRen θ hr v U hU, hr.proj v s T hv₀ hs]
        change _ = (if s.isStruct then (θ.at (r v)).proj s else _)
        rw [if_pos hs]
      · rfl

theorem ok_pullRen {θ : Subst σ Δ} {r rw ρ : VarSymb → VarSymb} (hθ : Ok Γ' θ)
    (hr : RenFits Γ Γ' r rw ρ) : Ok Γ (θ.pullRen r rw) :=
  ⟨fun v T hlp hv => okRef_at hθ (hr.ref v T ((Ctx.ref_nonproj Γ hlp).trans hv)),
    fun hO y X hy => hθ.wit hO (rw y) X (hr.wit y X hy)⟩

theorem WitE.witPath_of_lands {e : WitE σ Δ} {p : List Step} (h : e.Lands p) : WitPath p := by
  cases e with
  | ren _ => exact h
  | tm _ _ => exact h
  | val _ =>
      match p, h with
      | .dia :: _, _ => trivial
  | absent => cases p <;> exact h.elim
  | hide => cases p <;> exact h.elim

/-- ⭐**The pull-back coheres**, with the index map read through the renaming's. -/
theorem coh_pullRen {ι : VarSymb → VarSymb} {θ : Subst σ Δ} {r rw ρ : VarSymb → VarSymb}
    (hθ : Ok Γ' θ) (hc : Coh ι Γ' θ) (hr : RenFits Γ Γ' r rw ρ) (hT : ModalSys.T = false) :
    Coh (fun x => ι (ρ x)) Γ (θ.pullRen r rw) := by
  refine coh_of (ok_pullRen hθ hr) (fun v T hlp hv p hp => ?_) (fun hO y X hy p hl hp => ?_)
    (fun hO y X z hy hyd hz => ?_) (fun hO y X z hy hyd hz hwt => ?_)
    (fun y X z hy _ _ => absurd (Ctx.witT_spec hy).1 (by rw [hT]; decide))
    (fun y X z hy _ _ => absurd (Ctx.witT_spec hy).1 (by rw [hT]; decide))
    (fun _ => by
      rcases Γ with ⟨_, _, _, _, _ | G₀⟩
      · trivial
      · exact homesFitC_absent G₀ _)
  · have hv' : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
    change (θ.at (r v)).idxAlong p = _
    rw [hc (r v) T (hr.ref v T hv') p hp, hr.ext v T hv' p hp]
  · change (θ.wit (rw y)).idxAlong p = _
    rw [hc.wit hO (rw y) X (hr.wit y X hy) p hl hp,
      hr.witExt y X hy p (WitE.witPath_of_lands hl) hp]
  · have hrd : Γ'.ref (.step (rw y) .dia) = some X := by
      rw [← hr.dia y X hy hyd]
      exact hr.ref _ X ((Ctx.ref_nonproj Γ rfl).trans hyd)
    change (θ.at (r (.step y .dia))).mono _ = (θ.wit (rw y)).optBody z
    rw [hr.dia y X hy hyd, at_nonproj θ rfl]
    exact hc.opened hO (rw y) X z (hr.wit y X hy) ((Ctx.ref_nonproj Γ' rfl).symm.trans hrd) hz
  · have hrd : Γ'.ref (.step (rw y) .dia) = some X := by
      rw [← hr.dia y X hy hyd]
      exact hr.ref _ X ((Ctx.ref_nonproj Γ rfl).trans hyd)
    exact hc.openedTo hO (rw y) X z (hr.wit y X hy) ((Ctx.ref_nonproj Γ' rfl).symm.trans hrd) hz
      hwt

end Subst

/-! ## The shift one level out, natural in the substitution (docs §12.67, 3g, (E1)) -/

section NatShift

variable {σ : Signature}

/-- An entry one level out, projected, is its projection one level out (T off: no `here`). -/
theorem SubE.upShiftE_proj {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') (hT : ModalSys.T = false)
    {s : Step} (hs : s.isStruct = true) :
    ∀ e : SubE σ H, (e.upShiftE hS).proj s = (e.proj s).upShiftE hS
  | .hide => rfl
  | .ren w => by
      change SubE.ren (VarSymb.step w.upShift s) = SubE.ren (VarSymb.step w s).upShift
      rw [show (VarSymb.step w s).upShift = .step w.upShift s.upShift from rfl,
        Step.upShift_of_ne_up (Step.ne_up_of_isStruct hs)]
  | .tm t => by
      cases t <;> cases s <;> first
        | rfl
        | (change (if h : ModalSys.T = true then _ else SubE.hide) =
              SubE.upShiftE hS (if h : ModalSys.T = true then _ else SubE.hide)
           rw [dif_neg (by rw [hT]; decide), dif_neg (by rw [hT]; decide)]
           rfl)

/-- ⭐**`θ.up` at an address one level out** is the home level's entry there, one level out. -/
theorem Subst.at_up_shift {Δ : Ctx} (θ : Subst σ Δ) (Γ : Ctx) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (l : SubstLevel σ Δ.homeD)
    (hT : ModalSys.T = false) :
    ∀ w : VarSymb, (θ.up Γ hU hF hfr l).at w.upShift =
      (l.toSubstA.at w).upShiftE (Subst.ShiftFits.upFrom Δ Δ.homeD)
  | .root r => Subst.up_ty_shift θ Γ hU hF hfr l (.root r)
  | .step w s => by
      by_cases hs : s.isStruct = true
      · change (θ.up Γ hU hF hfr l).at (.step w.upShift s.upShift) = _
        rw [Step.upShift_of_ne_up (Step.ne_up_of_isStruct hs)]
        change (if s.isStruct then ((θ.up Γ hU hF hfr l).at w.upShift).proj s else _) =
          ((if s.isStruct then (l.toSubstA.at w).proj s else _) : SubE σ _).upShiftE _
        rw [if_pos hs, if_pos hs, Subst.at_up_shift θ Γ hU hF hfr l hT w,
          SubE.upShiftE_proj _ hT hs]
      · rw [Subst.at_nonproj _ (show (VarSymb.step w s).upShift.lastProj = false from
            VarSymb.lastProj_upShift_of (Bool.eq_false_iff.mpr hs)),
          Subst.at_nonproj _ (show (VarSymb.step w s).lastProj = false from
            Bool.eq_false_iff.mpr hs)]
        exact Subst.up_ty_shift θ Γ hU hF hfr l (.step w s)

end NatShift

mutual
  theorem Func.subst_comp {σ : Signature} {ι₁ ι₂ ι₃ : VarSymb → VarSymb} {Γ Δ₁ Δ₂ : Ctx}
      (θ₁ : Subst σ Δ₁) (θ₂ θ₃ : Subst σ Δ₂) (hθ₁ : Subst.Ok Γ θ₁) (hc₁ : Subst.Coh ι₁ Γ θ₁)
      (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) (hθ₃ : Subst.Ok Γ θ₃)
      (hc₃ : Subst.Coh ι₃ Γ θ₃) (hs : Subst.SimT Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) :
      {n : ℕ} → (f : Func σ Γ n) →
      Func.subst ι₂ θ₂ hθ₂ hc₂ (Func.subst ι₁ θ₁ hθ₁ hc₁ f) = Func.subst ι₃ θ₃ hθ₃ hc₃ f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.subst ι₂ θ₂ hθ₂ hc₂ (Func.subst ι₁ θ₁ hθ₁ hc₁ g))
          (Term.subst ι₂ θ₂ hθ₂ hc₂ (Term.subst ι₁ θ₁ hθ₁ hc₁ t)) = _
        rw [Func.subst_comp θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs g,
          eq_of_heq (Sigma.mk.inj (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)).2]
        rfl
    termination_by structural _ f => f

  /-- ⭐**Substituting twice, at every type**: the annotation moves with the index maps, so the
      two sides are equal as annotated terms.  Only the `Var` case needs `Sim`; the structured
      cases are the recursion, the witness of a `◇`-term travelling by `Subst.idx_comp`. -/
  theorem Term.subst_comp_sig {σ : Signature} {ι₁ ι₂ ι₃ : VarSymb → VarSymb} {Γ Δ₁ Δ₂ : Ctx}
      (θ₁ : Subst σ Δ₁) (θ₂ θ₃ : Subst σ Δ₂) (hθ₁ : Subst.Ok Γ θ₁) (hc₁ : Subst.Coh ι₁ Γ θ₁)
      (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) (hθ₃ : Subst.Ok Γ θ₃)
      (hc₃ : Subst.Coh ι₃ Γ θ₃) (hs : Subst.SimT Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
      (⟨_, Term.subst ι₂ θ₂ hθ₂ hc₂ (Term.subst ι₁ θ₁ hθ₁ hc₁ t)⟩ : Σ b, Term σ Δ₂ T b) =
        ⟨_, Term.subst ι₃ θ₃ hθ₃ hc₃ t⟩
    | _, _, .var v hv =>
        have p₄ := Subst.okRef_at hθ₃ hv
        have p₃ := (hs v _ hv).okRef p₄
        congrArg (Sigma.mk _) ((SubE.toVar_comp θ₂ hθ₂ hc₂ _ (Subst.okRef_at hθ₁ hv)).trans
          ((SubE.toVar_congr (Subst.at_comp hθ₁ θ₂ hθ₂ hc₂ hv).symm _ p₃).trans
            ((hs v _ hv).toVar p₄ p₃).symm))
    | _, _, .func f => by
        change (⟨_, Term.func (Func.subst ι₂ θ₂ hθ₂ hc₂ (Func.subst ι₁ θ₁ hθ₁ hc₁ f))⟩ :
            Σ b, Term σ Δ₂ .Var b) = ⟨_, Term.func (Func.subst ι₃ θ₃ hθ₃ hc₃ f)⟩
        rw [Func.subst_comp θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs f]
    | _, _, .unit => rfl
    | _, _, .pair s t =>
        sig_pair (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs s)
          (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
    | _, _, .boxtm t =>
        sig_boxtm (Term.subst_comp_sig θ₁.box θ₂.box θ₃.box (Subst.ok_box hθ₁)
          (Subst.coh_box hθ₁ hc₁) (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) (Subst.ok_box hθ₃)
          (Subst.coh_box hθ₃ hc₃) (Subst.simT_box_comp hθ₁ hθ₂ hc₂ hs) t)
    | _, _, .diatm x hx t => by
        have hw₁ : (θ₁.at x).idxAlong [] = ι₁ x := hx.elim fun _ hX => hc₁ x _ hX [] (by up_free)
        have hx₁ : ∃ X, Δ₁.ref (ι₁ x) = some (.VTypeDia X) :=
          hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ₁ hX) hw₁
        have hw₂ : (θ₂.at (ι₁ x)).idxAlong [] = ι₂ (ι₁ x) := hx₁.elim fun _ hX => hc₂ _ _ hX []
            (by up_free)
        have hι : ι₃ x = ι₂ (ι₁ x) := Subst.idx_comp hθ₁ hc₁ hθ₂ hc₂ hc₃ hs hx
        have hw₃ : (θ₃.at x).idxAlong [] = ι₂ (ι₁ x) :=
          (hx.elim fun _ hX => hc₃ x _ hX [] (by up_free)).trans hι
        have key : ∀ (y : VarSymb) (_hy : y = ι₂ (ι₁ x)) (P : ∃ Y, Δ₂.ref y = some (.VTypeDia Y))
            (p : Subst.Ok (Γ.diaIn x) (θ₃.dia x y)) (q : Subst.Coh ι₃ (Γ.diaIn x) (θ₃.dia x y)),
            (⟨_, Term.subst ι₂ θ₂ hθ₂ hc₂ (Term.subst ι₁ θ₁ hθ₁ hc₁ (Term.diatm x hx t))⟩ :
              Σ b, Term σ Δ₂ _ b) =
              ⟨_, Term.diatm y P (Term.subst ι₃ (θ₃.dia x y) p q t)⟩ := by
          intro y hy P p q
          subst hy
          exact sig_diatm (Term.subst_comp_sig (θ₁.dia x (ι₁ x)) (θ₂.dia (ι₁ x) (ι₂ (ι₁ x)))
            (θ₃.dia x (ι₂ (ι₁ x))) (Subst.ok_dia hθ₁ hx hw₁) (Subst.coh_dia hθ₁ hc₁ hx)
            (Subst.ok_dia hθ₂ hx₁ hw₂) (Subst.coh_dia hθ₂ hc₂ hx₁) p q
            (Subst.simT_dia_comp hθ₁ hc₁ hθ₂ hc₂ hs hx hx₁ hw₂ hw₃) t)
        exact key (ι₃ x) hι _ _ _
    termination_by structural _ _ t => t
end

theorem Term.subst_comp {σ : Signature} {ι₁ ι₂ ι₃ : VarSymb → VarSymb} {Γ Δ₁ Δ₂ : Ctx}
    (θ₁ : Subst σ Δ₁) (θ₂ θ₃ : Subst σ Δ₂) (hθ₁ : Subst.Ok Γ θ₁) (hc₁ : Subst.Coh ι₁ Γ θ₁)
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) (hθ₃ : Subst.Ok Γ θ₃)
    (hc₃ : Subst.Coh ι₃ Γ θ₃) (hs : Subst.SimT Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂))
    (t : Term σ Γ .Var .var) :
    Term.subst ι₂ θ₂ hθ₂ hc₂ (Term.subst ι₁ θ₁ hθ₁ hc₁ t) = Term.subst ι₃ θ₃ hθ₃ hc₃ t :=
  eq_of_heq (Sigma.mk.inj (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)).2

theorem Rel.subst_comp {σ : Signature} {ι₁ ι₂ ι₃ : VarSymb → VarSymb} {Γ Δ₁ Δ₂ : Ctx}
    (θ₁ : Subst σ Δ₁) (θ₂ θ₃ : Subst σ Δ₂) (hθ₁ : Subst.Ok Γ θ₁) (hc₁ : Subst.Coh ι₁ Γ θ₁)
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) (hθ₃ : Subst.Ok Γ θ₃)
    (hc₃ : Subst.Coh ι₃ Γ θ₃) (hs : Subst.SimT Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) :
    {n : ℕ} → (ρ : Rel σ Γ n) →
    Rel.subst ι₂ θ₂ hθ₂ hc₂ (Rel.subst ι₁ θ₁ hθ₁ hc₁ ρ) = Rel.subst ι₃ θ₃ hθ₃ hc₃ ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.subst ι₂ θ₂ hθ₂ hc₂ (Rel.subst ι₁ θ₁ hθ₁ hc₁ ρ))
        (Term.subst ι₂ θ₂ hθ₂ hc₂ (Term.subst ι₁ θ₁ hθ₁ hc₁ t)) = _
      rw [Rel.subst_comp θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs ρ,
        Term.subst_comp θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t]
      rfl

/-! ## An opened witness one level out is its witness entry shifted -/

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

end OpenedEq


/-! ## (E1): an entry one level out, then `θ.up`, is the composite one level out -/

section NatShift2

variable {σ : Signature}

theorem SubE.comp_shiftS {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') :
    ∀ e : SubE σ H, e.comp (Subst.shiftS Δ') (Subst.ok_shiftS hS) (Subst.coh_shiftS hS) =
      e.upShiftE hS
  | .hide => rfl
  | .ren w => Subst.at_shiftS w
  | .tm _ => rfl

/-- A shift that fits is a renaming the pull-back can use. -/
theorem Subst.renFits_shift {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') :
    Subst.RenFits H Δ' VarSymb.upShift VarSymb.upShift VarSymb.upShift where
  ref v T hv := hS.ref v hv
  proj v s _ _ hs := by
    change VarSymb.step v.upShift s.upShift = _
    rw [Step.upShift_of_ne_up (Step.ne_up_of_isStruct hs)]
  ext v _ _ p hp := VarSymb.upShift_ext v hp
  wit y X hy := hS.wit y X hy
  witExt y _ _ p _ hp := VarSymb.upShift_ext y hp
  dia _ _ _ _ := rfl

/-- ⭐**The shift is natural**: a term shifted and then substituted by `θ'` is the term substituted
    by `l` and then shifted, when `θ'` at every shifted address is `l`'s entry shifted. -/
theorem Term.subst_shift_natural {H H' Δ' Δ'' : Ctx} (hS : Subst.ShiftFits H Δ')
    (hS' : Subst.ShiftFits H' Δ'') (θ' : Subst σ Δ'') (l : Subst σ H') {ι' ιl : VarSymb → VarSymb}
    (hθ' : Subst.Ok Δ' θ') (hc' : Subst.Coh ι' Δ' θ') (hl : Subst.Ok H l)
    (hlc : Subst.Coh ιl H l) (hT : ModalSys.T = false)
    (hat : ∀ v T, H.ref v = some T → θ'.at v.upShift = (l.at v).upShiftE hS')
    {A : VarType} {a : Ann A} (t : Term σ H A a) :
    (⟨_, Term.subst ι' θ' hθ' hc' (Term.subst VarSymb.upShift (Subst.shiftS Δ')
        (Subst.ok_shiftS hS) (Subst.coh_shiftS hS) t)⟩ : Σ b, Term σ Δ'' A b) =
      ⟨_, Term.subst VarSymb.upShift (Subst.shiftS Δ'') (Subst.ok_shiftS hS')
        (Subst.coh_shiftS hS') (Term.subst ιl l hl hlc t)⟩ := by
  have hr := Subst.renFits_shift hS
  have hP := Subst.ok_pullRen (θ := θ') hθ' hr
  have hPc := Subst.coh_pullRen hθ' hc' hr hT
  have hA := Term.subst_comp_sig (Subst.shiftS Δ') θ' (θ'.pullRen VarSymb.upShift VarSymb.upShift)
    (Subst.ok_shiftS hS) (Subst.coh_shiftS hS) hθ' hc' hP hPc
    (fun v T hv => by
      rw [Subst.at_pullRen _ hr v T hv]
      erw [Subst.at_comp (Subst.ok_shiftS hS) _ hθ' hc' hv, Subst.at_shiftS]
      exact .refl _) t
  have hB := Term.subst_comp_sig l (Subst.shiftS Δ'')
    (θ'.pullRen VarSymb.upShift VarSymb.upShift) hl hlc (Subst.ok_shiftS hS')
    (Subst.coh_shiftS hS') hP hPc
    (fun v T hv => by
      rw [Subst.at_pullRen _ hr v T hv, Subst.at_comp hl _ _ _ hv, SubE.comp_shiftS, hat v T hv]
      exact .refl _) t
  exact hA.trans hB.symm

/-- ⭐**(E1)** -/
theorem SubE.comp_upShiftE {Δ₁ Δ₂ : Ctx} (θ₂ : Subst σ Δ₂) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hT : ModalSys.T = false) (hfr : Δ₂.UpFresh)
    (l₂ : SubstLevel σ Δ₂.homeD) {ιu ιl : VarSymb → VarSymb}
    (hok : Subst.Ok Δ₁.up (θ₂.up Δ₁ hU hF hfr l₂))
    (hcoh : Subst.Coh ιu Δ₁.up (θ₂.up Δ₁ hU hF hfr l₂))
    (hl : Subst.Ok Δ₁.homeD l₂.toSubstA) (hlc : Subst.Coh ιl Δ₁.homeD l₂.toSubstA) :
    ∀ e : SubE σ Δ₁.homeD,
      (e.upShiftE (Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD)).comp (θ₂.up Δ₁ hU hF hfr l₂) hok hcoh =
        (e.comp l₂.toSubstA hl hlc).upShiftE (Subst.ShiftFits.upFrom Δ₂ Δ₂.homeD)
  | .hide => rfl
  | .ren w => Subst.at_up_shift θ₂ Δ₁ hU hF hfr l₂ hT w
  | .tm s => SubE.tm_eq_of_sig (Term.subst_shift_natural (Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD)
      (Subst.ShiftFits.upFrom Δ₂ Δ₂.homeD) _ _ hok hcoh hl hlc hT
      (fun v _ _ => Subst.at_up_shift θ₂ Δ₁ hU hF hfr l₂ hT v) s)

end NatShift2

/-! ## (E3): witnesses one level out, natural in the substitution -/

section NatWit

variable {σ : Signature}

theorem SubE.upShiftE_mono {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') (u : VarSymb) :
    ∀ e : SubE σ H, (e.upShiftE hS).mono (Ctx.le_optIn Δ' u.upShift) =
      (e.mono (Ctx.le_optIn H u)).upShiftE (hS.optIn u)
  | .hide => rfl
  | .ren _ => rfl
  | .tm t => congrArg SubE.tm (Term.mono_shift hS u t)

theorem WitE.optBody_upShiftW {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') (u : VarSymb) :
    ∀ e : WitE σ H, (e.upShiftW hS).optBody u.upShift = (e.optBody u).upShiftE (hS.optIn u)
  | .hide => rfl
  | .absent => rfl
  | .ren _ => rfl
  | .tm w b => by
      by_cases h : w = u
      · subst h
        change (if h : w.upShift = w.upShift then _ else _) =
          ((if h : w = w then _ else _ : SubE σ _)).upShiftE _
        rw [dif_pos rfl, dif_pos rfl, Term.mono_refl, Term.mono_refl]
        rfl
      · change (if h : w.upShift = u.upShift then _ else _) =
          ((if h : w = u then _ else _ : SubE σ _)).upShiftE _
        rw [dif_neg (fun e => h (VarSymb.upShift_injective e)), dif_neg h]
        rfl
  | .val t => congrArg SubE.tm (Term.mono_shift hS u t)

theorem WitE.valBody_upShiftW {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') :
    ∀ e : WitE σ H, (e.upShiftW hS).valBody = e.valBody.upShiftE hS
  | .hide => rfl
  | .absent => rfl
  | .ren _ => rfl
  | .tm _ _ => rfl
  | .val _ => rfl

theorem WitE.isVal_upShiftW {H Δ' : Ctx} (hS : Subst.ShiftFits H Δ') :
    ∀ e : WitE σ H, (e.upShiftW hS).isVal = e.isVal
  | .hide => rfl
  | .absent => rfl
  | .ren _ => rfl
  | .tm _ _ => rfl
  | .val _ => rfl

/-- ⭐**A witness's view one level out**: `θ'.optIn` at a shifted address is `l.optIn`'s entry
    shifted, when `θ'` is `l` shifted at every address and at the witness. -/
theorem Subst.at_optIn_shift {H' Δ'' : Ctx} (hS' : Subst.ShiftFits H' Δ'') (θ' : Subst σ Δ'')
    (l : Subst σ H') (hT : ModalSys.T = false)
    (hat : ∀ w, θ'.at w.upShift = (l.at w).upShiftE hS') (z u : VarSymb)
    (hw : θ'.wit z.upShift = (l.wit z).upShiftW hS') :
    ∀ v, (θ'.optIn z.upShift u.upShift).at v.upShift = ((l.optIn z u).at v).upShiftE (hS'.optIn u)
  | .root r => by
      change (θ'.optIn z.upShift u.upShift) (.root r) = ((l.optIn z u) (.root r)).upShiftE _
      rw [Subst.optIn_ne _ _ (by intro h; cases h), Subst.optIn_ne _ _ (by intro h; cases h)]
      have h := hat (.root r)
      change θ'.at (.root r) = _ at h
      change (θ'.at (.root r)).mono _ = ((l.at (.root r)).mono _).upShiftE _
      rw [h, SubE.upShiftE_mono]
  | .step w s => by
      by_cases hs : s.isStruct = true
      · change (θ'.optIn z.upShift u.upShift).at (.step w.upShift s.upShift) = _
        rw [Step.upShift_of_ne_up (Step.ne_up_of_isStruct hs)]
        change (if s.isStruct then ((θ'.optIn z.upShift u.upShift).at w.upShift).proj s else _) =
          ((if s.isStruct then ((l.optIn z u).at w).proj s else _) : SubE σ _).upShiftE _
        rw [if_pos hs, if_pos hs, Subst.at_optIn_shift hS' θ' l hT hat z u hw w,
          SubE.upShiftE_proj _ hT hs]
      · have hlp : (VarSymb.step w s).lastProj = false := Bool.eq_false_iff.mpr hs
        have hlp' : (VarSymb.step w s).upShift.lastProj = false :=
          VarSymb.lastProj_upShift_of (Bool.eq_false_iff.mpr hs)
        rw [Subst.at_nonproj _ hlp', Subst.at_nonproj _ hlp]
        by_cases hz : VarSymb.step w s = .step z .dia
        · obtain ⟨rfl, rfl⟩ := VarSymb.step.inj hz
          change (θ'.optIn w.upShift u.upShift) (.step w.upShift .dia) =
            ((l.optIn w u) (.step w .dia)).upShiftE _
          rw [Subst.optIn_content, Subst.optIn_content, hw, WitE.optBody_upShiftW]
        · have hz' : (VarSymb.step w s).upShift ≠ .step z.upShift .dia :=
            fun h => hz (VarSymb.upShift_injective (h.trans rfl))
          rw [Subst.optIn_ne _ _ hz', Subst.optIn_ne _ _ hz, ← Subst.at_nonproj θ' hlp', hat,
            Subst.at_nonproj l hlp, SubE.upShiftE_mono]

/-- A present value's view one level out, as `at_optIn_shift`. -/
theorem Subst.at_optVal_shift {H' Δ'' : Ctx} (hS' : Subst.ShiftFits H' Δ'') (θ' : Subst σ Δ'')
    (l : Subst σ H') (hT : ModalSys.T = false)
    (hat : ∀ w, θ'.at w.upShift = (l.at w).upShiftE hS') (z : VarSymb)
    (hw : θ'.wit z.upShift = (l.wit z).upShiftW hS') :
    ∀ v, (θ'.optVal z.upShift).at v.upShift = ((l.optVal z).at v).upShiftE hS'
  | .root r => by
      change (θ'.optVal z.upShift) (.root r) = ((l.optVal z) (.root r)).upShiftE _
      rw [Subst.optVal_ne _ (by intro h; cases h), Subst.optVal_ne _ (by intro h; cases h)]
      exact hat (.root r)
  | .step w s => by
      by_cases hs : s.isStruct = true
      · change (θ'.optVal z.upShift).at (.step w.upShift s.upShift) = _
        rw [Step.upShift_of_ne_up (Step.ne_up_of_isStruct hs)]
        change (if s.isStruct then ((θ'.optVal z.upShift).at w.upShift).proj s else _) =
          ((if s.isStruct then ((l.optVal z).at w).proj s else _) : SubE σ _).upShiftE _
        rw [if_pos hs, if_pos hs, Subst.at_optVal_shift hS' θ' l hT hat z hw w,
          SubE.upShiftE_proj _ hT hs]
      · have hlp : (VarSymb.step w s).lastProj = false := Bool.eq_false_iff.mpr hs
        have hlp' : (VarSymb.step w s).upShift.lastProj = false :=
          VarSymb.lastProj_upShift_of (Bool.eq_false_iff.mpr hs)
        rw [Subst.at_nonproj _ hlp', Subst.at_nonproj _ hlp]
        by_cases hz : VarSymb.step w s = .step z .dia
        · obtain ⟨rfl, rfl⟩ := VarSymb.step.inj hz
          change (θ'.optVal w.upShift) (.step w.upShift .dia) =
            ((l.optVal w) (.step w .dia)).upShiftE _
          rw [Subst.optVal_content, Subst.optVal_content, hw, WitE.valBody_upShiftW]
        · have hz' : (VarSymb.step w s).upShift ≠ .step z.upShift .dia :=
            fun h => hz (VarSymb.upShift_injective (h.trans rfl))
          rw [Subst.optVal_ne _ hz', Subst.optVal_ne _ hz, ← Subst.at_nonproj θ' hlp', hat,
            Subst.at_nonproj l hlp]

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

/-- ⭐**(E3)**: a home witness entry one level out, composed with `θ₂.up`, is its composite with
    the home level, one level out. -/
theorem WitE.comp_upShiftW {Δ₁ Δ₂ : Ctx} (θ₂ : Subst σ Δ₂) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hT : ModalSys.T = false) (hfr : Δ₂.UpFresh)
    (l₂ : SubstLevel σ Δ₂.homeD) {ιu ιl : VarSymb → VarSymb}
    (hok : Subst.Ok Δ₁.up (θ₂.up Δ₁ hU hF hfr l₂))
    (hcoh : Subst.Coh ιu Δ₁.up (θ₂.up Δ₁ hU hF hfr l₂))
    (hl : Subst.Ok Δ₁.homeD l₂.toSubstA) (hlc : Subst.Coh ιl Δ₁.homeD l₂.toSubstA)
    (hO : ModalSys.Opt = true) :
    ∀ {w : WitE σ Δ₁.homeD} {X : VarType}, w.OkW X →
      (w.upShiftW (Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD)).comp (θ₂.up Δ₁ hU hF hfr l₂) hok hcoh =
        (w.comp l₂.toSubstA hl hlc).upShiftW (Subst.ShiftFits.upFrom Δ₂ Δ₂.homeD)
  | .hide, _, _ => rfl
  | .absent, _, _ => rfl
  | .ren z, _, hz => Subst.up_wit_shift_of θ₂ Δ₁ hU hF hfr l₂ hl hlc.toCohL hO hz
  | .val t, _, _ => WitE.val_eq_of_sig (Term.subst_shift_natural
      (Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD) (Subst.ShiftFits.upFrom Δ₂ Δ₂.homeD) _ _ hok hcoh hl hlc
      hT (fun v _ _ => Subst.at_up_shift θ₂ Δ₁ hU hF hfr l₂ hT v) t)
  | .tm z b, _, hzb => by
      obtain ⟨Z, hZ⟩ := hzb.1
      have hZ' : Δ₁.up.wit z.upShift = some Z := (Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD).wit z Z hZ
      have hw2 := Subst.up_wit_shift_of θ₂ Δ₁ hU hF hfr l₂ hl hlc.toCohL hO hZ
      have hat := fun v => Subst.at_up_shift θ₂ Δ₁ hU hF hfr l₂ hT v
      cases hwl : (l₂.wit z).isWit with
      | true =>
          have hw' : ((θ₂.up Δ₁ hU hF hfr l₂).wit z.upShift).isWit = true := by
            rw [hw2, WitE.isWit_upShiftW, hwl]
          have hi : ιu z.upShift = (ιl z).upShift := by
            have h₁ := hcoh.wit hO z.upShift Z hZ' [] (WitE.lands_nil hw') (by up_free)
            have h₂ : (l₂.wit z).idxAlong [] = ιl z :=
              hlc.wit hO z Z hZ [] (WitE.lands_nil hwl) (by up_free)
            rw [hw2, WitE.idxAlong_upShiftW _ Step.UpFree.nil, h₂] at h₁
            exact h₁.symm
          simp only [WitE.upShiftW]
          rw [WitE.comp_tm _ hok hcoh hO hZ' _ hw', WitE.comp_tm _ hl hlc hO hZ b hwl]
          have key : ∀ (u : VarSymb) (_hu : u = (ιl z).upShift)
              (P : Subst.Ok (Δ₁.up.optIn z.upShift)
                ((θ₂.up Δ₁ hU hF hfr l₂).optIn z.upShift u))
              (Q : Subst.Coh ιu (Δ₁.up.optIn z.upShift)
                ((θ₂.up Δ₁ hU hF hfr l₂).optIn z.upShift u)),
              WitE.tm u (Term.subst ιu ((θ₂.up Δ₁ hU hF hfr l₂).optIn z.upShift u) P Q
                (Term.subst VarSymb.upShift (Subst.shiftS (Δ₁.up.optIn z.upShift))
                  (Subst.ok_shiftS ((Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD).optIn z))
                  (Subst.coh_shiftS ((Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD).optIn z)) b)) =
                (WitE.tm (ιl z) (Term.subst ιl (l₂.toSubstA.optIn z (ιl z))
                  (Subst.ok_optIn hl hO hZ (hlc.wit hO z Z hZ [] (WitE.lands_nil hwl)
                    (by up_free)) hwl)
                  (Subst.coh_optIn hl hlc hO hZ hwl) b)).upShiftW
                  (Subst.ShiftFits.upFrom Δ₂ Δ₂.homeD) := by
            intro u hu P Q
            subst hu
            exact WitE.tm_eq_of_sig (Term.subst_shift_natural
              ((Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD).optIn z)
              ((Subst.ShiftFits.upFrom Δ₂ Δ₂.homeD).optIn (ιl z)) _ _ P Q _ _ hT
              (fun v _ _ => Subst.at_optIn_shift _ _ _ hT hat z (ιl z) hw2 v) b)
          exact key _ hi _ _
      | false =>
          have hw' : ((θ₂.up Δ₁ hU hF hfr l₂).wit z.upShift).isWit = false := by
            rw [hw2, WitE.isWit_upShiftW, hwl]
          cases hvl : (l₂.wit z).isVal with
          | true =>
              have hv' : ((θ₂.up Δ₁ hU hF hfr l₂).wit z.upShift).isVal = true := by
                rw [hw2, WitE.isVal_upShiftW, hvl]
              simp only [WitE.upShiftW]
              rw [WitE.comp_tm_val _ hok hcoh hO hZ' _ hw' hv',
                WitE.comp_tm_val _ hl hlc hO hZ b hwl hvl]
              exact WitE.val_eq_of_sig (Term.subst_shift_natural
                ((Subst.ShiftFits.upFrom Δ₁ Δ₁.homeD).optIn z)
                (Subst.ShiftFits.upFrom Δ₂ Δ₂.homeD) _ _ _ _ _ _ hT
                (fun v _ _ => Subst.at_optVal_shift _ _ _ hT hat z hw2 v) b)
          | false =>
              have hv' : ((θ₂.up Δ₁ hU hF hfr l₂).wit z.upShift).isVal = false := by
                rw [hw2, WitE.isVal_upShiftW, hvl]
              simp only [WitE.upShiftW]
              rw [WitE.comp_tm_absent _ hok hcoh hO hZ' _ hw' hv',
                WitE.comp_tm_absent _ hl hlc hO hZ b hwl hvl]

end NatWit

/-! ## (E2): `ret` is natural in the substitution -/

section NatRet

variable {σ : Signature}

omit [ModalSys] in
theorem Step.upFree_of_struct : ∀ {π : List Step}, (∀ s ∈ π, s.isStruct = true) → Step.UpFree π
  | [], _ => Step.UpFree.nil
  | _ :: _, h => Step.UpFree.cons (Step.ne_up_of_isStruct (h _ List.mem_cons_self))
      (Step.upFree_of_struct fun s hs => h s (List.mem_cons_of_mem _ hs))

/-- A reachable address of the `□` view (without 4) is an item with projections after it. -/
theorem Ctx.boxIn_reach {Δ : Ctx} (hF : ModalSys.Four = false) {v : VarSymb} {T : VarType}
    (hv : Δ.boxIn.ref v = some T) :
    ∃ (u : VarSymb) (A : VarType) (π : List Step), Δ.ref u = some (.VTypeBox A) ∧
      Δ.boxIn (.step u .box) = some A ∧ v = (VarSymb.step u .box).ext π ∧ Step.UpFree π ∧
        ∀ s ∈ π, s.isStruct = true := by
  obtain ⟨d, U, hd, π, rfl, -, hπ⟩ := Ctx.ref_decomp _ v hv
  match d with
  | .step u .box => exact ⟨u, U, π, (Ctx.boxIn_box hd).2, hd, rfl, Step.upFree_of_struct hπ, hπ⟩
  | .step u .keep =>
      have := (Ctx.boxIn_keep hd).1
      rw [hF] at this
      cases this
  | .root _ => cases hd
  | .step _ .fst => cases hd
  | .step _ .snd => cases hd
  | .step _ .dia => cases hd
  | .step _ .here => cases hd
  | .step _ .at => cases hd
  | .step _ (.up _ _) => cases hd

/-- Two contexts agreeing at an address agree along any projections from it. -/
theorem Ctx.ref_ext_struct {Γ Γ' : Ctx} {d d' : VarSymb} (h : Γ.ref d = Γ'.ref d') :
    ∀ π : List Step, (∀ s ∈ π, s.isStruct = true) → Γ.ref (d.ext π) = Γ'.ref (d'.ext π) := by
  intro π
  induction π using List.reverseRecOn with
  | nil => intro _; exact h
  | append_singleton q s ih =>
      intro hπ
      have hs := hπ s (List.mem_append_right _ (List.mem_singleton_self _))
      rw [VarSymb.ext_step, VarSymb.ext_step, Ctx.ref_step_proj _ _ hs, Ctx.ref_step_proj _ _ hs,
        ih fun s' hs' => hπ s' (List.mem_append_left _ hs')]

/-- At a reachable address of the `□` view, `ret` is a renaming by its address map. -/
theorem Subst.at_retS {Δ : Ctx} (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) {v : VarSymb}
    {T : VarType} (hv : Δ.boxIn.ref v = some T) :
    (Subst.retS (σ := σ) Δ.up).at v = .ren (Subst.retIdx Δ v) := by
  obtain ⟨u, A, π, hu, -, rfl, hup, hπ⟩ := Ctx.boxIn_reach hF hv
  rw [Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) π hup, Subst.retIdx_box hu]
  clear hv hup
  induction π using List.reverseRecOn with
  | nil => rfl
  | append_singleton q s ih =>
      have hs := hπ s (List.mem_append_right _ (List.mem_singleton_self _))
      rw [VarSymb.ext_step, VarSymb.ext_step]
      change (if s.isStruct then ((Subst.retS Δ.up).at _).proj s else _) = _
      rw [if_pos hs, ih fun s' hs' => hπ s' (List.mem_append_left _ hs')]
      rfl

/-- `ret` is a renaming the pull-back can use (the target up-fresh, without 4). -/
theorem Subst.renFits_ret {Δ : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) :
    Subst.RenFits Δ.boxIn Δ.up (Subst.retIdx Δ) (fun y => .step y (.up .back 0))
      (Subst.retIdx Δ) where
  ref v T hv := by
    obtain ⟨u, A, π, hu, hd, rfl, hup, hπ⟩ := Ctx.boxIn_reach hF hv
    rw [Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) π hup, Subst.retIdx_box hu,
      ← hv]
    exact Ctx.ref_ext_struct (by rw [Subst.up_ref_back hU hu, Ctx.ref_nonproj _ rfl, hd]) π hπ
  proj v s T hv hs := by
    have hv₀ : Δ.boxIn.ref v ≠ none := fun h => by
      rw [Ctx.ref_step_proj _ v hs, h] at hv
      cases hv
    obtain ⟨U, hU'⟩ := Option.ne_none_iff_exists'.mp hv₀
    obtain ⟨u, A, π, hu, -, rfl, hup, hπ⟩ := Ctx.boxIn_reach hF hU'
    rw [← VarSymb.ext_step, Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) _
        (Step.UpFree.append hup (Step.UpFree.cons (Step.ne_up_of_isStruct hs) Step.UpFree.nil)),
      Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) π hup, VarSymb.ext_step]
  ext v T hv p hp := by
    obtain ⟨u, A, π, hu, -, rfl, hup, -⟩ := Ctx.boxIn_reach hF hv
    rw [← VarSymb.ext_append, Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) _
        (Step.UpFree.append hup hp),
      Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) π hup, VarSymb.ext_append]
  wit y X hy := Subst.up_wit_back hU (Ctx.boxIn_wit.mp hy).2.2
  witExt y X hy p hw hp := (Subst.retIdx_wit hfr (Ctx.boxIn_wit.mp hy).2.2 p hw hp).symm
  dia y X _ hyd := by cases hyd

/-- Unboxing an entry, then `ret`, is its back image. -/
theorem SubE.comp_retS_unbox {Δ : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) :
    ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
      e.unbox.comp (Subst.retS Δ.up) (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr) =
        e.backUp hU hF hfr
  | .ren m, A, hm => by
      have hk : ModalSys.keepOnly = false := by simp [ModalSys.keepOnly, hF]
      change (Subst.retS Δ.up).at m.inner = _
      rw [VarSymb.inner_box hk]
      rfl
  | .tm (.boxtm _), _, _ => rfl
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.diatm _ _ _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- ⭐**(E2): `ret` is natural.**  A back image of a composite entry is the back image composed with
    `θ₂.up`. -/
theorem SubE.comp_backUp {Δ₁ Δ₂ : Ctx} (θ₂ : Subst σ Δ₂) {ι₂ ιu : VarSymb → VarSymb}
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hT : ModalSys.T = false) (hfr₁ : Δ₁.UpFresh)
    (hfr₂ : Δ₂.UpFresh) (l₂ : SubstLevel σ Δ₂.homeD)
    (hok : Subst.Ok Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂))
    (hcoh : Subst.Coh ιu Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂)) :
    ∀ {e : SubE σ Δ₁} {A : VarType}, e.OkRef (.VTypeBox A) →
      (e.comp θ₂ hθ₂ hc₂).backUp hU hF hfr₂ =
        (e.backUp hU hF hfr₁).comp (θ₂.up Δ₁ hU hF hfr₂ l₂) hok hcoh
  | .ren m, A, hm => by
      change (θ₂.at m).backUp hU hF hfr₂ = (θ₂.up Δ₁ hU hF hfr₂ l₂).at (.step m (.up .back 0))
      rw [Subst.at_nonproj (θ₂.up Δ₁ hU hF hfr₂ l₂) (v := .step m (.up .back 0)) rfl]
      rfl
  | .tm (.boxtm s), _, _ => by
      have hr := Subst.renFits_ret hU hF hfr₁
      have hP := Subst.ok_pullRen (θ := θ₂.up Δ₁ hU hF hfr₂ l₂) hok hr
      have hPc := Subst.coh_pullRen hok hcoh hr hT
      have hA := Term.subst_comp_sig (Subst.retS Δ₁.up) (θ₂.up Δ₁ hU hF hfr₂ l₂)
        ((θ₂.up Δ₁ hU hF hfr₂ l₂).pullRen (Subst.retIdx Δ₁) (fun y => .step y (.up .back 0)))
        (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr₁) hok hcoh hP hPc
        (Subst.simT_of fun v T hlp hv => by
          match v with
          | .step u .box =>
              have hu := (Ctx.boxIn_box hv).2
              change SubE.Sim T ((θ₂.up Δ₁ hU hF hfr₂ l₂).at (Subst.retIdx Δ₁ (.step u .box)))
                ((θ₂.up Δ₁ hU hF hfr₂ l₂).at (.step u (.up .back 0)))
              rw [Subst.retIdx_box hu]
              exact .refl _
          | .step u .keep =>
              have := (Ctx.boxIn_keep hv).1
              rw [hF] at this
              cases this
          | .root _ => cases hv
          | .step _ .fst => cases hv
          | .step _ .snd => cases hv
          | .step _ .dia => cases hv
          | .step _ .here => cases hv
          | .step _ .at => cases hv
          | .step _ (.up _ _) => cases hv) s
      have hB := Term.subst_comp_sig θ₂.box (Subst.retS Δ₂.up)
        ((θ₂.up Δ₁ hU hF hfr₂ l₂).pullRen (Subst.retIdx Δ₁) (fun y => .step y (.up .back 0)))
        (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) (Subst.ok_retS_box hU hF)
        (Subst.coh_retS_box hU hF hfr₂) hP hPc
        (Subst.simT_of fun v T hlp hv => by
          match v with
          | .step u .box =>
              have hu := (Ctx.boxIn_box hv).2
              change SubE.Sim T ((θ₂.up Δ₁ hU hF hfr₂ l₂).at (Subst.retIdx Δ₁ (.step u .box)))
                ((θ₂.at u).unbox.comp (Subst.retS Δ₂.up) _ _)
              rw [Subst.retIdx_box hu, SubE.comp_retS_unbox hU hF hfr₂
                (Subst.okRef_at hθ₂ hu), Subst.at_nonproj _ rfl]
              exact .refl _
          | .step u .keep =>
              have := (Ctx.boxIn_keep hv).1
              rw [hF] at this
              cases this
          | .root _ => cases hv
          | .step _ .fst => cases hv
          | .step _ .snd => cases hv
          | .step _ .dia => cases hv
          | .step _ .here => cases hv
          | .step _ .at => cases hv
          | .step _ (.up _ _) => cases hv) s
      change SubE.tm (Term.subst (Subst.retIdx Δ₂) (Subst.retS Δ₂.up) _ _
        (Term.subst ι₂ θ₂.box (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) s)) =
          SubE.tm (Term.subst ιu (θ₂.up Δ₁ hU hF hfr₂ l₂) hok hcoh
            (Term.subst (Subst.retIdx Δ₁) (Subst.retS Δ₁.up) _ _ s))
      exact (SubE.tm_eq_of_sig hB).trans (SubE.tm_eq_of_sig hA).symm
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.diatm _ _ _), _, he => nomatch he
  | .hide, _, he => he.elim

end NatRet

/-! ## (E5): back witnesses, natural in the substitution -/

section NatBack

variable {σ : Signature}

/-- ⭐**Substitution is natural through a renaming**: a term renamed by `ρ` (an address map `r`
    at every item) and substituted by `θ'` is the term substituted by `l` and renamed by `ρ'`,
    when `θ'` at each item's image agrees with `l`'s entry renamed. -/
theorem Term.subst_ren_natural {Γ Γ' H Δ'' : Ctx} (ρ : Subst σ Γ')
    {r rw ιr ιρ ι' ιl ιρ' : VarSymb → VarSymb} (hr : Subst.RenFits Γ Γ' r rw ιr)
    (hρ : Subst.Ok Γ ρ) (hρc : Subst.Coh ιρ Γ ρ)
    (hρat : ∀ v T, v.lastProj = false → Γ v = some T → ρ v = .ren (r v))
    (θ' : Subst σ Δ'') (hθ' : Subst.Ok Γ' θ') (hc' : Subst.Coh ι' Γ' θ')
    (l : Subst σ H) (hl : Subst.Ok Γ l) (hlc : Subst.Coh ιl Γ l)
    (ρ' : Subst σ Δ'') (hρ' : Subst.Ok H ρ') (hρ'c : Subst.Coh ιρ' H ρ') (hT : ModalSys.T = false)
    (hat : ∀ v T, v.lastProj = false → Γ v = some T →
      SubE.Sim T (θ'.at (r v)) ((l v).comp ρ' hρ' hρ'c))
    {A : VarType} {a : Ann A} (t : Term σ Γ A a) :
    (⟨_, Term.subst ι' θ' hθ' hc' (Term.subst ιρ ρ hρ hρc t)⟩ : Σ b, Term σ Δ'' A b) =
      ⟨_, Term.subst ιρ' ρ' hρ' hρ'c (Term.subst ιl l hl hlc t)⟩ := by
  have hP := Subst.ok_pullRen (θ := θ') hθ' hr
  have hPc := Subst.coh_pullRen hθ' hc' hr hT
  have hA := Term.subst_comp_sig ρ θ' (θ'.pullRen r rw) hρ hρc hθ' hc' hP hPc
    (Subst.simT_of fun v T hlp hv => by
      change SubE.Sim T (θ'.at (r v)) ((ρ v).comp θ' hθ' hc')
      rw [hρat v T hlp hv]
      exact .refl _) t
  have hB := Term.subst_comp_sig l ρ' (θ'.pullRen r rw) hl hlc hρ' hρ'c hP hPc
    (Subst.simT_of fun v T hlp hv => hat v T hlp hv) t
  exact hA.trans hB.symm

/-- A reachable address of a `◇` view (without 4): an item `u.box` or the content `z.dia`, with
    projections after it. -/
theorem Ctx.diaIn_reach {Δ : Ctx} (hF : ModalSys.Four = false) {z v : VarSymb} {T : VarType}
    (hv : (Δ.diaIn z).ref v = some T) :
    (∃ (u : VarSymb) (A : VarType) (π : List Step), Δ.ref u = some (.VTypeBox A) ∧
      Δ.diaIn z (.step u .box) = some A ∧ v = (VarSymb.step u .box).ext π ∧ Step.UpFree π ∧
        ∀ s ∈ π, s.isStruct = true) ∨
    (∃ (Z : VarType) (π : List Step), Δ.ref z = some (.VTypeDia Z) ∧
      Δ.diaIn z (.step z .dia) = some Z ∧ v = (VarSymb.step z .dia).ext π ∧ Step.UpFree π ∧
        ∀ s ∈ π, s.isStruct = true) := by
  obtain ⟨d, U, hd, π, rfl, -, hπ⟩ := Ctx.ref_decomp _ v hv
  have hk : ModalSys.keepOpt = false :=
    ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])
  match d with
  | .step u .box =>
      exact .inl ⟨u, U, π, (Ctx.boxIn_box (Γ := Δ) hd).2, hd, rfl, Step.upFree_of_struct hπ, hπ⟩
  | .step u .dia =>
      obtain ⟨-, rfl, hx⟩ := Ctx.diaIn_dia hd
      exact .inr ⟨U, π, hx, hd, rfl, Step.upFree_of_struct hπ, hπ⟩
  | .step u .keep =>
      have := (Ctx.boxIn_keep (Γ := Δ) hd).1
      rw [hF] at this
      cases this
  | .step u .at =>
      have := (Ctx.diaIn_at hd).1
      rw [hk] at this
      cases this
  | .root _ => cases hd
  | .step _ .fst => cases hd
  | .step _ .snd => cases hd
  | .step _ .here => cases hd
  | .step _ (.up _ _) => cases hd

/-- `ret` along a path from a reachable address of a `◇` view is `ret` at the address, extended. -/
theorem Subst.retIdx_diaIn {Δ : Ctx} (hF : ModalSys.Four = false) (hfr : Δ.UpFresh)
    {z v : VarSymb} {T : VarType} (hv : (Δ.diaIn z).ref v = some T) {p : List Step}
    (hp : Step.UpFree p) : Subst.retIdx Δ (v.ext p) = (Subst.retIdx Δ v).ext p := by
  rcases Ctx.diaIn_reach hF hv with ⟨u, A, π, hu, -, rfl, hup, -⟩ | ⟨Z, π, hz, -, rfl, hup, -⟩
  · rw [← VarSymb.ext_append, Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) _
        (Step.UpFree.append hup hp),
      Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) π hup, VarSymb.ext_append]
  · rw [← VarSymb.ext_append, Subst.retIdx_ext hfr (show Δ.ItemAt z .dia from ⟨Z, hz⟩) _
        (Step.UpFree.append hup hp),
      Subst.retIdx_ext hfr (show Δ.ItemAt z .dia from ⟨Z, hz⟩) π hup, VarSymb.ext_append]

/-- `ret` into a `◇` view's back image is a renaming the pull-back can use. -/
theorem Subst.renFits_retDia {Δ : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) {z : VarSymb} :
    Subst.RenFits (Δ.diaIn z) (Δ.up.optIn (.step z (.up .back 0))) (Subst.retIdx Δ)
      (fun y => .step y (.up .back 0)) (Subst.retIdx Δ) where
  ref v T hv := by
    rcases Ctx.diaIn_reach hF hv with ⟨u, A, π, hu, hd, rfl, hup, hπ⟩ |
        ⟨Z, π, hz, hd, rfl, hup, hπ⟩
    · rw [Subst.retIdx_ext hfr (show Δ.ItemAt u .box from ⟨A, hu⟩) π hup, Subst.retIdx_box hu,
        ← hv]
      exact Ctx.ref_ext_struct (((Ctx.le_optIn _ _).ref (Subst.up_ref_back hU hu)).trans
        ((Ctx.ref_nonproj _ rfl).trans hd).symm) π hπ
    · rw [Subst.retIdx_ext hfr (show Δ.ItemAt z .dia from ⟨Z, hz⟩) π hup,
        Subst.retIdx_dia hfr hz, ← hv]
      have hb : (Δ.up.optIn (.step z (.up .back 0))).ref (.step (.step z (.up .back 0)) .dia) =
          some Z := by
        rw [Ctx.ref_nonproj _ rfl, Ctx.optIn_content (Subst.up_wit_back hU hz)]
      exact Ctx.ref_ext_struct (hb.trans ((Ctx.ref_nonproj _ rfl).trans hd).symm) π hπ
  proj v s T hv hs := by
    have hv₀ : (Δ.diaIn z).ref v ≠ none := fun h => by
      rw [Ctx.ref_step_proj _ v hs, h] at hv
      cases hv
    obtain ⟨U, hU'⟩ := Option.ne_none_iff_exists'.mp hv₀
    exact Subst.retIdx_diaIn hF hfr hU' (p := [s])
      (Step.UpFree.cons (Step.ne_up_of_isStruct hs) Step.UpFree.nil)
  ext v T hv p hp := Subst.retIdx_diaIn hF hfr hv hp
  wit y X hy := (Ctx.le_optIn _ _).wit _ _
    (Subst.up_wit_back hU (Ctx.boxIn_wit.mp (show Δ.boxIn.wit y = some X from hy)).2.2)
  witExt y X hy p hw hp :=
    (Subst.retIdx_wit hfr (Ctx.boxIn_wit.mp (show Δ.boxIn.wit y = some X from hy)).2.2 p hw hp).symm
  dia y X _ hyd := by
    obtain ⟨-, rfl, hx⟩ := Ctx.diaIn_dia hyd
    exact Subst.retIdx_dia hfr hx

/-- A back image's entry, read in a `◇` view's back image: unboxing, then `ret`, is the back image
    weakened. -/
theorem SubE.comp_retS_unbox_dia {Δ : Ctx} (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (x w : VarSymb)
    (hok : Subst.Ok (Δ.diaIn x) (Subst.retS (σ := σ) (Δ.up.optIn w)))
    (hcoh : Subst.Coh (Subst.retIdx Δ) (Δ.diaIn x) (Subst.retS (σ := σ) (Δ.up.optIn w))) :
    ∀ {e : SubE σ Δ} {A : VarType}, e.OkRef (.VTypeBox A) →
      (e.unbox.mono (Ctx.le_boxIn_diaIn Δ x)).comp (Subst.retS (Δ.up.optIn w)) hok hcoh =
        (e.backUp hU hF hfr).mono (Ctx.le_optIn Δ.up w)
  | .ren m, _, _ => by
      have hk : ModalSys.keepOnly = false := by simp [ModalSys.keepOnly, hF]
      change (Subst.retS (Δ.up.optIn w)).at m.inner = _
      rw [VarSymb.inner_box hk]
      rfl
  | .tm (.boxtm s), _, _ => by
      change SubE.tm (Term.subst (Subst.retIdx Δ) (Subst.retS (Δ.up.optIn w)) hok hcoh
          (Term.mono (Ctx.le_boxIn_diaIn Δ x) s)) =
        SubE.tm (Term.mono (Ctx.le_optIn Δ.up w) (Term.subst (Subst.retIdx Δ) (Subst.retS Δ.up)
          (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr) s))
      rw [Term.subst_mono, Term.mono_subst]
      refine congrArg SubE.tm (Term.subst_congr_eq _ _ _ _ _ _
        (Subst.simT_of fun v T _ _ => ?_) s)
      change SubE.Sim T ((Subst.retS _) v) (((Subst.retS _) v).mono _)
      rcases v with _ | ⟨u, s⟩
      · exact .refl _
      · cases s <;> exact .refl _
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.diatm _ _ _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- A possible object's content, read in its view's back image, is its back witness's body. -/
theorem SubE.comp_retS_diaBody {Δ : Ctx} (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hfr : Δ.UpFresh) (x : VarSymb)
    (hok : Subst.Ok (Δ.diaIn x) (Subst.retS (σ := σ) (Δ.up.optIn (.step x (.up .back 0)))))
    (hcoh : Subst.Coh (Subst.retIdx Δ) (Δ.diaIn x)
      (Subst.retS (σ := σ) (Δ.up.optIn (.step x (.up .back 0))))) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) → e.idxAlong [] = x →
      (e.diaBody x).comp (Subst.retS (Δ.up.optIn (.step x (.up .back 0)))) hok hcoh =
        (e.toBackWit hU hF hfr).optBody (.step x (.up .back 0))
  | .ren m, _, _, hm => by
      change m = x at hm
      subst hm
      rfl
  | .tm (.diatm y hy u), _, _, hm => by
      change y = x at hm
      subst hm
      change SubE.comp (Subst.retS _) hok hcoh (if h : y = y then _ else _) =
        (if h : VarSymb.step y (.up .back 0) = .step y (.up .back 0) then _ else _)
      rw [dif_pos rfl, dif_pos rfl, Term.mono_refl, Term.mono_refl]
      rfl
  | .tm (.var _ _), _, he, _ => nomatch he
  | .tm (.func _), _, he, _ => nomatch he
  | .tm .unit, _, he, _ => nomatch he
  | .tm (.pair _ _), _, he, _ => nomatch he
  | .tm (.boxtm _), _, he, _ => nomatch he
  | .hide, _, he, _ => he.elim

/-- A possible object's back witness is a witness, landing at the object's back entry. -/
theorem SubE.toBackWit_wit {Δ : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
      (e.toBackWit hU hF hfr).isWit = true ∧
        (e.toBackWit hU hF hfr).idxAlong [] = .step (e.idxAlong []) (.up .back 0)
  | .ren _, _, _ => ⟨rfl, rfl⟩
  | .tm (.diatm _ _ _), _, _ => ⟨rfl, rfl⟩
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => he.elim

/-- ⭐**(E5): back witnesses are natural.**  A possible object's back witness, composed with
    `θ₂.up`, is the back witness of its composite entry. -/
theorem SubE.comp_toBackWit {Δ₁ Δ₂ : Ctx} (θ₂ : Subst σ Δ₂) {ι₂ ιu : VarSymb → VarSymb}
    (hθ₂ : Subst.Ok Δ₁ θ₂) (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hT : ModalSys.T = false) (hfr₁ : Δ₁.UpFresh)
    (hfr₂ : Δ₂.UpFresh) (l₂ : SubstLevel σ Δ₂.homeD)
    (hok : Subst.Ok Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂))
    (hcoh : Subst.Coh ιu Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂)) (hO : ModalSys.Opt = true) :
    ∀ {e : SubE σ Δ₁} {X : VarType}, e.OkRef (.VTypeDia X) →
      (e.toBackWit hU hF hfr₁).comp (θ₂.up Δ₁ hU hF hfr₂ l₂) hok hcoh =
        (e.comp θ₂ hθ₂ hc₂).toBackWit hU hF hfr₂
  | .ren m, _, _ => Subst.up_wit_backW θ₂ Δ₁ hU hF hfr₂ l₂ m
  | .tm (.diatm z hz b), _, _ => by
      have hz' := hz
      obtain ⟨Z, hZ⟩ := hz'
      have hw₂ : (θ₂.at z).idxAlong [] = ι₂ z := hc₂ z _ hZ [] (by up_free)
      have hZ₂ : ∃ Z₂, Δ₂.ref (ι₂ z) = some (.VTypeDia Z₂) :=
        SubE.ref_witness (Subst.okRef_at hθ₂ hZ) hw₂
      have hZ' : Δ₁.up.wit (.step z (.up .back 0)) = some Z := Subst.up_wit_back hU hZ
      have hwb := Subst.up_wit_backW θ₂ Δ₁ hU hF hfr₂ l₂ z
      obtain ⟨hwt, hwi⟩ := SubE.toBackWit_wit hU hF hfr₂ (Subst.okRef_at hθ₂ hZ)
      have hw' : ((θ₂.up Δ₁ hU hF hfr₂ l₂).wit (.step z (.up .back 0))).isWit = true := by
        rw [hwb, hwt]
      have hi : ιu (.step z (.up .back 0)) = .step (ι₂ z) (.up .back 0) := by
        have h₁ := hcoh.wit hO _ Z hZ' [] (WitE.lands_nil hw') (by up_free)
        rw [hwb, hwi, hw₂] at h₁
        exact h₁.symm
      rw [show (SubE.tm (Term.diatm z hz b)).toBackWit hU hF hfr₁ =
          WitE.tm (.step z (.up .back 0)) (Term.subst (Subst.retIdx Δ₁)
            (Subst.retS (Δ₁.up.optIn (.step z (.up .back 0)))) (Subst.ok_retS_dia hU hF hz)
            (Subst.coh_retS_dia hU hF hfr₁ hz) b) from rfl,
        WitE.comp_tm _ hok hcoh hO hZ' _ hw']
      have key : ∀ (u : VarSymb) (_hu : u = .step (ι₂ z) (.up .back 0))
          (P : Subst.Ok (Δ₁.up.optIn (.step z (.up .back 0)))
            ((θ₂.up Δ₁ hU hF hfr₂ l₂).optIn (.step z (.up .back 0)) u))
          (Q : Subst.Coh ιu (Δ₁.up.optIn (.step z (.up .back 0)))
            ((θ₂.up Δ₁ hU hF hfr₂ l₂).optIn (.step z (.up .back 0)) u)),
          WitE.tm u (Term.subst ιu ((θ₂.up Δ₁ hU hF hfr₂ l₂).optIn (.step z (.up .back 0)) u) P Q
            (Term.subst (Subst.retIdx Δ₁) (Subst.retS (Δ₁.up.optIn (.step z (.up .back 0))))
              (Subst.ok_retS_dia hU hF hz) (Subst.coh_retS_dia hU hF hfr₁ hz) b)) =
            (SubE.tm (Term.subst ι₂ θ₂ hθ₂ hc₂ (Term.diatm z hz b))).toBackWit hU hF hfr₂ := by
        intro u hu P Q
        subst hu
        refine WitE.tm_eq_of_sig (Term.subst_ren_natural _ (Subst.renFits_retDia hU hF hfr₁)
          _ _ (fun v T _ hv => ?_) _ P Q (θ₂.dia z (ι₂ z)) (Subst.ok_dia hθ₂ hz hw₂)
          (Subst.coh_dia hθ₂ hc₂ hz) _ (Subst.ok_retS_dia hU hF hZ₂)
          (Subst.coh_retS_dia hU hF hfr₂ hZ₂) hT (fun v T _ hv => ?_) b)
        · match v with
          | .step u .box => rw [Subst.retIdx_box (Ctx.boxIn_box (Γ := Δ₁) hv).2]; rfl
          | .step u .dia =>
              obtain ⟨-, rfl, hx⟩ := Ctx.diaIn_dia hv
              rw [Subst.retIdx_dia hfr₁ hx]
              rfl
          | .step u .keep =>
              have := (Ctx.boxIn_keep (Γ := Δ₁) hv).1
              rw [hF] at this
              cases this
          | .step u .at =>
              have := (Ctx.diaIn_at hv).1
              rw [ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])] at this
              cases this
          | .root _ => cases hv
          | .step _ .fst => cases hv
          | .step _ .snd => cases hv
          | .step _ .here => cases hv
          | .step _ (.up _ _) => cases hv
        · match v with
          | .step u .box =>
              have hu := (Ctx.boxIn_box (Γ := Δ₁) hv).2
              rw [Subst.retIdx_box hu, Subst.at_nonproj _ rfl,
                Subst.optIn_ne _ _ (by intro h; cases h)]
              change SubE.Sim T (((θ₂.up Δ₁ hU hF hfr₂ l₂).ty (.step u (.up .back 0))).mono _)
                (((θ₂.at u).unbox.mono (Ctx.le_boxIn_diaIn Δ₂ (ι₂ z))).comp _ _ _)
              rw [Subst.up_ty_back, SubE.comp_retS_unbox_dia hU hF hfr₂ _ _ _ _
                (Subst.okRef_at hθ₂ hu)]
              exact .refl _
          | .step u .dia =>
              obtain ⟨-, rfl, hx⟩ := Ctx.diaIn_dia hv
              rw [Subst.retIdx_dia hfr₁ hx, Subst.at_nonproj _ rfl, Subst.optIn_content, hwb]
              change SubE.Sim T _ ((if u = u then (θ₂.at u).diaBody (ι₂ u) else .hide).comp _ _ _)
              rw [if_pos rfl, SubE.comp_retS_diaBody hU hF hfr₂ _ _ _ (Subst.okRef_at hθ₂ hZ) hw₂]
              exact .refl _
          | .step u .keep =>
              have := (Ctx.boxIn_keep (Γ := Δ₁) hv).1
              rw [hF] at this
              cases this
          | .step u .at =>
              have := (Ctx.diaIn_at hv).1
              rw [ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])] at this
              cases this
          | .root _ => cases hv
          | .step _ .fst => cases hv
          | .step _ .snd => cases hv
          | .step _ .here => cases hv
          | .step _ (.up _ _) => cases hv
      exact key _ hi _ _
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => he.elim

end NatBack

/-! ## Composite homes, read off (docs §12.67, 3g) -/

section CompHomes

variable {σ : Signature} {ι₁ ι₂ : VarSymb → VarSymb} {Γ Δ₁ Δ₂ : Ctx}

/-- `Ok` reads only the entries. -/
theorem Subst.Ok.of_entries {G Δ : Ctx} {θ θ' : Subst σ Δ} (hty : θ.ty = θ'.ty)
    (hwit : θ.wit = θ'.wit) (h : Subst.Ok G θ) : Subst.Ok G θ' := by
  obtain ⟨t, w, _⟩ := θ
  obtain ⟨t', w', _⟩ := θ'
  simp only at hty hwit
  subst hty hwit
  exact ⟨h.1, h.2⟩

/-- ⭐**Composing reads only the entries**: two coherent substitutions with the same entries, under
    any index maps, compose alike. -/
theorem SubE.comp_congr {θ θ' : Subst σ Δ₂} {ι ι' : VarSymb → VarSymb} (hty : θ.ty = θ'.ty)
    (hθ : Subst.Ok Δ₁ θ) (hθ' : Subst.Ok Δ₁ θ') (hc : Subst.Coh ι Δ₁ θ)
    (hc' : Subst.Coh ι' Δ₁ θ') :
    ∀ e : SubE σ Δ₁, e.comp θ hθ hc = e.comp θ' hθ' hc'
  | .hide => rfl
  | .ren w => congrFun (Subst.at_congr hty) w
  | .tm s => SubE.tm_eq_of_sig (Term.subst_congr θ θ' hθ hθ' hc hc'
      (fun v _ _ => by rw [Subst.at_congr hty]; exact .refl _) s)

theorem WitE.comp_congr {θ θ' : Subst σ Δ₂} {ι ι' : VarSymb → VarSymb} (hty : θ.ty = θ'.ty)
    (hwit : θ.wit = θ'.wit) (hθ : Subst.Ok Δ₁ θ) (hθ' : Subst.Ok Δ₁ θ')
    (hc : Subst.Coh ι Δ₁ θ) (hc' : Subst.Coh ι' Δ₁ θ') :
    ∀ w : WitE σ Δ₁, w.comp θ hθ hc = w.comp θ' hθ' hc'
  | .hide => rfl
  | .absent => rfl
  | .ren z => congrFun hwit z
  | .val t => WitE.val_eq_of_sig (Term.subst_congr θ θ' hθ hθ' hc hc'
      (fun v _ _ => by rw [Subst.at_congr hty]; exact .refl _) t)
  | .tm z b => by
      by_cases h : ModalSys.Opt = true ∧ (Δ₁.wit z).isSome = true
      · obtain ⟨hO, hz⟩ := h
        obtain ⟨Z, hZ⟩ := Option.isSome_iff_exists.mp hz
        have hwe : θ.wit z = θ'.wit z := congrFun hwit z
        by_cases hw : (θ.wit z).isWit = true
        · have hw' : (θ'.wit z).isWit = true := hwe ▸ hw
          rw [WitE.comp_tm θ hθ hc hO hZ b hw, WitE.comp_tm θ' hθ' hc' hO hZ b hw']
          have hi : ι z = ι' z := by
            have h₁ := hc.wit hO z Z hZ [] (WitE.lands_nil hw) (by up_free)
            have h₂ := hc'.wit hO z Z hZ [] (WitE.lands_nil hw') (by up_free)
            rw [hwe] at h₁
            exact h₁.symm.trans h₂
          have hto : ∀ u, (θ.optIn z u).ty = (θ'.optIn z u).ty := fun u => by
            funext v
            change (if v = .step z .dia then (θ.wit z).optBody u else (θ v).mono _) =
              (if v = .step z .dia then (θ'.wit z).optBody u else (θ' v).mono _)
            rw [hwe, show θ v = θ' v from congrFun hty v]
          have key : ∀ (u : VarSymb) (_hu : u = ι' z) (P : Subst.Ok (Δ₁.optIn z) (θ.optIn z u))
              (Q : Subst.Coh ι (Δ₁.optIn z) (θ.optIn z u)),
              WitE.tm u (Term.subst ι (θ.optIn z u) P Q b) =
                WitE.tm (ι' z) (Term.subst ι' (θ'.optIn z (ι' z))
                  (Subst.ok_optIn hθ' hO hZ
                    (hc'.wit hO z Z hZ [] (WitE.lands_nil hw') (by up_free)) hw')
                  (Subst.coh_optIn hθ' hc' hO hZ hw') b) := by
            intro u hu P Q
            subst hu
            exact WitE.tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _
              (fun v _ _ => by rw [Subst.at_congr (hto _)]; exact .refl _) b)
          exact key _ hi _ _
        · have hw₀ : (θ.wit z).isWit = false := Bool.eq_false_iff.mpr hw
          have hw₀' : (θ'.wit z).isWit = false := hwe ▸ hw₀
          by_cases hv : (θ.wit z).isVal = true
          · have hv' : (θ'.wit z).isVal = true := hwe ▸ hv
            rw [WitE.comp_tm_val θ hθ hc hO hZ b hw₀ hv,
              WitE.comp_tm_val θ' hθ' hc' hO hZ b hw₀' hv']
            have hto : (θ.optVal z).ty = (θ'.optVal z).ty := by
              funext v
              change (if v = .step z .dia then (θ.wit z).valBody else θ v) =
                (if v = .step z .dia then (θ'.wit z).valBody else θ' v)
              rw [hwe, show θ v = θ' v from congrFun hty v]
            exact WitE.val_eq_of_sig (Term.subst_congr _ _ _ _ _ _
              (fun v _ _ => by rw [Subst.at_congr hto]; exact .refl _) b)
          · have hv₀ : (θ.wit z).isVal = false := Bool.eq_false_iff.mpr hv
            rw [WitE.comp_tm_absent θ hθ hc hO hZ b hw₀ hv₀,
              WitE.comp_tm_absent θ' hθ' hc' hO hZ b hw₀' (hwe ▸ hv₀)]
      · change dite _ _ _ = dite _ _ _
        rw [dif_neg h, dif_neg h]

namespace Subst

theorem compO_some {G H : Ctx} (l₁ : SubstLevel σ G) (l₂ : SubstLevel σ H)
    (h : ∃ ι', Ok G l₂.toSubstA ∧ CohL ι' G l₂.toSubstA) :
    compO (some l₁) (some l₂) = some ⟨fun v => (l₁.ty v).comp l₂.toSubstA h.choose_spec.1 (cohA h),
      fun y => (l₁.wit y).comp l₂.toSubstA h.choose_spec.1 (cohA h)⟩ := dif_pos h

theorem compO_none_right {G H : Ctx} : ∀ o : Option (SubstLevel σ G),
    compO (H := H) o none = none
  | none => rfl
  | some _ => rfl

/-- ⭐**A level made from agreeing substitutions agrees with the composite level**: the top level
    a view pushes, for the first substitution against the composite of the others. -/
theorem simLv_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) :
    SimLv Γ (some (⟨θ₃.ty, θ₃.wit⟩ : SubstLevel σ Δ₂))
      (compO (some (⟨θ₁.ty, θ₁.wit⟩ : SubstLevel σ Δ₁)) (some ⟨θ₂.ty, θ₂.wit⟩)) := by
  have h : ∃ ι', Ok Δ₁ (⟨θ₂.ty, θ₂.wit⟩ : SubstLevel σ Δ₂).toSubstA ∧
      CohL ι' Δ₁ (⟨θ₂.ty, θ₂.wit⟩ : SubstLevel σ Δ₂).toSubstA :=
    ⟨ι₂, Ok.of_entries (θ := θ₂) rfl rfl hθ₂, CohL.congr (θ := θ₂) rfl rfl hc₂.toCohL⟩
  rw [compO_some _ _ h]
  refine ⟨SimT.congr (θ₁ := θ₃) (θ₂ := θ₁.comp θ₂ hθ₂ hc₂) rfl
    (funext fun v => SubE.comp_congr (θ := θ₂)
      (θ' := (⟨θ₂.ty, θ₂.wit⟩ : SubstLevel σ Δ₂).toSubstA) rfl hθ₂ h.choose_spec.1 hc₂ (cohA h)
      (θ₁ v))
    hs.ty, fun hO y X hy => ?_⟩
  change WitE.Sim X (θ₃.wit y) ((θ₁.wit y).comp _ _ _)
  rw [← WitE.comp_congr (θ := θ₂) (θ' := (⟨θ₂.ty, θ₂.wit⟩ : SubstLevel σ Δ₂).toSubstA) rfl rfl
    hθ₂ _ hc₂ _ (θ₁.wit y)]
  exact hs.wit hO y X hy

/-- Agreeing homes with agreeing levels pushed on top. -/
theorem simHomesC_pushL {θ θ' : Subst σ Δ₂} {a a' : Option (SubstLevel σ Δ₂)}
    (hl : SimLv Γ a a') (hsh : SimHomes Γ θ θ') (hU : ModalSys.upOn = true) :
    SimHomesC Γ (SubstStack.push a (θ.home hU)) (SubstStack.push a' (θ'.home hU)) := by
  rcases Γ with ⟨_, _, _, _, _ | G₀⟩ <;> rcases Δ₂ with ⟨_, _, _, _, _ | _⟩
  · exact hl
  · exact hl
  · exact ⟨hl, hsh hU⟩
  · exact ⟨hl, hsh hU⟩

/-- The composite's homes in a `□` view: the composite level pushed on the composite homes. -/
theorem comp_home_box (θ₁ : Subst σ Δ₁) (θ₂ : Subst σ Δ₂) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hU : ModalSys.upOn = true) :
    (θ₁.box.comp θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂)).home hU =
      SubstStack.push (compO (some (⟨θ₁.ty, θ₁.wit⟩ : SubstLevel σ Δ₁)) (some ⟨θ₂.ty, θ₂.wit⟩))
        ((θ₁.comp θ₂ hθ₂ hc₂).home hU) := by
  rcases Δ₁ with ⟨_, _, _, _, _ | _⟩ <;> rcases Δ₂ with ⟨_, _, _, _, _ | _⟩ <;> rfl

theorem comp_home_dia (θ₁ : Subst σ Δ₁) (θ₂ : Subst σ Δ₂) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hU : ModalSys.upOn = true) (x a b : VarSymb)
    (hθ₂' : Ok (Δ₁.diaIn a) (θ₂.dia a b)) (hc₂' : Coh ι₂ (Δ₁.diaIn a) (θ₂.dia a b)) :
    ((θ₁.dia x a).comp (θ₂.dia a b) hθ₂' hc₂').home hU =
      SubstStack.push (compO (some (⟨θ₁.ty, θ₁.wit⟩ : SubstLevel σ Δ₁)) (some ⟨θ₂.ty, θ₂.wit⟩))
        ((θ₁.comp θ₂ hθ₂ hc₂).home hU) := by
  rcases Δ₁ with ⟨_, _, _, _, _ | _⟩ <;> rcases Δ₂ with ⟨_, _, _, _, _ | _⟩ <;> rfl

/-- ⭐**Homes agree in a `□` view** of agreeing substitutions, against the composite. -/
theorem simHomes_box_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂))
    (hsh : SimHomes Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) :
    SimHomes Γ.boxIn θ₃.box (θ₁.box.comp θ₂.box (ok_box hθ₂) (coh_box hθ₂ hc₂)) := fun hU => by
  change SimHomesC Γ (SubstStack.push (some ⟨θ₃.ty, θ₃.wit⟩) (θ₃.home hU)) _
  rw [comp_home_box θ₁ θ₂ hθ₂ hc₂ hU]
  exact simHomesC_pushL (simLv_comp hθ₂ hc₂ hs) hsh hU

theorem simHomes_dia_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂))
    (hsh : SimHomes Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) (x a b : VarSymb)
    (hθ₂' : Ok (Δ₁.diaIn a) (θ₂.dia a b)) (hc₂' : Coh ι₂ (Δ₁.diaIn a) (θ₂.dia a b)) :
    SimHomes (Γ.diaIn x) (θ₃.dia x b) ((θ₁.dia x a).comp (θ₂.dia a b) hθ₂' hc₂') := fun hU => by
  change SimHomesC Γ (SubstStack.push (some ⟨θ₃.ty, θ₃.wit⟩) (θ₃.home hU)) _
  rw [comp_home_dia θ₁ θ₂ hθ₂ hc₂ hU x a b hθ₂' hc₂']
  exact simHomesC_pushL (simLv_comp hθ₂ hc₂ hs) hsh hU

/-- ⭐**The composite's top home level** is the composite of the top levels. -/
theorem comp_topD (θ₁ : Subst σ Δ₁) (θ₂ : Subst σ Δ₂) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hU : ModalSys.upOn = true) :
    ((θ₁.comp θ₂ hθ₂ hc₂).home hU).topD = compO ((θ₁.home hU).topD) ((θ₂.home hU).topD) := by
  change (compStack Δ₁.home (θ₁.home hU) (θ₂.home hU)).topD = _
  generalize θ₁.home hU = st₁
  generalize θ₂.home hU = st₂
  rcases Δ₁ with ⟨_, _, _, _, _ | ⟨_, _, _, _, _ | _⟩⟩ <;>
    rcases Δ₂ with ⟨_, _, _, _, _ | ⟨_, _, _, _, _ | _⟩⟩ <;>
    first
      | rfl
      | exact (compO_none_right _).symm

/-- The composite's homes above the top are the composite of the homes above the tops. -/
theorem comp_restD (θ₁ : Subst σ Δ₁) (θ₂ : Subst σ Δ₂) (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂)
    (hU : ModalSys.upOn = true) (hh : Δ₁.home.isSome = true) :
    ((θ₁.comp θ₂ hθ₂ hc₂).home hU).restD =
      compStack Δ₁.homeD.home ((θ₁.home hU).restD) ((θ₂.home hU).restD) := by
  change (compStack Δ₁.home (θ₁.home hU) (θ₂.home hU)).restD = _
  generalize θ₁.home hU = st₁
  generalize θ₂.home hU = st₂
  rcases Δ₁ with ⟨_, _, _, _, _ | ⟨_, _, _, _, _ | _⟩⟩
  · cases hh
  all_goals rcases Δ₂ with ⟨_, _, _, _, _ | ⟨_, _, _, _, _ | _⟩⟩ <;> rfl

/-- ⭐**Homes agree one level out**, against the composite. -/
theorem simHomes_up_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hsh : SimHomes Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂))
    (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false) (hfr₁ : Δ₁.UpFresh)
    (hfr hfr₂ : Δ₂.UpFresh) (hh : Γ.home.isSome = true) (hh₁ : Δ₁.home.isSome = true)
    {l₁ : SubstLevel σ Δ₁.homeD} {l₂ l₃ lc : SubstLevel σ Δ₂.homeD}
    (hl₃ : (θ₃.home hU).topD = some l₃) (hlc : ((θ₁.comp θ₂ hθ₂ hc₂).home hU).topD = some lc)
    {ιu : VarSymb → VarSymb} (hok : Ok Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂))
    (hcoh : Coh ιu Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂)) :
    SimHomes Γ.up (θ₃.up Γ hU hF hfr l₃)
      ((θ₁.up Γ hU hF hfr₁ l₁).comp (θ₂.up Δ₁ hU hF hfr₂ l₂) hok hcoh) := by
  obtain ⟨-, hrest⟩ := hsh.top hU hh hl₃ hlc
  intro hU'
  have e := comp_restD θ₁ θ₂ hθ₂ hc₂ hU hh₁
  rcases Γ with ⟨_, _, _, _, _ | G⟩
  · cases hh
  rcases G with ⟨_, _, _, _, _ | G₀⟩
  · trivial
  · change SimHomesC G₀ ((θ₃.home hU).restD)
      (compStack Δ₁.homeD.home ((θ₁.home hU).restD) ((θ₂.home hU).restD))
    rw [← e]
    exact hrest

/-- ⭐**Agreeing with a composite one level out** (docs §12.67, 3g): if `θ₃` agrees with
    `θ₁ ∘ θ₂`, and its top home level with the composite top level, then `θ₃.up` agrees with
    `θ₁.up ∘ θ₂.up`.  Entry by entry, by the naturality equations (E1)-(E5). -/
theorem sim_up_comp {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂} (hθ₁ : Ok Γ θ₁) (hθ₂ : Ok Δ₁ θ₂)
    (hc₂ : Coh ι₂ Δ₁ θ₂) (hs : Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂)) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hT : ModalSys.T = false) (hfr₁ : Δ₁.UpFresh)
    (hfr hfr₂ : Δ₂.UpFresh) {l₁ : SubstLevel σ Δ₁.homeD} {l₂ l₃ lc : SubstLevel σ Δ₂.homeD}
    {ιa ιb ιc : VarSymb → VarSymb}
    (hl₁ : Ok Γ.homeD l₁.toSubstA) (hlc₁ : CohL ιa Γ.homeD l₁.toSubstA)
    (hl₂ : Ok Δ₁.homeD l₂.toSubstA) (hlc₂ : CohL ιb Δ₁.homeD l₂.toSubstA)
    (hl₃ : Ok Γ.homeD l₃.toSubstA) (hlc₃ : CohL ιc Γ.homeD l₃.toSubstA)
    (hcmp : compO (some l₁) (some l₂) = some lc)
    (hlT : SimT Γ.homeD l₃.toSubstA lc.toSubstA)
    (hlW : ModalSys.Opt = true → ∀ y X, Γ.homeD.wit y = some X → WitE.Sim X (l₃.wit y) (lc.wit y))
    {ιu : VarSymb → VarSymb} (hok : Ok Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂))
    (hcoh : Coh ιu Δ₁.up (θ₂.up Δ₁ hU hF hfr₂ l₂)) :
    Sim Γ.up (θ₃.up Γ hU hF hfr l₃)
      ((θ₁.up Γ hU hF hfr₁ l₁).comp (θ₂.up Δ₁ hU hF hfr₂ l₂) hok hcoh) := by
  have h : ∃ ι', Ok Δ₁.homeD l₂.toSubstA ∧ CohL ι' Δ₁.homeD l₂.toSubstA := ⟨ιb, hl₂, hlc₂⟩
  rw [compO_some l₁ l₂ h] at hcmp
  obtain rfl := (Option.some.inj hcmp).symm
  refine sim_of (fun v T hlp hv => ?_) (fun hO y X hy => ?_)
  · rcases Ctx.upFrom_cases (Γ := Γ) (H := Γ.homeD) hv with ⟨v', rfl, hv'⟩ | ⟨n, rfl, hn⟩
    · change SubE.Sim T ((θ₃.up Γ hU hF hfr l₃).ty v'.upShift)
        (((θ₁.up Γ hU hF hfr₁ l₁).ty v'.upShift).comp _ hok hcoh)
      rw [up_ty_shift, up_ty_shift,
        SubE.comp_upShiftE θ₂ hU hF hT hfr₂ l₂ hok hcoh h.choose_spec.1 (cohA h)]
      have hlp' := VarSymb.lastProj_of_upShift hlp
      have h₁ := hlT v' T ((Ctx.ref_nonproj _ hlp').trans hv')
      rw [at_nonproj _ hlp', at_nonproj _ hlp'] at h₁
      exact h₁.upShiftE _
    · change SubE.Sim T ((θ₃.up Γ hU hF hfr l₃).ty (.step n (.up .back 0)))
        (((θ₁.up Γ hU hF hfr₁ l₁).ty (.step n (.up .back 0))).comp _ hok hcoh)
      have hn' := (Ctx.backTy_ref hn).2
      rw [up_ty_back, up_ty_back, ← SubE.comp_backUp θ₂ hθ₂ hc₂ hU hF hT hfr₁ hfr₂ l₂ hok hcoh
        (okRef_at hθ₁ hn'), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hn']
      exact (hs n _ hn').backUp hU hF hfr
  · change (Γ.upFrom Γ.homeD).wit y = some X at hy
    rw [Ctx.upFrom_wit] at hy
    cases hb : y.backOf with
    | some x =>
        rw [hb] at hy
        obtain rfl := VarSymb.eq_of_backOf hb
        have hx := (Ctx.backWit_ref hy).2
        change WitE.Sim X ((θ₃.up Γ hU hF hfr l₃).wit (.step x (.up .back 0)))
          (((θ₁.up Γ hU hF hfr₁ l₁).wit (.step x (.up .back 0))).comp _ hok hcoh)
        rw [up_wit_backW, up_wit_backW, SubE.comp_toBackWit θ₂ hθ₂ hc₂ hU hF hT hfr₁ hfr₂ l₂ hok
          hcoh hO (okRef_at hθ₁ hx), ← at_comp hθ₁ θ₂ hθ₂ hc₂ hx]
        exact (hs x _ hx).toBackWit hU hF hfr
    | none =>
        rw [hb] at hy
        cases hu : y.upUnshift with
        | none => rw [hu] at hy; cases hy
        | some y₀ =>
            rw [hu, Option.bind_some] at hy
            obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
            change WitE.Sim X ((θ₃.up Γ hU hF hfr l₃).wit y₀.upShift)
              (((θ₁.up Γ hU hF hfr₁ l₁).wit y₀.upShift).comp _ hok hcoh)
            rw [up_wit_shift_of θ₃ Γ hU hF hfr l₃ hl₃ hlc₃ hO hy,
              up_wit_shift_of θ₁ Γ hU hF hfr₁ l₁ hl₁ hlc₁ hO hy,
              WitE.comp_upShiftW θ₂ hU hF hT hfr₂ l₂ hok hcoh h.choose_spec.1 (cohA h) hO
                (w := l₁.wit y₀) (hl₁.wit hO y₀ X hy)]
            exact (hlW hO y₀ X hy).upShiftW _

end Subst

end CompHomes

/-- ⭐**Substituting twice** is substituting once, by any coherent `θ₃` agreeing up to η with the
    composite entries. -/
theorem WFF.subst_comp {σ : Signature} : {ι₁ ι₂ ι₃ : VarSymb → VarSymb} → {Γ Δ₁ Δ₂ : Ctx} →
    {d d₁ d₂ : ℕ} → (θ₁ : Subst σ Δ₁) → (θ₂ θ₃ : Subst σ Δ₂) → (hθ₁ : Subst.Ok Γ θ₁) →
    (hc₁ : Subst.Coh ι₁ Γ θ₁) → (hθ₂ : Subst.Ok Δ₁ θ₂) → (hc₂ : Subst.Coh ι₂ Δ₁ θ₂) →
    (hθ₃ : Subst.Ok Γ θ₃) → (hc₃ : Subst.Coh ι₃ Γ θ₃) → (hΓ : Γ.SlotsFrom d) →
    (hΔ₁ : Δ₁.SlotsFrom d₁) → (hΔ₂ : Δ₂.SlotsFrom d₂) →
    Subst.Sim Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂) → (φ : WFF σ Γ d) →
    (_hsh : Subst.SimHomes Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂) := by up_triv) →
    WFF.subst ι₂ θ₂ hθ₂ hc₂ hΔ₁ hΔ₂ (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ hΔ₁ φ) =
      WFF.subst ι₃ θ₃ hθ₃ hc₃ hΓ hΔ₂ φ
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, _, hΔ₂, hs,
      .up hU hh φ, hsh => by
      by_cases hTF : ModalSys.T = false ∧ ModalSys.Four = false
      · have hnone : ((θ₁.comp θ₂ hθ₂ hc₂).home hU).topD = none →
            WFF.subst _ θ₃ hθ₃ hc₃ hΓ hΔ₂ (.up hU hh φ) = .bot := fun hlc => by
          cases hl₃ : (θ₃.home hU).topD with
          | none => exact WFF.subst_up_none _ _ _ _ _ hU hh φ hl₃
          | some l₃ => exact (Subst.SimHomes.absent hsh hU hh hl₃ hlc).elim
        cases hl₁ : (θ₁.home hU).topD with
        | none =>
            rw [WFF.subst_up_none _ _ _ _ _ hU hh φ hl₁, hnone (by rw [Subst.comp_topD, hl₁]; rfl)]
            rfl
        | some l₁ =>
            obtain ⟨⟨_, hlo₁, hlc₁⟩, -, hh₁⟩ := Subst.up_data hc₁ hU hh hl₁
            rw [WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl₁]
            cases hl₂ : (θ₂.home hU).topD with
            | none =>
                rw [WFF.subst_up_none _ _ _ _ _ hU hh₁ _ hl₂,
                  hnone (by rw [Subst.comp_topD, hl₁, hl₂]; rfl)]
            | some l₂ =>
                obtain ⟨⟨ιb, hlo₂, hlc₂⟩, -, -⟩ := Subst.up_data hc₂ hU hh₁ hl₂
                rw [WFF.subst_up_of _ _ _ _ _ hU hh₁ _ hTF.1 hTF.2 hl₂]
                have hcmp := Subst.compO_some l₁ l₂ ⟨ιb, hlo₂, hlc₂⟩
                have hlc := (Subst.comp_topD θ₁ θ₂ hθ₂ hc₂ hU).trans
                  ((congrArg₂ Subst.compO hl₁ hl₂).trans hcmp)
                cases hl₃ : (θ₃.home hU).topD with
                | none => exact (Subst.SimHomes.absent' hsh hU hh hl₃ hlc).elim
                | some l₃ =>
                    obtain ⟨⟨_, hlo₃, hlc₃⟩, -, -⟩ := Subst.up_data hc₃ hU hh hl₃
                    obtain ⟨⟨hlT, hlW⟩, -⟩ := Subst.SimHomes.top hsh hU hh hl₃ hlc
                    rw [WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl₃]
                    exact congrArg (WFF.up hU _) (WFF.subst_comp
                      (_hsh := Subst.simHomes_up_comp hθ₂ hc₂ hsh hU hTF.2 _ _ _ hh hh₁ hl₃ hlc
                        _ _) _ _ _ _ _ _ _ _ _ _ _ _
                      (Subst.sim_up_comp hθ₁ hθ₂ hc₂ hs hU hTF.2 hTF.1 _ _ _ hlo₁ hlc₁ hlo₂ hlc₂
                        hlo₃ hlc₃ hcmp hlT hlW _ _) φ)
      · rw [WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF, WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF]
        rfl
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, _, _, _, hs,
      .atom ρ, hsh =>
      congrArg WFF.atom (Rel.subst_comp θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs ρ)
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, _, _, _, hs,
      .eq t s, hsh =>
      congrArg₂ WFF.eq (Term.subst_comp θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
        (Term.subst_comp θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs s)
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top, hsh => rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot, hsh => rfl
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .and φ ψ, hsh =>
      congrArg₂ WFF.and
        (WFF.subst_comp (_hsh := hsh) θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hΓ hΔ₁ hΔ₂ hs φ)
        (WFF.subst_comp (_hsh := hsh) θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hΓ hΔ₁ hΔ₂ hs ψ)
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .or φ ψ, hsh =>
      congrArg₂ WFF.or
        (WFF.subst_comp (_hsh := hsh) θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hΓ hΔ₁ hΔ₂ hs φ)
        (WFF.subst_comp (_hsh := hsh) θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hΓ hΔ₁ hΔ₂ hs ψ)
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .imp φ ψ, hsh =>
      congrArg₂ WFF.imp
        (WFF.subst_comp (_hsh := hsh) θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hΓ hΔ₁ hΔ₂ hs φ)
        (WFF.subst_comp (_hsh := hsh) θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hΓ hΔ₁ hΔ₂ hs ψ)
  | _, _, _, _, _, _, d, d₁, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .all T φ, hsh =>
      congrArg (WFF.all T) (WFF.subst_comp (_hsh := hsh) (θ₁.under d d₁ T hΔ₁.root)
        (θ₂.under d₁ d₂ T hΔ₂.root) (θ₃.under d d₂ T hΔ₂.root) (Subst.ok_under hθ₁ T hΔ₁.root)
        (Subst.coh_under hθ₁ hc₁ hΓ T hΔ₁.root) (Subst.ok_under hθ₂ T hΔ₂.root)
        (Subst.coh_under hθ₂ hc₂ hΔ₁ T hΔ₂.root) (Subst.ok_under hθ₃ T hΔ₂.root)
        (Subst.coh_under hθ₃ hc₃ hΓ T hΔ₂.root) (hΓ.insert T) (hΔ₁.insert T) (hΔ₂.insert T)
        (Subst.sim_under_comp hθ₁ hθ₂ hc₂ hs hΔ₁ T hΔ₁.root hΔ₂.root) φ)
  | _, _, _, _, _, _, d, d₁, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .ex T φ, hsh =>
      congrArg (WFF.ex T) (WFF.subst_comp (_hsh := hsh) (θ₁.under d d₁ T hΔ₁.root)
        (θ₂.under d₁ d₂ T hΔ₂.root) (θ₃.under d d₂ T hΔ₂.root) (Subst.ok_under hθ₁ T hΔ₁.root)
        (Subst.coh_under hθ₁ hc₁ hΓ T hΔ₁.root) (Subst.ok_under hθ₂ T hΔ₂.root)
        (Subst.coh_under hθ₂ hc₂ hΔ₁ T hΔ₂.root) (Subst.ok_under hθ₃ T hΔ₂.root)
        (Subst.coh_under hθ₃ hc₃ hΓ T hΔ₂.root) (hΓ.insert T) (hΔ₁.insert T) (hΔ₂.insert T)
        (Subst.sim_under_comp hθ₁ hθ₂ hc₂ hs hΔ₁ T hΔ₁.root hΔ₂.root) φ)
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .box φ, hsh =>
      congrArg WFF.box (WFF.subst_comp (_hsh := Subst.simHomes_box_comp hθ₂ hc₂ hs hsh)
          θ₁.box θ₂.box θ₃.box (Subst.ok_box hθ₁)
        (Subst.coh_box hθ₁ hc₁) (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) (Subst.ok_box hθ₃)
        (Subst.coh_box hθ₃ hc₃) hΓ.boxIn hΔ₁.boxIn hΔ₂.boxIn
        (Subst.sim_box_comp hθ₁ hθ₂ hc₂ hs) φ)
  | ι₁, ι₂, ι₃, Γ, Δ₁, Δ₂, _, _, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂,
      hs, .dia x hx φ, hsh => by
      have hw₁ : (θ₁.at x).idxAlong [] = ι₁ x := hx.elim fun _ hX => hc₁ x _ hX [] (by up_free)
      have hx₁ : ∃ X, Δ₁.ref (ι₁ x) = some (.VTypeDia X) :=
        hx.elim fun _ hX => SubE.ref_witness (Subst.okRef_at hθ₁ hX) hw₁
      have hw₂ : (θ₂.at (ι₁ x)).idxAlong [] = ι₂ (ι₁ x) := hx₁.elim fun _ hX => hc₂ _ _ hX []
          (by up_free)
      have hι : ι₃ x = ι₂ (ι₁ x) := Subst.idx_comp hθ₁ hc₁ hθ₂ hc₂ hc₃ hs hx
      have hw₃ : (θ₃.at x).idxAlong [] = ι₂ (ι₁ x) :=
        (hx.elim fun _ hX => hc₃ x _ hX [] (by up_free)).trans hι
      have key : ∀ (y : VarSymb) (_hy : y = ι₂ (ι₁ x)) (P : ∃ Y, Δ₂.ref y = some (.VTypeDia Y))
          (p : Subst.Ok (Γ.diaIn x) (θ₃.dia x y)) (q : Subst.Coh ι₃ (Γ.diaIn x) (θ₃.dia x y))
          (hΔy : (Δ₂.diaIn y).SlotsFrom d₂),
          WFF.subst ι₂ θ₂ hθ₂ hc₂ hΔ₁ hΔ₂ (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ hΔ₁ (.dia x hx φ)) =
            .dia y P (WFF.subst ι₃ (θ₃.dia x y) p q (hΓ.diaIn x) hΔy φ) := by
        intro y hy P p q hΔy
        subst hy
        exact congrArg (WFF.dia (ι₂ (ι₁ x)) _) (WFF.subst_comp
          (_hsh := Subst.simHomes_dia_comp hθ₂ hc₂ hs hsh _ _ _ _ _) (θ₁.dia x (ι₁ x))
          (θ₂.dia (ι₁ x) (ι₂ (ι₁ x))) (θ₃.dia x (ι₂ (ι₁ x))) (Subst.ok_dia hθ₁ hx hw₁)
          (Subst.coh_dia hθ₁ hc₁ hx) (Subst.ok_dia hθ₂ hx₁ hw₂) (Subst.coh_dia hθ₂ hc₂ hx₁) p q
          (hΓ.diaIn x) (hΔ₁.diaIn (ι₁ x)) hΔy
          (Subst.sim_dia_comp hθ₁ hc₁ hθ₂ hc₂ hs hx hx₁ hw₂ hw₃) φ)
      exact key (ι₃ x) hι _ _ _ _
  | ι₁, ι₂, ι₃, Γ, Δ₁, Δ₂, _, _, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂,
      hs, .optx hO .arrow y hy φ, hsh => by
      obtain ⟨X, hX⟩ := hy
      have hsw := hs.wit hO y X hX
      change WitE.Sim X (θ₃.wit y) ((θ₁.wit y).comp θ₂ hθ₂ hc₂) at hsw
      by_cases hwt₁ : (θ₁.wit y).isWit = true
      · have hw₁ : (θ₁.wit y).idxAlong [] = ι₁ y := hc₁.wit hO y X hX [] (WitE.lands_nil hwt₁)
          (by up_free)
        obtain ⟨X₁, hx₁⟩ := WitE.wit_of (hθ₁.wit hO y X hX) hwt₁ hw₁
        obtain ⟨hkw, hkv⟩ := WitE.comp_kind θ₂ hθ₂ hc₂ hO hx₁ (hθ₁.wit hO y X hX) hwt₁ hw₁
        by_cases hwt₂ : (θ₂.wit (ι₁ y)).isWit = true
        · have hwt₃ : (θ₃.wit y).isWit = true := hsw.isWit.trans (hkw.trans hwt₂)
          have hw₂ : (θ₂.wit (ι₁ y)).idxAlong [] = ι₂ (ι₁ y) :=
            hc₂.wit hO _ X₁ hx₁ [] (WitE.lands_nil hwt₂) (by up_free)
          have hι : ι₃ y = ι₂ (ι₁ y) := Subst.idx_comp_wit hθ₁ hc₁ hθ₂ hc₂ hc₃ hs hO hX hwt₃
          have hw₃ : (θ₃.wit y).idxAlong [] = ι₂ (ι₁ y) :=
            (hc₃.wit hO y X hX [] (WitE.lands_nil hwt₃) (by up_free)).trans hι
          have key : ∀ (z : VarSymb) (_hz : z = ι₂ (ι₁ y)) (P : ∃ Z, Δ₂.wit z = some Z)
              (p : Subst.Ok (Γ.optIn y) (θ₃.optIn y z))
              (q : Subst.Coh ι₃ (Γ.optIn y) (θ₃.optIn y z)) (hΔz : (Δ₂.optIn z).SlotsFrom d₂),
              WFF.subst ι₂ θ₂ hθ₂ hc₂ hΔ₁ hΔ₂
                  (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ hΔ₁ (.optx hO .arrow y ⟨X, hX⟩ φ)) =
                .optx hO .arrow z P (WFF.subst ι₃ (θ₃.optIn y z) p q (hΓ.optIn y) hΔz φ) := by
            intro z hz P p q hΔz
            subst hz
            rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt₁,
              WFF.subst_optx_wit _ _ _ _ _ _ hO _ _ _ hwt₂]
            exact congrArg (WFF.optx hO .arrow (ι₂ (ι₁ y)) _) (WFF.subst_comp (_hsh := hsh)
              (θ₁.optIn y (ι₁ y)) (θ₂.optIn (ι₁ y) (ι₂ (ι₁ y))) (θ₃.optIn y (ι₂ (ι₁ y)))
              (Subst.ok_optIn hθ₁ hO hX hw₁ hwt₁) (Subst.coh_optIn hθ₁ hc₁ hO hX hwt₁)
              (Subst.ok_optIn hθ₂ hO hx₁ hw₂ hwt₂) (Subst.coh_optIn hθ₂ hc₂ hO hx₁ hwt₂) p q
              (hΓ.optIn y) (hΔ₁.optIn (ι₁ y)) hΔz
              (Subst.sim_optIn_comp hθ₁ hc₁ hθ₂ hc₂ hs hO hX hx₁ hwt₁ hwt₂ hw₃) φ)
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt₃]
          exact key (ι₃ y) hι _ _ _ _
        · have hwt₂₀ : (θ₂.wit (ι₁ y)).isWit = false := Bool.eq_false_iff.mpr hwt₂
          have hwt₃ : (θ₃.wit y).isWit = false := hsw.isWit.trans (hkw.trans hwt₂₀)
          rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt₁]
          by_cases hv₂ : (θ₂.wit (ι₁ y)).isVal = true
          · have hv₃ : (θ₃.wit y).isVal = true := hsw.isVal.trans (hkv.trans hv₂)
            rw [WFF.subst_optx_val _ _ _ _ _ _ hO _ _ _ hwt₂₀ hv₂,
              WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt₃ hv₃]
            exact WFF.subst_comp (_hsh := hsh) (θ₁.optIn y (ι₁ y)) (θ₂.optVal (ι₁ y)) (θ₃.optVal y)
              (Subst.ok_optIn hθ₁ hO hX hw₁ hwt₁) (Subst.coh_optIn hθ₁ hc₁ hO hX hwt₁)
              (Subst.ok_optVal hθ₂ hO hx₁ hv₂) (Subst.coh_optVal hθ₂ hc₂ hO hx₁ hv₂) _ _
              (hΓ.optIn y) (hΔ₁.optIn (ι₁ y)) hΔ₂
              (Subst.sim_optVal_comp₂ hθ₁ hc₁ hθ₂ hc₂ hs hO hX hx₁ hwt₁ hv₂) φ
          · have hv₂₀ : (θ₂.wit (ι₁ y)).isVal = false := Bool.eq_false_iff.mpr hv₂
            have hv₃ : (θ₃.wit y).isVal = false := hsw.isVal.trans (hkv.trans hv₂₀)
            rw [WFF.subst_optx_absent _ _ _ _ _ _ hO _ _ _ hwt₂₀ hv₂₀,
              WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt₃ hv₃]
      · have hwt₁₀ : (θ₁.wit y).isWit = false := Bool.eq_false_iff.mpr hwt₁
        by_cases hv₁ : (θ₁.wit y).isVal = true
        · obtain ⟨A, a, t, he⟩ := WitE.exists_val hv₁
          have hv₃ : (θ₃.wit y).isVal = true := hsw.isVal.trans (by rw [he]; rfl)
          have hwt₃ : (θ₃.wit y).isWit = false := hsw.isWit.trans (by rw [he]; rfl)
          rw [WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt₁₀ hv₁,
            WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt₃ hv₃]
          exact WFF.subst_comp (_hsh := hsh) (θ₁.optVal y) θ₂ (θ₃.optVal y)
            (Subst.ok_optVal hθ₁ hO hX hv₁) (Subst.coh_optVal hθ₁ hc₁ hO hX hv₁) hθ₂ hc₂ _ _
            (hΓ.optIn y) hΔ₁ hΔ₂ (Subst.sim_optVal_comp₁ hθ₂ hc₂ hs hO hX hv₁) φ
        · have hv₁₀ : (θ₁.wit y).isVal = false := Bool.eq_false_iff.mpr hv₁
          have he := WitE.absent_of (hθ₁.wit hO y X hX) hwt₁₀ hv₁₀
          have hwt₃ : (θ₃.wit y).isWit = false := hsw.isWit.trans (by rw [he]; rfl)
          have hv₃ : (θ₃.wit y).isVal = false := hsw.isVal.trans (by rw [he]; rfl)
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt₁₀ hv₁₀,
            WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt₃ hv₃]
          rfl
  | ι₁, ι₂, ι₃, Γ, Δ₁, Δ₂, _, _, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂,
      hs, .optx hO .ident y hy φ, hsh => by
      obtain ⟨X, hX⟩ := hy
      obtain ⟨hT, -, hr⟩ := Ctx.witT_spec hX
      have hw₁ : (θ₁.at y).idxAlong [] = ι₁ y := hc₁ y _ hr [] (by up_free)
      obtain ⟨X₁, hr₁⟩ := SubE.ref_witness (Subst.okRef_at hθ₁ hr) hw₁
      have hx₁ : Δ₁.witT (ι₁ y) = some X₁ := Ctx.witT_of hT hO hr₁
      have hw₂ : (θ₂.at (ι₁ y)).idxAlong [] = ι₂ (ι₁ y) := hc₂ _ _ hr₁ [] (by up_free)
      have hι : ι₃ y = ι₂ (ι₁ y) := Subst.idx_comp hθ₁ hc₁ hθ₂ hc₂ hc₃ hs.ty ⟨X, hr⟩
      have hw₃ : (θ₃.at y).idxAlong [] = ι₂ (ι₁ y) := (hc₃ y _ hr [] (by up_free)).trans hι
      have key : ∀ (z : VarSymb) (_hz : z = ι₂ (ι₁ y)) (P : ∃ Z, Δ₂.witT z = some Z)
          (p : Subst.Ok (Γ.optInT y) (θ₃.optInT y z))
          (q : Subst.Coh ι₃ (Γ.optInT y) (θ₃.optInT y z)) (hΔz : (Δ₂.optInT z).SlotsFrom d₂),
          WFF.subst ι₂ θ₂ hθ₂ hc₂ hΔ₁ hΔ₂
              (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ hΔ₁ (.optx hO .ident y ⟨X, hX⟩ φ)) =
            .optx hO .ident z P (WFF.subst ι₃ (θ₃.optInT y z) p q (hΓ.optInT y) hΔz φ) := by
        intro z hz P p q hΔz
        subst hz
        exact congrArg (WFF.optx hO .ident (ι₂ (ι₁ y)) _) (WFF.subst_comp (_hsh := hsh)
            (θ₁.optInT y (ι₁ y))
          (θ₂.optInT (ι₁ y) (ι₂ (ι₁ y))) (θ₃.optInT y (ι₂ (ι₁ y))) (Subst.ok_optInT hθ₁ hX hw₁)
          (Subst.coh_optInT hθ₁ hc₁ hX) (Subst.ok_optInT hθ₂ hx₁ hw₂)
          (Subst.coh_optInT hθ₂ hc₂ hx₁) p q (hΓ.optInT y) (hΔ₁.optInT (ι₁ y)) hΔz
          (Subst.sim_optInT_comp hθ₁ hc₁ hθ₂ hc₂ hs hX hx₁ hw₂ hw₃) φ)
      exact key (ι₃ y) hι _ _ _ _
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, _, _, _, hs,
      .here hT s t hO, hsh =>
      WFF.here_congr hT (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs s)
        (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
  | _, _, _, _, _, _, _, _, _, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, _, _, _, hs,
      .back hB L s t, hsh =>
      WFF.back_congr hB L (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs s)
        (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
  | _, _, _, _, _, _, d, d₁, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .retS hB S t Φ, hsh =>
      WFF.retS_congr hB S (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
        (WFF.subst_comp (_hsh := Subst.simHomes_box_comp hθ₂ hc₂ hs hsh)
            (θ₁.box.under d d₁ _ hΔ₁.boxIn.root) (θ₂.box.under d₁ d₂ _ hΔ₂.boxIn.root)
          (θ₃.box.under d d₂ _ hΔ₂.boxIn.root) (Subst.ok_under (Subst.ok_box hθ₁) _ hΔ₁.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ₁) (Subst.coh_box hθ₁ hc₁) hΓ.boxIn _ hΔ₁.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ₂) _ hΔ₂.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) hΔ₁.boxIn _ hΔ₂.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ₃) _ hΔ₂.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ₃) (Subst.coh_box hθ₃ hc₃) hΓ.boxIn _ hΔ₂.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ₁.boxIn.insert _) (hΔ₂.boxIn.insert _)
          (Subst.sim_under_comp (Subst.ok_box hθ₁) (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
            (Subst.sim_box_comp hθ₁ hθ₂ hc₂ hs) hΔ₁.boxIn _ hΔ₁.boxIn.root hΔ₂.boxIn.root) Φ)
  | ι₁, ι₂, ι₃, Γ, Δ₁, Δ₂, d, d₁, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂,
      hs, .retxS hB y hy S t Φ, hsh => by
      have hw₁ : (θ₁.at y).idxAlong [] = ι₁ y := hy.elim fun _ hY => hc₁ y _ hY [] (by up_free)
      have hy₁ : ∃ Y, Δ₁.ref (ι₁ y) = some (.VTypeDia Y) :=
        hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ₁ hY) hw₁
      have hw₂ : (θ₂.at (ι₁ y)).idxAlong [] = ι₂ (ι₁ y) := hy₁.elim fun _ hY => hc₂ _ _ hY []
          (by up_free)
      have hι : ι₃ y = ι₂ (ι₁ y) := Subst.idx_comp hθ₁ hc₁ hθ₂ hc₂ hc₃ hs hy
      have hw₃ : (θ₃.at y).idxAlong [] = ι₂ (ι₁ y) :=
        (hy.elim fun _ hY => hc₃ y _ hY [] (by up_free)).trans hι
      have hr₁ := (hΔ₁.diaIn (ι₁ y)).root
      have key : ∀ (z : VarSymb) (_hz : z = ι₂ (ι₁ y)) (P : ∃ Y, Δ₂.ref z = some (.VTypeDia Y))
          (hΔz : (Δ₂.diaIn z).SlotsFrom d₂)
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ₃.dia y z).under d d₂ _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι₃ d d₂) ((Γ.diaIn y).insert (.bnd d) S.ty)
            ((θ₃.dia y z).under d d₂ _ hΔz.root)),
          WFF.subst ι₂ θ₂ hθ₂ hc₂ hΔ₁ hΔ₂ (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ hΔ₁ (.retxS hB y hy S t Φ)) =
            .retxS hB z P S (Term.subst ι₃ θ₃ hθ₃ hc₃ t)
              (WFF.subst (VarSymb.shiftSlot ι₃ d d₂) ((θ₃.dia y z).under d d₂ _ hΔz.root) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.retxS_congr hB _ _ S
          (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
          (WFF.subst_comp (_hsh := Subst.simHomes_dia_comp hθ₂ hc₂ hs hsh y (ι₁ y) (ι₂ (ι₁ y))
              (Subst.ok_dia hθ₂ hy₁ hw₂) (Subst.coh_dia hθ₂ hc₂ hy₁))
            ((θ₁.dia y (ι₁ y)).under d d₁ _ hr₁)
            ((θ₂.dia (ι₁ y) (ι₂ (ι₁ y))).under d₁ d₂ _ hΔz.root) _
            (Subst.ok_under (Subst.ok_dia hθ₁ hy hw₁) _ hr₁)
            (Subst.coh_under (Subst.ok_dia hθ₁ hy hw₁) (Subst.coh_dia hθ₁ hc₁ hy) (hΓ.diaIn y) _
              hr₁)
            (Subst.ok_under (Subst.ok_dia hθ₂ hy₁ hw₂) _ hΔz.root)
            (Subst.coh_under (Subst.ok_dia hθ₂ hy₁ hw₂) (Subst.coh_dia hθ₂ hc₂ hy₁)
              (hΔ₁.diaIn (ι₁ y)) _ hΔz.root)
            p q ((hΓ.diaIn y).insert _) ((hΔ₁.diaIn (ι₁ y)).insert _) (hΔz.insert _)
            (Subst.sim_under_comp (Subst.ok_dia hθ₁ hy hw₁) (Subst.ok_dia hθ₂ hy₁ hw₂)
              (Subst.coh_dia hθ₂ hc₂ hy₁) (Subst.sim_dia_comp hθ₁ hc₁ hθ₂ hc₂ hs hy hy₁ hw₂ hw₃)
              (hΔ₁.diaIn (ι₁ y)) _ hr₁ hΔz.root) Φ)
      exact key (ι₃ y) hι _ (hΔ₂.diaIn _) _ _
  | _, _, _, _, _, _, d, d₁, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂, hs,
      .link hV hF t Φ, hsh =>
      WFF.link_congr hV hF (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
        (WFF.subst_comp (_hsh := Subst.simHomes_box_comp hθ₂ hc₂ hs hsh)
            (θ₁.box.under d d₁ _ hΔ₁.boxIn.root) (θ₂.box.under d₁ d₂ _ hΔ₂.boxIn.root)
          (θ₃.box.under d d₂ _ hΔ₂.boxIn.root) (Subst.ok_under (Subst.ok_box hθ₁) _ hΔ₁.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ₁) (Subst.coh_box hθ₁ hc₁) hΓ.boxIn _ hΔ₁.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ₂) _ hΔ₂.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂) hΔ₁.boxIn _ hΔ₂.boxIn.root)
          (Subst.ok_under (Subst.ok_box hθ₃) _ hΔ₂.boxIn.root)
          (Subst.coh_under (Subst.ok_box hθ₃) (Subst.coh_box hθ₃ hc₃) hΓ.boxIn _ hΔ₂.boxIn.root)
          (hΓ.boxIn.insert _) (hΔ₁.boxIn.insert _) (hΔ₂.boxIn.insert _)
          (Subst.sim_under_comp (Subst.ok_box hθ₁) (Subst.ok_box hθ₂) (Subst.coh_box hθ₂ hc₂)
            (Subst.sim_box_comp hθ₁ hθ₂ hc₂ hs) hΔ₁.boxIn _ hΔ₁.boxIn.root hΔ₂.boxIn.root) Φ)
  | ι₁, ι₂, ι₃, Γ, Δ₁, Δ₂, d, d₁, d₂, θ₁, θ₂, θ₃, hθ₁, hc₁, hθ₂, hc₂, hθ₃, hc₃, hΓ, hΔ₁, hΔ₂,
      hs, .linkx hV hF y hy (D := D) t Φ, hsh => by
      have hw₁ : (θ₁.at y).idxAlong [] = ι₁ y := hy.elim fun _ hY => hc₁ y _ hY [] (by up_free)
      have hy₁ : ∃ Y, Δ₁.ref (ι₁ y) = some (.VTypeDia Y) :=
        hy.elim fun _ hY => SubE.ref_witness (Subst.okRef_at hθ₁ hY) hw₁
      have hw₂ : (θ₂.at (ι₁ y)).idxAlong [] = ι₂ (ι₁ y) := hy₁.elim fun _ hY => hc₂ _ _ hY []
          (by up_free)
      have hι : ι₃ y = ι₂ (ι₁ y) := Subst.idx_comp hθ₁ hc₁ hθ₂ hc₂ hc₃ hs hy
      have hw₃ : (θ₃.at y).idxAlong [] = ι₂ (ι₁ y) :=
        (hy.elim fun _ hY => hc₃ y _ hY [] (by up_free)).trans hι
      have hr₁ := (hΔ₁.diaIn (ι₁ y)).root
      have key : ∀ (z : VarSymb) (_hz : z = ι₂ (ι₁ y)) (P : ∃ Y, Δ₂.ref z = some (.VTypeDia Y))
          (hΔz : (Δ₂.diaIn z).SlotsFrom d₂)
          (p : Subst.Ok ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ₃.dia y z).under d d₂ _ hΔz.root))
          (q : Subst.Coh (VarSymb.shiftSlot ι₃ d d₂) ((Γ.diaIn y).insert (.bnd d) D.ty)
            ((θ₃.dia y z).under d d₂ _ hΔz.root)),
          WFF.subst ι₂ θ₂ hθ₂ hc₂ hΔ₁ hΔ₂ (WFF.subst ι₁ θ₁ hθ₁ hc₁ hΓ hΔ₁ (.linkx hV hF y hy t Φ)) =
            .linkx hV hF z P (Term.subst ι₃ θ₃ hθ₃ hc₃ t)
              (WFF.subst (VarSymb.shiftSlot ι₃ d d₂) ((θ₃.dia y z).under d d₂ _ hΔz.root) p q
                ((hΓ.diaIn y).insert _) (hΔz.insert _) Φ) := by
        intro z hz P hΔz p q
        subst hz
        exact WFF.linkx_congr hV hF _ _
          (Term.subst_comp_sig θ₁ θ₂ θ₃ hθ₁ hc₁ hθ₂ hc₂ hθ₃ hc₃ hs t)
          (WFF.subst_comp (_hsh := Subst.simHomes_dia_comp hθ₂ hc₂ hs hsh y (ι₁ y) (ι₂ (ι₁ y))
              (Subst.ok_dia hθ₂ hy₁ hw₂) (Subst.coh_dia hθ₂ hc₂ hy₁))
            ((θ₁.dia y (ι₁ y)).under d d₁ _ hr₁)
            ((θ₂.dia (ι₁ y) (ι₂ (ι₁ y))).under d₁ d₂ _ hΔz.root) _
            (Subst.ok_under (Subst.ok_dia hθ₁ hy hw₁) _ hr₁)
            (Subst.coh_under (Subst.ok_dia hθ₁ hy hw₁) (Subst.coh_dia hθ₁ hc₁ hy) (hΓ.diaIn y) _
              hr₁)
            (Subst.ok_under (Subst.ok_dia hθ₂ hy₁ hw₂) _ hΔz.root)
            (Subst.coh_under (Subst.ok_dia hθ₂ hy₁ hw₂) (Subst.coh_dia hθ₂ hc₂ hy₁)
              (hΔ₁.diaIn (ι₁ y)) _ hΔz.root)
            p q ((hΓ.diaIn y).insert _) ((hΔ₁.diaIn (ι₁ y)).insert _) (hΔz.insert _)
            (Subst.sim_under_comp (Subst.ok_dia hθ₁ hy hw₁) (Subst.ok_dia hθ₂ hy₁ hw₂)
              (Subst.coh_dia hθ₂ hc₂ hy₁) (Subst.sim_dia_comp hθ₁ hc₁ hθ₂ hc₂ hs hy hy₁ hw₂ hw₃)
              (hΔ₁.diaIn (ι₁ y)) _ hr₁ hΔz.root) Φ)
      exact key (ι₃ y) hι _ (hΔ₂.diaIn _) _ _

end V12M
