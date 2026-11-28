import QML.QML_v12m_SubstTwice

/-!
# QML v12m — the identity substitution

Substituting every address for itself changes nothing.  The proof is the usual one: the identity
substitution is preserved, up to `Subst.Sim`, by the three transformations (`Subst.box`,
`Subst.dia`, `Subst.under`), so `Subst.subst_congr` reduces each recursive call to the identity
again.

The `□` case is where the two differ on invisible addresses: `(idS).box (u.box)` is
`.ren u.inner`, which is `u.keep.here` under `keepOnly`.  There `u.box` is not visible, so `Sim`
does not see it.

This is what the round trip of a `◇` view abstraction needs (`QML_v12m_DiaAbs`).
-/

namespace V12M

theorem Ann.mapIdx_id : ∀ {T : VarType} (a : Ann T), a.mapIdx id = a
  | _, .var => rfl
  | _, .one => rfl
  | _, .prod a b => by
      change Ann.prod (a.mapIdx id) (b.mapIdx id) = _
      rw [Ann.mapIdx_id a, Ann.mapIdx_id b]
  | _, .box a => by
      change Ann.box (a.mapIdx id) = _
      rw [Ann.mapIdx_id a]
  | _, .dia i a => by
      change Ann.dia (id i) (a.mapIdx id) = _
      rw [Ann.mapIdx_id a]
      rfl

variable [ModalSys]

namespace Subst

variable {σ : Signature} {Δ : Ctx}

/-- The substitution that leaves every address alone. -/
def idS (σ : Signature) (Δ : Ctx) : Subst σ Δ where
  ty v := .ren v
  wit y := .ren y
  home _ := SubstStack.id σ Δ.home

instance noOptVal_idS : (idS σ Δ).NoOptVal := ⟨fun _ => Or.inl rfl⟩

theorem at_idS : ∀ v : VarSymb, (idS σ Δ).at v = .ren v
  | .root _ => rfl
  | .step v s => by
      change (if s.isStruct then ((idS σ Δ).at v).proj s else SubE.ren (.step v s)) = _
      split_ifs with hs
      · rw [at_idS v]
        rfl
      · rfl

theorem ok_idS : Ok Δ (idS σ Δ) :=
  ⟨fun _ _ hlp hv => (Ctx.ref_nonproj Δ hlp).trans hv, fun _ _ _ hy => hy⟩

/-- The identity's opened clause: a witness's content goes to itself. -/
theorem idS_opened {Γ : Ctx} : ModalSys.Opt = true → ∀ y X z, Γ.wit y = some X →
    Γ (.step y .dia) = some X → ((idS σ Δ).wit y).idxAlong [] = z →
    ((idS σ Δ) (.step y .dia)).mono (Ctx.le_optIn Δ z) = ((idS σ Δ).wit y).optBody z := by
  intro _ y _ z _ _ hz
  have hz' : y = z := hz
  subst hz'
  rfl

/-- The identity's witnesses go to themselves, so an opened one to an opened one. -/
theorem idS_openedTo {Γ : Ctx} (hle : Γ.Le Δ) : ModalSys.Opt = true → ∀ y X z, Γ.wit y = some X →
    Γ (.step y .dia) = some X → ((idS σ Δ).wit y).idxAlong [] = z →
    ((idS σ Δ).wit y).isWit = true → ∃ Z, Δ.wit z = some Z ∧ Δ (.step z .dia) = some Z := by
  intro _ y X z hy hyd hz _
  have hz' : y = z := hz
  subst hz'
  exact ⟨X, hle.wit y X hy, hle.ty _ _ hyd⟩

/-- The identity's identity contents are read through themselves. -/
theorem idS_openedT {Γ : Ctx} : ∀ y X z, Γ.witT y = some X → Γ (.step y .at) = some X →
    ((idS σ Δ).at y).idxAlong [] = z →
      ((idS σ Δ) (.step y .at)).mono (Ctx.le_optInT Δ z) = ((idS σ Δ).at y).atBody z := by
  intro y _ z _ _ hz
  rw [at_idS] at hz ⊢
  have hz' : y = z := hz
  subst hz'
  rfl

theorem idS_openedToT {Γ : Ctx} (hle : Γ.Le Δ) : ∀ y X z, Γ.witT y = some X →
    Γ (.step y .at) = some X → ((idS σ Δ).at y).idxAlong [] = z →
    ∃ Z, Δ.witT z = some Z ∧ Δ (.step z .at) = some Z := by
  intro y X z hy hyd hz
  rw [at_idS] at hz
  have hz' : y = z := hz
  subst hz'
  exact ⟨X, hle.witT hy, hle.ty _ _ hyd⟩

theorem coh_idS : Coh id Δ (idS σ Δ) :=
  coh_of ok_idS (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) idS_opened
    (idS_openedTo (Ctx.Le.refl Δ)) idS_openedT (idS_openedToT (Ctx.Le.refl Δ))
    (homesFit_id rfl fun _ => HEq.rfl)

/-- The identity entering `□` has the identity's homes there. -/
theorem box_idS_home (hU : ModalSys.upOn = true) :
    ((idS σ Δ).box).home hU = (idS σ Δ.boxIn).home hU := by
  rcases Δ with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem dia_idS_home (x : VarSymb) (hU : ModalSys.upOn = true) :
    ((idS σ Δ).dia x x).home hU = (idS σ (Δ.diaIn x)).home hU := by
  rcases Δ with ⟨_, _, _, _, _ | _, _⟩ <;> rfl

theorem sim_box_idS : Sim Δ.boxIn (idS σ Δ).box (idS σ Δ.boxIn) := by
  refine sim_of ?_ fun _ y X _ => by
    change WitE.Sim X ((idS σ Δ).at y).toWit (.ren y)
    rw [at_idS]
    exact .refl _
  intro v T _ hv
  match v with
  | .step u .box =>
      obtain ⟨hk, _⟩ := Ctx.boxIn_box hv
      change SubE.Sim T (((idS σ Δ).at u).unbox) (.ren (.step u .box))
      rw [at_idS]
      change SubE.Sim T (.ren u.inner) _
      rw [VarSymb.inner_box hk]
      exact .refl _
  | .step u .keep =>
      change SubE.Sim T (((idS σ Δ).at u).keepE) (.ren (.step u .keep))
      rw [at_idS]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .dia => cases hv
  | .step _ .here => cases hv

theorem sim_dia_idS (x : VarSymb) :
    Sim (Δ.diaIn x) ((idS σ Δ).dia x x) (idS σ (Δ.diaIn x)) := by
  refine sim_of ?_ fun _ y X _ => by
    change WitE.Sim X (((idS σ Δ).at y).toWit.mono (Ctx.le_boxIn_diaIn Δ x)) (.ren y)
    rw [at_idS]
    exact .refl _
  intro v T _ hv
  match v with
  | .step u .dia =>
      change SubE.Sim T (if u = x then ((idS σ Δ).at x).diaBody x else .hide)
        (.ren (.step u .dia))
      obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
      rw [if_pos rfl, at_idS]
      exact .refl _
  | .step u .at =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hv
      change SubE.Sim T (if h : ModalSys.keepOpt = true ∧ VarSymb.step x .keep = .step x .keep
        then ((idS σ Δ).at x).keptAt h.1 x else .hide) (.ren (.step (.step x .keep) .at))
      rw [dif_pos ⟨hk, rfl⟩, at_idS]
      exact .refl _
  | .step u .box =>
      obtain ⟨hk, _⟩ := Ctx.boxIn_box (Γ := Δ) hv
      change SubE.Sim T ((((idS σ Δ).at u).unbox).mono (Ctx.le_boxIn_diaIn Δ x))
        (.ren (.step u .box))
      rw [at_idS]
      change SubE.Sim T (SubE.mono _ (SubE.ren u.inner)) _
      rw [VarSymb.inner_box hk]
      exact .refl _
  | .step u .keep =>
      change SubE.Sim T ((((idS σ Δ).at u).keepE).mono (Ctx.le_boxIn_diaIn Δ x))
        (.ren (.step u .keep))
      rw [at_idS]
      exact .refl _
  | .root _ => cases hv
  | .step _ .fst => cases hv
  | .step _ .snd => cases hv
  | .step _ .here => cases hv

theorem ok_idS_le {Γ : Ctx} (hle : Γ.Le Δ) : Ok Γ (idS σ Δ) :=
  ⟨fun v T hlp hv => (Ctx.ref_nonproj Δ hlp).trans (hle v T hv), fun _ y X hy => hle.wit y X hy⟩

theorem coh_idS_le {Γ : Ctx} (hle : Γ.Le Δ) : Coh id Γ (idS σ Δ) :=
  coh_of (ok_idS_le hle) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
    idS_opened
    (idS_openedTo hle) idS_openedT (idS_openedToT hle) (homesFit_of_le hle fun _ => HEq.rfl)

theorem Sim.restrict {Γ Δ Δ' : Ctx} {θ θ' : Subst σ Δ'} (h : Sim Δ θ θ')
    (hle : Γ.Le Δ) : Sim Γ θ θ' :=
  { ty := fun v T hv => h v T (hle.ref hv), wit := fun hO y X hy => h.wit hO y X (hle.wit y X hy) }

theorem sim_under_idS (d : ℕ) (T : VarType) (h : Δ (.root (.bnd d)) = none) :
    Sim (Δ.insert (.bnd d) T) ((idS σ Δ).under d d T h) (idS σ (Δ.insert (.bnd d) T)) := by
  refine sim_of ?_ fun _ _ _ _ => .refl _
  intro v U _ _
  change SubE.Sim U (if v = .root (.bnd d) then .ren (.root (.bnd d))
    else SubE.mono (Ctx.le_insert h T) (.ren v)) (.ren v)
  split_ifs with hv
  · subst hv
    exact .refl _
  · exact .refl _

theorem sim_optIn_idS (y : VarSymb) :
    Sim (Δ.optIn y) ((idS σ Δ).optIn y y) (idS σ (Δ.optIn y)) := by
  refine sim_of ?_ fun _ _ _ _ => .refl _
  intro v U _ _
  change SubE.Sim U (if v = .step y .dia then (WitE.ren y : WitE σ Δ).optBody y
    else SubE.mono (Ctx.le_optIn Δ y) (.ren v)) (.ren v)
  split_ifs with hv
  · subst hv
    exact .refl _
  · exact .refl _

theorem sim_optInT_idS (y : VarSymb) :
    Sim (Δ.optInT y) ((idS σ Δ).optInT y y) (idS σ (Δ.optInT y)) := by
  refine sim_of ?_ fun _ _ _ _ => .refl _
  intro v U _ _
  change SubE.Sim U (if v = .step y .at then ((idS σ Δ).at y).atBody y
    else SubE.mono (Ctx.le_optInT Δ y) (.ren v)) (.ren v)
  split_ifs with hv
  · subst hv
    rw [at_idS]
    exact .refl _
  · exact .refl _

end Subst

/-! ## Substituting by the identity -/

mutual
  theorem Func.subst_id {σ : Signature} {Δ : Ctx} (hθ : Subst.Ok Δ (Subst.idS σ Δ))
      (hc : Subst.Coh id Δ (Subst.idS σ Δ)) :
      ∀ {n : ℕ} (f : Func σ Δ n), Func.subst id (Subst.idS σ Δ) hθ hc f = f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.subst id _ hθ hc g) (Term.subst id _ hθ hc t) = _
        rw [Func.subst_id hθ hc g, Term.subst_id_var hθ hc t]
    termination_by _ f => sizeOf f
    -- Spelled out: the default `decreasing_tactic` goes through Mathlib's ordered-monoid lemmas,
    -- which use `Classical.choice`.
    decreasing_by all_goals (rw [Func.eval.sizeOf_spec]; omega)

  theorem Term.subst_id_var {σ : Signature} {Δ : Ctx} (hθ : Subst.Ok Δ (Subst.idS σ Δ))
      (hc : Subst.Coh id Δ (Subst.idS σ Δ)) (t : Term σ Δ .Var .var) :
      Term.subst id (Subst.idS σ Δ) hθ hc t = t := by
    match t with
    | .var v hv =>
        change ((Subst.idS σ Δ).at v).toVar _ = _
        have e : (Subst.idS σ Δ).at v = .ren v := Subst.at_idS v
        simp only [e]
        rfl
    | .func f =>
        change Term.func (Func.subst id _ hθ hc f) = _
        rw [Func.subst_id hθ hc f]
    termination_by sizeOf t
    decreasing_by rw [Term.func.sizeOf_spec]; omega
end

theorem Rel.subst_id {σ : Signature} {Δ : Ctx} (hθ : Subst.Ok Δ (Subst.idS σ Δ))
    (hc : Subst.Coh id Δ (Subst.idS σ Δ)) :
    ∀ {n : ℕ} (ρ : Rel σ Δ n), Rel.subst id (Subst.idS σ Δ) hθ hc ρ = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.subst id _ hθ hc ρ) (Term.subst id _ hθ hc t) = _
      rw [Rel.subst_id hθ hc ρ, Term.subst_id_var hθ hc t]

/-! ## Substituting by the identity into a larger context -/

mutual
  theorem Func.subst_idS_mono {σ : Signature} {Γ Δ : Ctx} (hle : Γ.Le Δ)
      (hθ : Subst.Ok Γ (Subst.idS σ Δ)) (hc : Subst.Coh id Γ (Subst.idS σ Δ)) :
      ∀ {n : ℕ} (f : Func σ Γ n), Func.subst id (Subst.idS σ Δ) hθ hc f = Func.mono hle f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.subst id _ hθ hc g) (Term.subst id _ hθ hc t) = _
        rw [Func.subst_idS_mono hle hθ hc g, Term.subst_idS_mono_var hle hθ hc t]
        rfl
    termination_by _ f => sizeOf f
    -- Spelled out: the default `decreasing_tactic` goes through Mathlib's ordered-monoid lemmas,
    -- which use `Classical.choice`.
    decreasing_by all_goals (rw [Func.eval.sizeOf_spec]; omega)

  theorem Term.subst_idS_mono_var {σ : Signature} {Γ Δ : Ctx} (hle : Γ.Le Δ)
      (hθ : Subst.Ok Γ (Subst.idS σ Δ)) (hc : Subst.Coh id Γ (Subst.idS σ Δ))
      (t : Term σ Γ .Var .var) :
      Term.subst id (Subst.idS σ Δ) hθ hc t = Term.mono hle t := by
    match t with
    | .var v hv =>
        change ((Subst.idS σ Δ).at v).toVar _ = _
        have e : (Subst.idS σ Δ).at v = .ren v := Subst.at_idS v
        simp only [e]
        rfl
    | .func f =>
        change Term.func (Func.subst id _ hθ hc f) = _
        rw [Func.subst_idS_mono hle hθ hc f]
        rfl
    termination_by sizeOf t
    decreasing_by rw [Term.func.sizeOf_spec]; omega
end

/-- ⭐Substituting every address for itself into a larger context is weakening. -/
theorem Term.subst_idS_mono {σ : Signature} : {Γ Δ : Ctx} → (hle : Γ.Le Δ) →
    (hθ : Subst.Ok Γ (Subst.idS σ Δ)) → (hc : Subst.Coh id Γ (Subst.idS σ Δ)) →
    {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
    (⟨_, Term.subst id (Subst.idS σ Δ) hθ hc t⟩ : Σ b, Term σ Δ T b) = ⟨a, Term.mono hle t⟩
  | _, _, hle, hθ, hc, _, _, .var v hv =>
      congrArg (Sigma.mk _) (Term.subst_idS_mono_var hle hθ hc (.var v hv))
  | _, _, hle, hθ, hc, _, _, .func f =>
      congrArg (Sigma.mk _) (Term.subst_idS_mono_var hle hθ hc (.func f))
  | _, _, _, _, _, _, _, .unit => rfl
  | _, _, hle, hθ, hc, _, _, .pair s t => by
      have hs := Term.subst_idS_mono hle hθ hc s
      have ht := Term.subst_idS_mono hle hθ hc t
      exact sig_pair hs ht
  | _, Δ, hle, hθ, hc, _, _, .boxtm b => by
      change (⟨_, Term.boxtm (Term.subst id (Subst.idS σ Δ).box _ _ b)⟩ :
        Σ c, Term σ Δ (.VTypeBox _) c) = _
      exact sig_boxtm ((Term.subst_congr (Subst.idS σ Δ).box (Subst.idS σ Δ.boxIn) _
        (Subst.ok_idS_le hle.boxIn) _ (Subst.coh_idS_le hle.boxIn)
        (Subst.sim_box_idS.restrict hle.boxIn).ty b).trans
        (Term.subst_idS_mono hle.boxIn (Subst.ok_idS_le hle.boxIn)
          (Subst.coh_idS_le hle.boxIn) b))
  | _, Δ, hle, hθ, hc, _, _, .diatm x hx b => by
      change (⟨_, Term.diatm x _ (Term.subst id ((Subst.idS σ Δ).dia x x) _ _ b)⟩ :
        Σ c, Term σ Δ (.VTypeDia _) c) = _
      exact sig_diatm ((Term.subst_congr ((Subst.idS σ Δ).dia x x) (Subst.idS σ (Δ.diaIn x)) _
        (Subst.ok_idS_le (hle.diaIn x)) _ (Subst.coh_idS_le (hle.diaIn x))
        ((Subst.sim_dia_idS x).restrict (hle.diaIn x)).ty b).trans
        (Term.subst_idS_mono (hle.diaIn x) (Subst.ok_idS_le (hle.diaIn x))
          (Subst.coh_idS_le (hle.diaIn x)) b))
  termination_by structural _ _ _ _ _ _ _ t => t

/-- ⭐Substituting every address for itself changes nothing. -/
theorem WFF.subst_id {σ : Signature} : {Δ : Ctx} → {d : ℕ} → (hθ : Subst.Ok Δ (Subst.idS σ Δ)) →
    (hc : Subst.Coh id Δ (Subst.idS σ Δ)) → (hΔ : Δ.SlotsFrom d) → (φ : WFF σ Δ d) →
    (_hTF : ∀ _ : ModalSys.upOn = true, ModalSys.T = false ∧ ModalSys.Four = false := by
      tf_off) →
    WFF.subst id (Subst.idS σ Δ) hθ hc hΔ hΔ φ = φ
  | _, _, hθ, hc, _, .atom ρ, hTF => congrArg WFF.atom (Rel.subst_id hθ hc ρ)
  | _, _, hθ, hc, _, .eq t s, hTF =>
      congrArg₂ WFF.eq (Term.subst_id_var hθ hc t) (Term.subst_id_var hθ hc s)
  | _, _, _, _, _, .top, hTF => rfl
  | _, _, _, _, _, .bot, hTF => rfl
  | _, _, hθ, hc, hΔ, .and φ ψ, hTF =>
      congrArg₂ WFF.and (WFF.subst_id (_hTF := hTF) hθ hc hΔ φ)
        (WFF.subst_id (_hTF := hTF) hθ hc hΔ ψ)
  | _, _, hθ, hc, hΔ, .or φ ψ, hTF =>
      congrArg₂ WFF.or (WFF.subst_id (_hTF := hTF) hθ hc hΔ φ)
        (WFF.subst_id (_hTF := hTF) hθ hc hΔ ψ)
  | _, _, hθ, hc, hΔ, .imp φ ψ, hTF =>
      congrArg₂ WFF.imp (WFF.subst_id (_hTF := hTF) hθ hc hΔ φ)
        (WFF.subst_id (_hTF := hTF) hθ hc hΔ ψ)
  | Δ, d, _, _, hΔ, .all T φ, hTF => by
      refine congrArg (WFF.all T) ?_
      refine (WFF.subst_congr _ (Subst.idS σ (Δ.insert (.bnd d) T)) _ Subst.ok_idS _
        Subst.coh_idS (hΔ.insert T) (hΔ.insert T)
        (Subst.sim_under_idS d T hΔ.root) φ).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS (hΔ.insert T) φ
  | Δ, d, _, _, hΔ, .ex T φ, hTF => by
      refine congrArg (WFF.ex T) ?_
      refine (WFF.subst_congr _ (Subst.idS σ (Δ.insert (.bnd d) T)) _ Subst.ok_idS _
        Subst.coh_idS (hΔ.insert T) (hΔ.insert T)
        (Subst.sim_under_idS d T hΔ.root) φ).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS (hΔ.insert T) φ
  | Δ, _, _, _, hΔ, .box φ, hTF => by
      refine congrArg WFF.box ?_
      refine (WFF.subst_congr _ (Subst.idS σ Δ.boxIn) _ Subst.ok_idS _ Subst.coh_idS hΔ.boxIn
        hΔ.boxIn Subst.sim_box_idS φ (Subst.SimHomes.of_eq Subst.box_idS_home)).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS hΔ.boxIn φ
  | Δ, _, _, _, hΔ, .dia x _ φ, hTF => by
      refine congrArg (WFF.dia x _) ?_
      refine (WFF.subst_congr _ (Subst.idS σ (Δ.diaIn x)) _ Subst.ok_idS _ Subst.coh_idS
        (hΔ.diaIn x) (hΔ.diaIn x) (Subst.sim_dia_idS x) _
        (Subst.SimHomes.of_eq (Subst.dia_idS_home x))).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS (hΔ.diaIn x) _
  | Δ, _, _, _, hΔ, .optx hO .arrow y _ φ, hTF => by
      refine congrArg (WFF.optx hO .arrow y _) ?_
      refine (WFF.subst_congr _ (Subst.idS σ (Δ.optIn y)) _ Subst.ok_idS _ Subst.coh_idS
        (hΔ.optIn y) (hΔ.optIn y) (Subst.sim_optIn_idS y) _).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS (hΔ.optIn y) _
  | Δ, _, _, _, hΔ, .up hU hh φ, hTF => by
      have hl : ((Subst.idS σ Δ).home hU).topD = some (SubstLevel.id σ Δ.homeD) := by
        rcases Δ with ⟨_, _, _, _, _ | H, _⟩
        · cases hh
        · rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rfl
      have hlo : Subst.Ok Δ.homeD (SubstLevel.id σ Δ.homeD).toSubstA :=
        ⟨Subst.ok_idS.1, Subst.ok_idS.2⟩
      have hlc : Subst.CohL id Δ.homeD (SubstLevel.id σ Δ.homeD).toSubstA :=
        Subst.CohL.congr (θ := Subst.idS σ Δ.homeD) rfl rfl Subst.coh_idS.toCohL
      rw [WFF.subst_up_of _ _ _ _ _ hU hh φ (hTF hU).1 (hTF hU).2 hl]
      refine congrArg (WFF.up hU _) ?_
      refine (WFF.subst_congr _ (Subst.idS σ Δ.up) _ Subst.ok_idS _ Subst.coh_idS _ _
        (Subst.sim_of (fun v T _ hv => ?_) (fun hO y X hy => ?_)) φ
        (Subst.SimHomes.of_eq fun _ => ?_)).trans
        (WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS _ φ)
      · rcases Ctx.upFrom_cases (Γ := Δ) (H := Δ.homeD) hv with ⟨v', rfl, -⟩ | ⟨n, rfl, -⟩
        · rw [Subst.up_ty_shift]
          exact .refl _
        · rw [Subst.up_ty_back, Subst.at_idS]
          exact .refl _
      · change (Δ.upFrom Δ.homeD).wit y = some X at hy
        rw [Ctx.upFrom_wit] at hy
        cases hb : y.backOf with
        | some x =>
            obtain rfl := VarSymb.eq_of_backOf hb
            rw [Subst.up_wit_backW, Subst.at_idS]
            exact .refl _
        | none =>
            rw [hb] at hy
            cases hu : y.upUnshift with
            | none => rw [hu] at hy; cases hy
            | some y₀ =>
                rw [hu, Option.bind_some] at hy
                obtain rfl := VarSymb.eq_upShift_of_upUnshift hu
                rw [Subst.up_wit_shift_of _ Δ hU (hTF hU).2 _ _ hlo hlc hO hy]
                exact .refl _
      · rcases Δ with ⟨_, _, _, _, _ | H, _⟩
        · cases hh
        · rcases H with ⟨_, _, _, _, _ | _, _⟩ <;> rfl
  | Δ, _, _, _, hΔ, .optx hO .ident y _ φ, hTF => by
      refine congrArg (WFF.optx hO .ident y _) ?_
      refine (WFF.subst_congr _ (Subst.idS σ (Δ.optInT y)) _ Subst.ok_idS _ Subst.coh_idS
        (hΔ.optInT y) (hΔ.optInT y) (Subst.sim_optInT_idS y) _).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS (hΔ.optInT y) _
  | Δ, _, hθ, hc, _, .here hT s t hO, hTF =>
      WFF.here_congr hT
        ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc s).trans
          (congrArg (Sigma.mk _) (Term.mono_refl _ s)))
        ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc t).trans
          (congrArg (Sigma.mk _) (Term.mono_refl _ t)))
  | Δ, _, hθ, hc, _, .back hB L s t, hTF =>
      WFF.back_congr hB L
        ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc s).trans
          (congrArg (Sigma.mk _) (Term.mono_refl _ s)))
        ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc t).trans
          (congrArg (Sigma.mk _) (Term.mono_refl _ t)))
  | Δ, d, hθ, hc, hΔ, .retS hB S t Φ, hTF => by
      refine WFF.retS_congr hB S ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc t).trans
        (congrArg (Sigma.mk _) (Term.mono_refl _ t))) ?_
      refine (WFF.subst_congr _ ((Subst.idS σ Δ.boxIn).under d d _ hΔ.boxIn.root) _
        (Subst.ok_under Subst.ok_idS _ hΔ.boxIn.root) _
        (Subst.coh_under Subst.ok_idS Subst.coh_idS hΔ.boxIn _ hΔ.boxIn.root)
        (hΔ.boxIn.insert _) (hΔ.boxIn.insert _)
        (Subst.sim_under Subst.sim_box_idS _ hΔ.boxIn.root) Φ).trans ?_
      refine (WFF.subst_congr _ (Subst.idS σ (Δ.boxIn.insert (.bnd d) _)) _ Subst.ok_idS _
        Subst.coh_idS (hΔ.boxIn.insert _) (hΔ.boxIn.insert _)
        (Subst.sim_under_idS d _ hΔ.boxIn.root) Φ).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS (hΔ.boxIn.insert _) Φ
  | Δ, d, hθ, hc, hΔ, .retxS hB y _ S t Φ, hTF => by
      have hr := (hΔ.diaIn y).root
      refine WFF.retxS_congr hB y _ S ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc t).trans
        (congrArg (Sigma.mk _) (Term.mono_refl _ t))) ?_
      refine (WFF.subst_congr _ ((Subst.idS σ (Δ.diaIn y)).under d d _ hr) _
        (Subst.ok_under Subst.ok_idS _ hr) _
        (Subst.coh_under Subst.ok_idS Subst.coh_idS (hΔ.diaIn y) _ hr)
        ((hΔ.diaIn y).insert _) ((hΔ.diaIn y).insert _)
        (Subst.sim_under (Subst.sim_dia_idS y) _ hr) Φ).trans ?_
      refine (WFF.subst_congr _ (Subst.idS σ ((Δ.diaIn y).insert (.bnd d) _)) _ Subst.ok_idS _
        Subst.coh_idS ((hΔ.diaIn y).insert _) ((hΔ.diaIn y).insert _)
        (Subst.sim_under_idS d _ hr) Φ).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS ((hΔ.diaIn y).insert _) Φ
  | Δ, d, hθ, hc, hΔ, .link hV hF t Φ, hTF => by
      refine WFF.link_congr hV hF ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc t).trans
        (congrArg (Sigma.mk _) (Term.mono_refl _ t))) ?_
      refine (WFF.subst_congr _ ((Subst.idS σ Δ.boxIn).under d d _ hΔ.boxIn.root) _
        (Subst.ok_under Subst.ok_idS _ hΔ.boxIn.root) _
        (Subst.coh_under Subst.ok_idS Subst.coh_idS hΔ.boxIn _ hΔ.boxIn.root)
        (hΔ.boxIn.insert _) (hΔ.boxIn.insert _)
        (Subst.sim_under Subst.sim_box_idS _ hΔ.boxIn.root) Φ).trans ?_
      refine (WFF.subst_congr _ (Subst.idS σ (Δ.boxIn.insert (.bnd d) _)) _ Subst.ok_idS _
        Subst.coh_idS (hΔ.boxIn.insert _) (hΔ.boxIn.insert _)
        (Subst.sim_under_idS d _ hΔ.boxIn.root) Φ).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS (hΔ.boxIn.insert _) Φ
  | Δ, d, hθ, hc, hΔ, .linkx hV hF y _ t Φ, hTF => by
      have hr := (hΔ.diaIn y).root
      refine WFF.linkx_congr hV hF y _ ((Term.subst_idS_mono (Ctx.Le.refl Δ) hθ hc t).trans
        (congrArg (Sigma.mk _) (Term.mono_refl _ t))) ?_
      refine (WFF.subst_congr _ ((Subst.idS σ (Δ.diaIn y)).under d d _ hr) _
        (Subst.ok_under Subst.ok_idS _ hr) _
        (Subst.coh_under Subst.ok_idS Subst.coh_idS (hΔ.diaIn y) _ hr)
        ((hΔ.diaIn y).insert _) ((hΔ.diaIn y).insert _)
        (Subst.sim_under (Subst.sim_dia_idS y) _ hr) Φ).trans ?_
      refine (WFF.subst_congr _ (Subst.idS σ ((Δ.diaIn y).insert (.bnd d) _)) _ Subst.ok_idS _
        Subst.coh_idS ((hΔ.diaIn y).insert _) ((hΔ.diaIn y).insert _)
        (Subst.sim_under_idS d _ hr) Φ).trans ?_
      exact WFF.subst_id (_hTF := hTF) Subst.ok_idS Subst.coh_idS ((hΔ.diaIn y).insert _) Φ

end V12M
