import QML.QML_v12m_LeibnizQuant

/-!
# QML v12m — substitution commuting with `⇑`'s rules

The commutation lemmas `Proof.subst` needs for the rules `up_home` (U2) and `B_up` (B1)
(docs §12.67, 3g): substituting into `ret χ` is `ret` of the substituted `χ`, and substituting
into `φ°` is `φ`'s substitution one level out.  Each is substitution composition
(`WFF.subst_comp`) against a pull-back (`Subst.pullRen`).
-/

namespace V12M

variable [ModalSys]

/-! ## Absent homes in composites -/

namespace Subst

variable {σ : Signature}

theorem compStackC_absent_left : (G : Ctx) → {o : Option Ctx} → (st₂ : SubstStack σ o) →
    compStackC G (SubstStack.absent σ (some G)) st₂ = SubstStack.absent σ o
  | _, none, _ => rfl
  | ⟨_, _, _, _, none⟩, some H, _ => by rcases H with ⟨_, _, _, _, _ | _⟩ <;> rfl
  | ⟨_, _, _, _, some G₀⟩, some H, st₂ => by
      have ih := compStackC_absent_left G₀ (SubstStack.rest st₂)
      rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact congrArg (SubstStack.push none) ih
termination_by structural G => G

theorem compStack_absent_left : (o₁ : Option Ctx) → {o₂ : Option Ctx} →
    (st₂ : SubstStack σ o₂) → compStack o₁ (SubstStack.absent σ o₁) st₂ = SubstStack.absent σ o₂
  | none, _, _ => rfl
  | some G, _, st₂ => compStackC_absent_left G st₂

theorem compStackC_absent_right : (G : Ctx) → {o : Option Ctx} → (st₁ : SubstStack σ (some G)) →
    compStackC G st₁ (SubstStack.absent σ o) = SubstStack.absent σ o
  | _, none, _ => rfl
  | ⟨_, _, _, _, none⟩, some H, st₁ => by
      rcases H with ⟨_, _, _, _, _ | _⟩ <;>
        exact congrArg (fun a => SubstStack.push a _) (compO_none_right _)
  | ⟨_, _, _, _, some G₀⟩, some H, st₁ => by
      have ih := compStackC_absent_right G₀ (SubstStack.rest st₁) (o := H.home)
      rcases H with ⟨_, _, _, _, _ | _⟩ <;>
        exact (congrArg (fun a => SubstStack.push a _) (compO_none_right _)).trans
          (congrArg (SubstStack.push none) ih)
termination_by structural G => G

theorem compStack_absent_right : (o₁ : Option Ctx) → {o₂ : Option Ctx} →
    (st₁ : SubstStack σ o₁) → compStack o₁ st₁ (SubstStack.absent σ o₂) = SubstStack.absent σ o₂
  | none, _, _ => rfl
  | some G, _, st₁ => compStackC_absent_right G st₁

theorem simLv_refl {G H : Ctx} : ∀ o : Option (SubstLevel σ H), SimLv G o o
  | none => trivial
  | some _ => ⟨fun _ _ _ => .refl _, fun _ _ _ _ => .refl _⟩

theorem simHomesC_refl : (G : Ctx) → {o : Option Ctx} → (st : SubstStack σ o) →
    SimHomesC G st st
  | G, none, _ => by rcases G with ⟨_, _, _, _, _ | _⟩ <;> trivial
  | ⟨_, _, _, _, none⟩, some _, _ => simLv_refl _
  | ⟨_, _, _, _, some G₀⟩, some _, st => ⟨simLv_refl _, simHomesC_refl G₀ st.rest⟩
termination_by structural G => G

/-- Substitutions with the same homes have agreeing homes. -/
theorem SimHomes.of_eq {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : ∀ hU, θ.home hU = θ'.home hU) :
    SimHomes Γ θ θ' := fun hU => by
  rcases Γ with ⟨_, _, _, _, _ | G⟩
  · trivial
  · change SimHomesC G (θ.home hU) (θ'.home hU)
    rw [h hU]
    exact simHomesC_refl G _

end Subst

/-! ## `ret` at a witness -/

section RetWit

variable {σ : Signature}

/-- ⭐**A possible object's witness entry, through `ret`, is its back witness.** -/
theorem SubE.comp_retS_toWit {Δ : Ctx} (hU : ModalSys.upOn = true) (hF : ModalSys.Four = false)
    (hfr : Δ.UpFresh) (hO : ModalSys.Opt = true) :
    ∀ {e : SubE σ Δ} {X : VarType}, e.OkRef (.VTypeDia X) →
      e.toWit.comp (Subst.retS Δ.up) (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr) =
        e.toBackWit hU hF hfr
  | .ren _, _, _ => rfl
  | .tm (.diatm z hz b), _, _ => by
      have hk : ModalSys.keepOpt = false :=
        ModalSys.keepOpt_false_of_keepOnly (by simp [ModalSys.keepOnly, hF])
      have hz' := hz
      obtain ⟨Z, hZ⟩ := hz'
      have hZb : Δ.boxIn.wit z = some Z := Ctx.boxIn_wit.mpr ⟨hO, hk, hZ⟩
      rw [show (SubE.tm (Term.diatm z hz b)).toWit =
          WitE.tm z (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hZ hk) b) from dif_pos ⟨hO, hk⟩]
      have hw : ((Subst.retS (σ := σ) Δ.up).wit z).isWit = true := rfl
      rw [WitE.comp_tm _ (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr) hO hZb _ hw]
      have key : ∀ (u : VarSymb) (_hu : u = .step z (.up .back 0))
          (P : Subst.Ok (Δ.boxIn.optIn z) ((Subst.retS (σ := σ) Δ.up).optIn z u))
          (Q : Subst.Coh (Subst.retIdx Δ) (Δ.boxIn.optIn z)
            ((Subst.retS (σ := σ) Δ.up).optIn z u)),
          WitE.tm u (Term.subst (Subst.retIdx Δ) ((Subst.retS Δ.up).optIn z u) P Q
            (Term.mono (Ctx.le_diaIn_boxIn_optIn hO hZ hk) b)) =
            (SubE.tm (Term.diatm z hz b)).toBackWit hU hF hfr := by
        intro u hu P Q
        subst hu
        change _ = WitE.tm _ (Term.subst (Subst.retIdx Δ)
          (Subst.retS (Δ.up.optIn (.step z (.up .back 0)))) _ _ b)
        refine congrArg (WitE.tm _) ?_
        rw [Term.subst_mono]
        refine Term.subst_congr_eq _ _ _ _ _ _ (Subst.simT_of fun v T _ hv => ?_) b
        match v with
        | .step u .box =>
            rw [Subst.optIn_ne _ _ (by intro h; cases h)]
            exact .refl _
        | .step u .dia =>
            obtain ⟨-, rfl, -⟩ := Ctx.diaIn_dia hv
            rw [Subst.optIn_content]
            exact .refl _
        | .step u .keep =>
            have := (Ctx.boxIn_keep (Γ := Δ) hv).1
            rw [hF] at this
            cases this
        | .step u .at =>
            have := (Ctx.diaIn_at hv).1
            rw [hk] at this
            cases this
        | .root _ => cases hv
        | .step _ .fst => cases hv
        | .step _ .snd => cases hv
        | .step _ .here => cases hv
        | .step _ (.up _ _) => cases hv
      exact key _ (Subst.retIdx_obj hfr hZ) _ _
  | .tm (.var _ _), _, he => nomatch he
  | .tm (.func _), _, he => nomatch he
  | .tm .unit, _, he => nomatch he
  | .tm (.pair _ _), _, he => nomatch he
  | .tm (.boxtm _), _, he => nomatch he
  | .hide, _, he => he.elim

end RetWit

/-! ## Substitution keeps a formula up-local -/

/-- ⭐**Substituting does not raise a formula's up-reach** (`WFF.upReach`): every former keeps its
    shape, `◇⁰` read as a value drops its former, and junk is `⊥`. -/
theorem WFF.upReach_subst {σ : Signature} : ∀ {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom d') (φ : WFF σ Γ d),
    (WFF.subst ι θ hθ hc hΓ hΔ φ).upReach ≤ φ.upReach
  | _, _, _, _, _, _, _, _, _, _, .atom _ => Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .eq _ _ => Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .top => Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .bot => Nat.zero_le _
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .and φ ψ =>
      max_le_max (WFF.upReach_subst θ hθ hc hΓ hΔ φ) (WFF.upReach_subst θ hθ hc hΓ hΔ ψ)
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .or φ ψ =>
      max_le_max (WFF.upReach_subst θ hθ hc hΓ hΔ φ) (WFF.upReach_subst θ hθ hc hΓ hΔ ψ)
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .imp φ ψ =>
      max_le_max (WFF.upReach_subst θ hθ hc hΓ hΔ φ) (WFF.upReach_subst θ hθ hc hΓ hΔ ψ)
  | _, _, _, _, _, _, _, _, _, _, .all _ φ => WFF.upReach_subst _ _ _ _ _ φ
  | _, _, _, _, _, _, _, _, _, _, .ex _ φ => WFF.upReach_subst _ _ _ _ _ φ
  | _, _, _, _, _, _, _, _, _, _, .box φ => Nat.sub_le_sub_right (WFF.upReach_subst _ _ _ _ _ φ) 1
  | _, _, _, _, _, _, _, _, _, _, .dia _ _ φ =>
      Nat.sub_le_sub_right (WFF.upReach_subst _ _ _ _ _ φ) 1
  | _, _, _, _, _, _, _, _, _, _, .here _ _ _ _ => Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .back _ _ _ _ => Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .retS _ _ _ Φ =>
      Nat.sub_le_sub_right (WFF.upReach_subst _ _ _ _ _ Φ) 1
  | _, _, _, _, _, _, _, _, _, _, .retxS _ _ _ _ _ Φ =>
      Nat.sub_le_sub_right (WFF.upReach_subst _ _ _ _ _ Φ) 1
  | _, _, _, _, _, _, _, _, _, _, .link _ _ _ Φ =>
      Nat.sub_le_sub_right (WFF.upReach_subst _ _ _ _ _ Φ) 1
  | _, _, _, _, _, _, _, _, _, _, .linkx _ _ _ _ _ Φ =>
      Nat.sub_le_sub_right (WFF.upReach_subst _ _ _ _ _ Φ) 1
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .optx hO .arrow y hy φ => by
      simp only [WFF.subst]
      split_ifs
      · exact WFF.upReach_subst _ _ _ _ _ φ
      · exact WFF.upReach_subst _ _ _ _ _ φ
      · exact Nat.zero_le _
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .up hU hh φ => by
      by_cases hTF : ModalSys.T = false ∧ ModalSys.Four = false
      · cases hl : (θ.home hU).topD with
        | none =>
            rw [WFF.subst_up_none _ _ _ _ _ hU hh φ hl]
            exact Nat.zero_le _
        | some l =>
            rw [WFF.subst_up_of _ _ _ _ _ hU hh φ hTF.1 hTF.2 hl]
            exact Nat.add_le_add_right (WFF.upReach_subst _ _ _ _ _ φ) 1
      · rw [WFF.subst_up_TF _ _ _ _ _ hU hh φ hTF]
        exact Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .optx _ .ident _ _ φ => WFF.upReach_subst _ _ _ _ _ φ

/-! ## B1: substitution commutes with `ret` -/

section RetComm

variable {σ : Signature}

/-- ⭐**Substituting into `ret χ` is `ret` of the substituted `χ`** (B1's commutation, docs §12.67
    3g): `θ.up ∘ ret` against `ret ∘ θ.box`, both through `θ.up` pulled back along `ret`. -/
theorem WFF.subst_retS_up {Γ Γ' : Ctx} (θ : Subst σ Γ') {ι : VarSymb → VarSymb}
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hT : ModalSys.T = false) (hfr : Γ.UpFresh)
    (hfr' : Γ'.UpFresh) (l : SubstLevel σ Γ'.homeD) {ιu : VarSymb → VarSymb}
    (hok : Subst.Ok Γ.up (θ.up Γ hU hF hfr' l)) (hcoh : Subst.Coh ιu Γ.up (θ.up Γ hU hF hfr' l))
    (h₁ : Γ.boxIn.SlotsFrom 0) (h₂ : Γ.up.SlotsFrom 0) (h₃ : Γ'.boxIn.SlotsFrom 0)
    (h₄ : Γ'.up.SlotsFrom 0) (χ : WFF σ Γ.boxIn 0) :
    WFF.subst ιu (θ.up Γ hU hF hfr' l) hok hcoh h₂ h₄
        (WFF.subst (Subst.retIdx Γ) (Subst.retS Γ.up) (Subst.ok_retS_box hU hF)
          (Subst.coh_retS_box hU hF hfr) h₁ h₂ χ) =
      WFF.subst (Subst.retIdx Γ') (Subst.retS Γ'.up) (Subst.ok_retS_box hU hF)
        (Subst.coh_retS_box hU hF hfr') h₃ h₄
        (WFF.subst ι θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) h₁ h₃ χ) := by
  have hk : ModalSys.keepOnly = false := by simp [ModalSys.keepOnly, hF]
  have hr := Subst.renFits_ret hU hF hfr
  have hP := Subst.ok_pullRen (θ := θ.up Γ hU hF hfr' l) hok hr
  have hPc := Subst.coh_pullRen hok hcoh hr hT
  have hmatch : ∀ (v : VarSymb) (T : VarType), Γ.boxIn v = some T →
      ∃ u, v = .step u .box ∧ Γ.ref u = some (.VTypeBox T) := fun v T hv => by
    match v with
    | .step u .box => exact ⟨u, rfl, (Ctx.boxIn_box hv).2⟩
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
    | .step _ (.up _ _) => cases hv
  have e₁ := WFF.subst_comp (Subst.retS Γ.up) (θ.up Γ hU hF hfr' l)
    ((θ.up Γ hU hF hfr' l).pullRen (Subst.retIdx Γ) (fun y => .step y (.up .back 0)))
    (Subst.ok_retS_box hU hF) (Subst.coh_retS_box hU hF hfr) hok hcoh hP hPc h₁ h₂ h₄
    (Subst.sim_of (fun v T _ hv => by
        obtain ⟨u, rfl, hu⟩ := hmatch v T hv
        change SubE.Sim T ((θ.up Γ hU hF hfr' l).at (Subst.retIdx Γ (.step u .box)))
          ((θ.up Γ hU hF hfr' l).at (.step u (.up .back 0)))
        rw [Subst.retIdx_box hu]
        exact .refl _)
      (fun _ _ _ _ => .refl _)) χ
    (_hsh := Subst.SimHomes.of_eq fun _ => (Subst.compStack_absent_left _ _).symm)
  have e₂ := WFF.subst_comp θ.box (Subst.retS Γ'.up)
    ((θ.up Γ hU hF hfr' l).pullRen (Subst.retIdx Γ) (fun y => .step y (.up .back 0)))
    (Subst.ok_box hθ) (Subst.coh_box hθ hc) (Subst.ok_retS_box hU hF)
    (Subst.coh_retS_box hU hF hfr') hP hPc h₁ h₃ h₄
    (Subst.sim_of (fun v T _ hv => by
        obtain ⟨u, rfl, hu⟩ := hmatch v T hv
        change SubE.Sim T ((θ.up Γ hU hF hfr' l).at (Subst.retIdx Γ (.step u .box)))
          (((θ.at u).unbox).comp (Subst.retS Γ'.up) _ _)
        rw [Subst.retIdx_box hu, Subst.at_nonproj _ rfl, Subst.up_ty_back,
          SubE.comp_retS_unbox hU hF hfr' (Subst.okRef_at hθ hu)]
        exact .refl _)
      (fun hO y X hy => by
        have hy' := (Ctx.boxIn_wit.mp hy).2.2
        change WitE.Sim X ((θ.up Γ hU hF hfr' l).wit (.step y (.up .back 0)))
          (((θ.at y).toWit).comp (Subst.retS Γ'.up) _ _)
        rw [Subst.up_wit_backW, SubE.comp_retS_toWit hU hF hfr' hO (Subst.okRef_at hθ hy')]
        exact .refl _)) χ
    (_hsh := Subst.SimHomes.of_eq fun hU' =>
      (Subst.compStack_absent_right (σ := σ) Γ'.boxIn.home (o₂ := Γ'.up.home)
        (θ.box.home hU')).symm)
  exact e₁.trans e₂.symm

end RetComm

/-! ## Identity homes in composites -/

namespace Subst

variable {σ : Signature}

/-- A substitution whose entries are another's `at` has the same `at`. -/
theorem at_of_ty_eq_at {Δ : Ctx} {θ θ' : Subst σ Δ} (h : ∀ v, θ' v = θ.at v) :
    ∀ v, θ'.at v = θ.at v
  | .root _ => h _
  | .step v s => by
      change (if s.isStruct then (θ'.at v).proj s else θ' (.step v s)) =
        (if s.isStruct then (θ.at v).proj s else θ (.step v s))
      split_ifs with hs
      · rw [at_of_ty_eq_at h v]
      · rw [h]
        exact at_nonproj θ (Bool.eq_false_iff.mpr hs)

theorem SimT.of_at {Γ Δ : Ctx} {θ θ' : Subst σ Δ} (h : ∀ v, θ'.at v = θ.at v) : SimT Γ θ θ' :=
  fun v _ _ => by rw [h]; exact .refl _

theorem ok_levelId {G : Ctx} : Ok G (SubstLevel.id σ G).toSubstA :=
  Ok.of_entries (θ := idRen G) rfl rfl ok_idRen

theorem cohL_levelId {G : Ctx} : CohL id G (SubstLevel.id σ G).toSubstA :=
  CohL.congr (θ := idRen G) rfl rfl coh_idRen.toCohL

/-- A present home level that fits, read off `HomesFitC` and `PresentC`. -/
theorem HomesFitC.top {G H : Ctx} {st : SubstStack σ (some H)} (hf : HomesFitC G (some H) st)
    (hp : PresentC G st) :
    ∃ l, st.top = some l ∧ (∃ ι', Ok G l.toSubstA ∧ CohL ι' G l.toSubstA) ∧
      (match G.home with
        | none => True
        | some G₀ => HomesFitC G₀ H.home st.rest ∧ PresentC G₀ st.rest) := by
  rcases G with ⟨_, _, _, _, _ | G₀⟩
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (show st.top.isSome = true from hp)
    change (match st.top with
      | none => True
      | some l => ∃ ι' : VarSymb → VarSymb, Ok _ (st.toSubst l) ∧ CohL ι' _ (st.toSubst l)) at hf
    rw [hl] at hf
    obtain ⟨ι', h₁, h₂⟩ := hf
    exact ⟨l, hl, ⟨ι', Ok.of_entries (θ := st.toSubst l) rfl rfl h₁,
      CohL.congr (θ := st.toSubst l) rfl rfl h₂⟩, trivial⟩
  · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (show st.top.isSome = true from hp.1)
    change (match st.top with
      | none => True
      | some l => (∃ ι' : VarSymb → VarSymb, Ok _ (st.toSubst l) ∧ CohL ι' _ (st.toSubst l)) ∧
          HomesFitC G₀ H.home st.rest) at hf
    rw [hl] at hf
    obtain ⟨⟨ι', h₁, h₂⟩, h₃⟩ := hf
    exact ⟨l, hl, ⟨ι', Ok.of_entries (θ := st.toSubst l) rfl rfl h₁,
      CohL.congr (θ := st.toSubst l) rfl rfl h₂⟩, h₃, hp.2⟩

theorem simLv_id_left {G H : Ctx} (l : SubstLevel σ H)
    (h : ∃ ι', Ok G l.toSubstA ∧ CohL ι' G l.toSubstA) :
    SimLv G (some l) (compO (some (SubstLevel.id σ G)) (some l)) := by
  rw [compO_some _ l h]
  exact ⟨SimT.of_at (at_of_ty_eq_at fun _ => rfl), fun _ _ _ _ => .refl _⟩

theorem simLv_id_right {G H : Ctx} (l : SubstLevel σ H) (hl : Ok G l.toSubstA) :
    SimLv G (some l) (compO (G := H) (some l) (some (SubstLevel.id σ H))) := by
  rw [compO_some l _ ⟨id, ok_levelId, cohL_levelId⟩]
  refine ⟨SimT.congr (θ₁ := l.toSubstA) (θ₂ := l.toSubstA) rfl (funext fun v => ?_)
    (fun _ _ _ => .refl _), fun hO y X hy => ?_⟩
  · exact (SubE.comp_idRen (l.ty v)).symm.trans (SubE.comp_congr (θ := idRen H)
      (θ' := (SubstLevel.id σ H).toSubstA) rfl ok_idRen _ coh_idRen _ (l.ty v))
  · change WitE.Sim X (l.wit y) ((l.wit y).comp _ _ _)
    rw [← WitE.comp_congr (θ := idRen H) (θ' := (SubstLevel.id σ H).toSubstA) rfl rfl ok_idRen _
      coh_idRen _ (l.wit y), WitE.comp_idRen hO (e := l.wit y) (hl.wit hO y X hy)]
    exact .refl _

/-- ⭐**Identity homes on the left**: present, fitting homes composed after the identity's agree
    with themselves. -/
theorem simHomesC_id_left : (G : Ctx) → {o : Option Ctx} → (st : SubstStack σ o) →
    HomesFitC G o st → PresentC G st →
    SimHomesC G st (compStack (some G) (SubstStack.id σ (some G)) st)
  | G, none, _, _, hp => by rcases G with ⟨_, _, _, _, _ | _⟩ <;> exact (hp : False).elim
  | ⟨_, _, _, _, none⟩, some H, st, hf, hp => by
      obtain ⟨l, hl, hfl, -⟩ := HomesFitC.top hf hp
      have key := simLv_id_left (G := ⟨_, _, _, _, none⟩) l hfl
      rw [← hl] at key
      rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact key
  | ⟨_, _, _, _, some G₀⟩, some H, st, hf, hp => by
      obtain ⟨l, hl, hfl, hrest, hprest⟩ := HomesFitC.top hf hp
      have key := simLv_id_left (G := ⟨_, _, _, _, some G₀⟩) l hfl
      rw [← hl] at key
      have ih := simHomesC_id_left G₀ st.rest hrest hprest
      rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact ⟨key, ih⟩
termination_by structural G => G

/-- ⭐**Identity homes on the right**: present, fitting homes composed before the identity's agree
    with themselves. -/
theorem simHomesC_id_right : (G : Ctx) → {o : Option Ctx} → (st : SubstStack σ o) →
    HomesFitC G o st → PresentC G st → SimHomesC G st (compStack o st (SubstStack.id σ o))
  | G, none, _, _, hp => by rcases G with ⟨_, _, _, _, _ | _⟩ <;> exact (hp : False).elim
  | ⟨_, _, _, _, none⟩, some H, st, hf, hp => by
      obtain ⟨l, hl, ⟨_, hlo, _⟩, -⟩ := HomesFitC.top hf hp
      have key := simLv_id_right (G := ⟨_, _, _, _, none⟩) l hlo
      rw [← hl] at key
      rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact key
  | ⟨_, _, _, _, some G₀⟩, some H, st, hf, hp => by
      obtain ⟨l, hl, ⟨_, hlo, _⟩, hrest, hprest⟩ := HomesFitC.top hf hp
      have key := simLv_id_right (G := ⟨_, _, _, _, some G₀⟩) l hlo
      rw [← hl] at key
      have ih := simHomesC_id_right G₀ st.rest hrest hprest
      rcases H with ⟨_, _, _, _, _ | _⟩ <;> exact ⟨key, ih⟩
termination_by structural G => G

/-! ## The shift one level out as a substitution -/

/-- A substitution pulled back along a renaming, with given homes. -/
def pullRenH {Δ : Ctx} (θ : Subst σ Δ) (r rw : VarSymb → VarSymb)
    (st : ModalSys.upOn = true → SubstStack σ Δ.home) : Subst σ Δ where
  ty v := θ.at (r v)
  wit y := θ.wit (rw y)
  home := st

theorem homeShift_at {Δ : Ctx} (w : VarSymb) :
    (homeShift (σ := σ) Δ).at w = .ren w.upShift :=
  (congrFun (at_congr (θ := homeShift Δ) (θ' := shiftS Δ.boxIn.up) rfl) w).trans (at_shiftS w)

end Subst

section HomeShift

variable {σ : Signature}

/-- An entry pushed through the shift home is the entry one level out. -/
theorem SubE.comp_homeShift {Δ : Ctx} :
    ∀ e : SubE σ Δ, e.comp (Subst.homeShift Δ) Subst.ok_homeShift Subst.coh_homeShift =
      e.upShiftE (Subst.ShiftFits.upFrom Δ.boxIn Δ)
  | .hide => rfl
  | .ren w => Subst.homeShift_at w
  | .tm s => SubE.tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _
      (fun v _ _ => by rw [Subst.at_congr (θ := Subst.homeShift Δ) (θ' := Subst.shiftS _) rfl]
                       exact .refl _) s)

theorem WitE.comp_homeShift {Δ : Ctx} (hO : ModalSys.Opt = true) :
    ∀ {w : WitE σ Δ} {X : VarType}, w.OkW X →
      w.comp (Subst.homeShift Δ) Subst.ok_homeShift Subst.coh_homeShift =
        w.upShiftW (Subst.ShiftFits.upFrom Δ.boxIn Δ)
  | .hide, _, _ => rfl
  | .absent, _, _ => rfl
  | .ren _, _, _ => rfl
  | .val t, _, _ => WitE.val_eq_of_sig (Term.subst_congr _ _ _ _ _ _
      (fun v _ _ => by rw [Subst.at_congr (θ := Subst.homeShift Δ) (θ' := Subst.shiftS _) rfl]
                       exact .refl _) t)
  | .tm z b, _, he => by
      obtain ⟨Z, hZ⟩ := he.1
      rw [WitE.comp_tm _ Subst.ok_homeShift Subst.coh_homeShift hO hZ b rfl]
      have hty : ((Subst.homeShift (σ := σ) Δ).optIn z z.upShift).ty =
          (Subst.shiftS (σ := σ) (Δ.boxIn.up.optIn z.upShift)).ty := by
        funext v
        by_cases hv : v = .step z .dia
        · subst hv
          rw [Subst.optIn_content]
          rfl
        · rw [Subst.optIn_ne _ _ hv]
          rfl
      exact WitE.tm_eq_of_sig (Term.subst_congr _ _ _ _ _ _
        (fun v _ _ => by rw [Subst.at_congr hty]; exact .refl _) b)

/-- ⭐**Substituting into `φ°` is `φ`'s substitution one level out** (U2's commutation, docs
    §12.67 3g): `θ.box.up ∘ homeShift` against `homeShift ∘ θ`, both through `θ.box.up` pulled
    back along the shift, with `θ`'s homes (identity laws for the composite homes). -/
theorem WFF.subst_homeShift {Γ Γ' : Ctx} (θ : Subst σ Γ') {ι : VarSymb → VarSymb}
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hU : ModalSys.upOn = true)
    (hF : ModalSys.Four = false) (hT : ModalSys.T = false) (hfr : Γ'.boxIn.UpFresh)
    {ιu : VarSymb → VarSymb}
    (hok : Subst.Ok Γ.boxIn.up (θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩))
    (hcoh : Subst.Coh ιu Γ.boxIn.up (θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩))
    (hpres : Subst.HomesPresent Γ θ hU)
    (h₁ : Γ.SlotsFrom 0) (h₂ : Γ.boxIn.up.SlotsFrom 0) (h₃ : Γ'.SlotsFrom 0)
    (h₄ : Γ'.boxIn.up.SlotsFrom 0) (φ : WFF σ Γ 0) :
    WFF.subst ιu (θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩) hok hcoh h₂ h₄
        (WFF.subst VarSymb.upShift (Subst.homeShift Γ) Subst.ok_homeShift Subst.coh_homeShift
          h₁ h₂ φ) =
      WFF.subst VarSymb.upShift (Subst.homeShift Γ') Subst.ok_homeShift Subst.coh_homeShift
        h₃ h₄ (WFF.subst ι θ hθ hc h₁ h₃ φ) := by
  have hr := Subst.renFits_shift (Subst.ShiftFits.upFrom Γ.boxIn Γ)
  have hP : Subst.Ok Γ ((θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).pullRenH VarSymb.upShift
      VarSymb.upShift θ.home) :=
    Subst.Ok.of_entries (θ := (θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).pullRen VarSymb.upShift
      VarSymb.upShift) rfl rfl (Subst.ok_pullRen hok hr)
  have hPc : Subst.Coh (fun x => ιu x.upShift) Γ
      ((θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).pullRenH VarSymb.upShift VarSymb.upShift
        θ.home) :=
    ⟨Subst.CohL.congr (θ := (θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).pullRen VarSymb.upShift
      VarSymb.upShift) rfl rfl (Subst.coh_pullRen hok hcoh hr hT).toCohL, hc.home⟩
  have hl₀ : Subst.Ok Γ.boxIn.homeD (⟨θ.ty, θ.wit⟩ : SubstLevel σ Γ').toSubstA :=
    Subst.Ok.of_entries (θ := θ) rfl rfl hθ
  have hlc₀ : Subst.CohL ι Γ.boxIn.homeD (⟨θ.ty, θ.wit⟩ : SubstLevel σ Γ').toSubstA :=
    Subst.CohL.congr (θ := θ) rfl rfl hc.toCohL
  have e₁ := WFF.subst_comp (Subst.homeShift Γ) (θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩)
    _ Subst.ok_homeShift Subst.coh_homeShift hok hcoh hP hPc h₁ h₂ h₄
    (Subst.sim_of (fun _ _ _ _ => .refl _) (fun _ _ _ _ => .refl _)) φ
    (_hsh := fun hU' => by
      rcases Γ with ⟨_, _, _, _, _ | G⟩
      · trivial
      · change Subst.SimHomesC G (θ.home hU') (Subst.compStack (some G) (SubstStack.id σ (some G))
          ((SubstStack.push (some ⟨θ.ty, θ.wit⟩) (θ.home hU')).rest))
        rw [SubstStack.rest_push]
        exact Subst.simHomesC_id_left G _ (hc.home hU') hpres)
  have e₂ := WFF.subst_comp θ (Subst.homeShift Γ') _ hθ hc Subst.ok_homeShift
    Subst.coh_homeShift hP hPc h₁ h₃ h₄
    (Subst.sim_of (fun v T hlp _ => by
        change SubE.Sim T ((θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).at v.upShift)
          ((θ v).comp (Subst.homeShift Γ') _ _)
        rw [Subst.at_up_shift θ.box Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩ hT v,
          ← Subst.at_nonproj θ hlp, SubE.comp_homeShift,
          Subst.at_congr (θ := (⟨θ.ty, θ.wit⟩ : SubstLevel σ Γ').toSubstA) (θ' := θ) rfl]
        exact .refl _)
      (fun hO y X hy => by
        change WitE.Sim X ((θ.box.up Γ.boxIn hU hF hfr ⟨θ.ty, θ.wit⟩).wit y.upShift)
          ((θ.wit y).comp (Subst.homeShift Γ') _ _)
        rw [Subst.up_wit_shift_of θ.box Γ.boxIn hU hF hfr _ hl₀ hlc₀ hO hy,
          WitE.comp_homeShift hO (hθ.wit hO y X hy)]
        exact .refl _)) φ
    (_hsh := fun hU' => by
      rcases Γ with ⟨_, _, _, _, _ | G⟩
      · trivial
      · exact Subst.simHomesC_id_right G _ (hc.home hU') hpres)
  exact e₁.trans e₂.symm

end HomeShift

end V12M
