import QML.QML_v12m_Leibniz

/-!
# QML v12m — Leibniz: the quantifier steps

Under a quantifier, a substitution `θ` becomes `θ.under d 0` (slot to slot).  A proof works with
an eigenvariable `u` instead: `θ.toFree d u` (slot to `u`).  The two agree through the proof
rules:

* `WFF.bindFree_toFree`: binding `u` back to the slot (`∀`-introduction) gives `θ.under`;
* `WFF.instantiate_toFree`: instantiating the weakened `θ.under`-body at the η-expansion of `u`
  (`∀`-elimination) gives `θ.toFree`.
-/

namespace V12M

variable [ModalSys]

namespace Subst

variable {σ : Signature}

end Subst

theorem SubE.comp_idRen {σ : Signature} {Δ : Ctx} :
    ∀ (e : SubE σ Δ), e.comp (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen = e
  | .ren w => Subst.at_idRen w
  | .hide => rfl
  | .tm s =>
      (SubE.tm_eq_of_sig (Term.subst_ren (Ctx.Le.refl Δ) (Subst.idRen Δ) Subst.ok_idRen
        Subst.coh_idRen (fun v _ _ => Subst.at_idRen v) s)).trans
        (congrArg SubE.tm (Term.mono_refl _ s))

/-- A witness entry pushed through the identity is itself. -/
theorem WitE.comp_idRen {σ : Signature} {Δ : Ctx} (hO : ModalSys.Opt = true) :
    ∀ {e : WitE σ Δ} {X : VarType}, e.OkW X →
      e.comp (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen = e
  | .hide, _, he => False.elim he
  | .ren _, _, _ => rfl
  | .absent, _, _ => rfl
  | .val t, _, _ =>
      (WitE.val_eq_of_sig (Term.subst_ren (Ctx.Le.refl Δ) (Subst.idRen Δ) Subst.ok_idRen
        Subst.coh_idRen (fun v _ _ => Subst.at_idRen v) t)).trans
        (congrArg WitE.val (Term.mono_refl _ t))
  | .tm z b, _, he => by
      obtain ⟨Z, hZ⟩ := he.1
      rw [WitE.comp_tm _ _ _ hO hZ b rfl]
      refine WitE.tm_eq_of_sig ?_
      refine (Term.subst_congr _ (Subst.idS σ (Δ.optIn z)) _ Subst.ok_idS _ Subst.coh_idS
        (Subst.simT_of fun v U _ _ => ?_) b).trans
        ((Term.subst_idS_mono (Ctx.Le.refl _) Subst.ok_idS Subst.coh_idS b).trans
          (congrArg (Sigma.mk _) (Term.mono_refl _ b)))
      change SubE.Sim U (if v = .step z .dia then (WitE.ren z : WitE σ Δ).optBody z
        else SubE.mono (Ctx.le_optIn Δ z) (.ren v)) (.ren v)
      split_ifs with hv
      · subst hv
        exact .refl _
      · exact .refl _

theorem Ctx.ref_rt_ne {Γ : Ctx} {r : Root} (hr : Γ.RootFresh r) {v : VarSymb} {T : VarType}
    (hv : Γ.ref v = some T) : v.rt ≠ r := fun he => by
  rw [Ctx.ref_none_of_rootFresh hr v he] at hv
  cases hv

namespace Subst

variable {σ : Signature}

/-- **Identity level on the right**: a level composed before the identity's agrees with
    itself, over a source it fits. -/
theorem simLv_id_right {G H : Ctx} (l : SubstLevel σ H) (ho : Ok G l.toSubstA) :
    SimLv G (some l) (compO (G := H) (some l) (some (SubstLevel.id σ H))) := by
  have hid : ∃ ι', Ok H (SubstLevel.id σ H).toSubstA ∧
      CohL ι' H (SubstLevel.id σ H).toSubstA :=
    ⟨id, ⟨ok_idRen.ty, ok_idRen.wit⟩, CohL.congr (θ := idRen H) rfl rfl cohL_idRen⟩
  rw [compO_some _ _ hid]
  refine ⟨SimT.congr (θ₁ := l.toSubstA) (θ₂ := l.toSubstA) rfl
    (funext fun v => ((SubE.comp_congr (θ := (SubstLevel.id σ H).toSubstA)
      (θ' := idRen H) rfl hid.choose_spec.1 ok_idRen (cohA hid) coh_idRen (l.ty v)).trans
        (SubE.comp_idRen (l.ty v))).symm)
    (fun _ _ _ => .refl _), fun hO y X hy => ?_⟩
  change WitE.Sim X (l.wit y) ((l.wit y).comp _ _ _)
  rw [WitE.comp_congr (θ := (SubstLevel.id σ H).toSubstA) (θ' := idRen H) rfl rfl
    hid.choose_spec.1 ok_idRen (cohA hid) coh_idRen (l.wit y),
    WitE.comp_idRen hO (e := l.wit y) (ho.wit hO y X hy)]
  exact .refl _

/-- ⭐**Identity homes on the right**: homes composed before the identity's agree with
    themselves, level by level, over a source they fit. -/
theorem simHomesC_id_right : (G : Ctx) → {o : Option Ctx} → (st : SubstStack σ o) →
    HomesFitC G o st → SimHomesC G st (compStack o st (SubstStack.id σ o))
  | G, none, _, _ => by rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial
  | ⟨_, _, _, _, none, _⟩, some ⟨_, _, _, _, none, _⟩, st, hf => by
      revert hf
      simp only [HomesFitC, SimHomesC, compStack, compStackC, SubstStack.top_push]
      generalize st.top = t
      cases t with
      | none => intro _; trivial
      | some l => rintro ⟨_, ho, -⟩; exact simLv_id_right l ⟨ho.ty, ho.wit⟩
  | ⟨_, _, _, _, none, _⟩, some ⟨_, _, _, _, some _, _⟩, st, hf => by
      revert hf
      simp only [HomesFitC, SimHomesC, compStack, compStackC, SubstStack.top_push]
      generalize st.top = t
      cases t with
      | none => intro _; trivial
      | some l => rintro ⟨_, ho, -⟩; exact simLv_id_right l ⟨ho.ty, ho.wit⟩
  | ⟨_, _, _, _, some G₀, _⟩, some ⟨_, _, _, _, none, _⟩, st, hf => by
      revert hf
      simp only [HomesFitC, SimHomesC, compStack, compStackC, SubstStack.top_push,
        SubstStack.rest_push]
      generalize st.top = t
      cases t with
      | none => intro _; exact ⟨trivial, fun h => absurd h (by simp)⟩
      | some l =>
          rintro ⟨⟨_, ho, -⟩, -⟩
          exact ⟨simLv_id_right l ⟨ho.ty, ho.wit⟩,
            fun _ => by rcases G₀ with ⟨_, _, _, _, _ | _, _⟩ <;> trivial⟩
  | ⟨_, _, _, _, some G₀, _⟩, some ⟨_, _, _, _, some H₀, _⟩, st, hf => by
      have hr := simHomesC_id_right G₀ (o := some H₀) st.rest
      revert hf
      simp only [HomesFitC, SimHomesC, compStack, compStackC, SubstStack.top_push,
        SubstStack.rest_push]
      generalize st.top = t
      cases t with
      | none => intro _; exact ⟨trivial, fun h => absurd h (by simp)⟩
      | some l =>
          rintro ⟨⟨_, ho, -⟩, hrest⟩
          exact ⟨simLv_id_right l ⟨ho.ty, ho.wit⟩, fun _ => hr hrest⟩
termination_by structural G => G

/-- ⭐**A composite whose second substitution has the identity's homes**: its homes agree with
    those of a substitution carrying the first one's, given they fit the source. -/
theorem simHomes_comp_id {Γ Δ₁ Δ₂ : Ctx} {θ₁ : Subst σ Δ₁} {θ₂ θ₃ : Subst σ Δ₂}
    {ι₂ : VarSymb → VarSymb} (hθ₂ : Ok Δ₁ θ₂) (hc₂ : Coh ι₂ Δ₁ θ₂) (hf : HomesFit Γ θ₁)
    (h : Δ₂.home = Δ₁.home) (e₂ : ∀ hU, HEq (θ₂.home hU) (SubstStack.id σ Δ₂.home))
    (e₃ : ∀ hU, HEq (θ₃.home hU) (θ₁.home hU)) :
    SimHomes Γ θ₃ (θ₁.comp θ₂ hθ₂ hc₂) := by
  intro hU
  have hf' := hf hU
  have E₂ := e₂ hU
  have E₃ := e₃ hU
  change match Γ.home with
    | none => True
    | some G => SimHomesC G (θ₃.home hU) (compStack Δ₁.home (θ₁.home hU) (θ₂.home hU))
  revert hf' E₂ E₃
  generalize θ₁.home hU = st₁, θ₂.home hU = st₂, θ₃.home hU = st₃
  revert st₁ st₂ st₃
  rw [h]
  cases Δ₁.home with
  | none =>
      intro st₁ st₂ st₃ _ _ _
      cases Γ.home with
      | none => trivial
      | some G => rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial
  | some H =>
      intro st₁ st₂ st₃ hf' E₂ E₃
      obtain rfl := eq_of_heq E₂
      obtain rfl := eq_of_heq E₃
      revert hf'
      cases Γ.home with
      | none => intro _; trivial
      | some G => intro hf'; exact simHomesC_id_right G (o := some H) _ hf'

end Subst

/-- ⭐Binding the eigenvariable back to the slot undoes `toFree`. -/
theorem WFF.bindFree_toFree {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom 0) (u : ℕ) (hu : Δ.RootFresh (.free u)) (T : VarType)
    (ψ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) :
    WFF.bindFree u hu hΔ T (WFF.subst (VarSymb.slotToFree ι d u) (θ.toFree d u T hu.root)
        (Subst.ok_toFree hθ T hu.root) (Subst.coh_toFree hθ hc hΓ T hu.root) (hΓ.insert T)
        (hΔ.insertFree u T) ψ) =
      WFF.subst (VarSymb.shiftSlot ι d 0) (θ.under d 0 T hΔ.root) (Subst.ok_under hθ T hΔ.root)
        (Subst.coh_under hθ hc hΓ T hΔ.root) (hΓ.insert T) (hΔ.insert T) ψ := by
  have hle : Δ.Le (Δ.insert (.bnd 0) T) := Ctx.le_insert hΔ.root T
  have hw : (Δ.insert (.bnd 0) T).ref (.root (.bnd 0)) = some T := Ctx.ref_insert_root Δ _ T
  refine WFF.subst_comp _ (Subst.single (.free u) (.ren (.root (.bnd 0)))) _ _ _
    (Subst.ok_single (σ := σ) hle hw) (Subst.coh_single hu hle hw) _ _ _ _ _ ?_ ψ
    (Subst.simHomes_comp_id _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl) fun _ => HEq.rfl)
  refine Subst.sim_of ?_ fun hO y X hy => ?_
  swap
  · change Γ.wit y = some X at hy
    refine Eq.mpr (congrArg (WitE.Sim X _) (WitE.comp_mono (Subst.idRen Δ) Subst.ok_idRen
      Subst.coh_idRen hO (Ctx.le_insert hu.root T) hle
      (Subst.single (Δ := Δ.insert (.bnd 0) T) (.free u) (.ren (.root (.bnd 0))))
      (Subst.ok_single (σ := σ) hle hw) (Subst.coh_single hu hle hw)
      (fun w _ hw' => by
        rw [Subst.single_at_ne (Ctx.ref_rt_ne hu hw'), Subst.at_idRen]
        rfl)
      (fun _ _ _ => rfl) (hθ.wit hO y X hy))) ?_
    rw [WitE.comp_idRen hO (hθ.wit hO y X hy)]
    exact .refl _
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd d)
  · subst hvr
    rw [show θ.under d 0 T hΔ.root (.root (.bnd d)) = .ren (.root (.bnd 0)) from if_pos rfl]
    change SubE.Sim U _ ((θ.toFree d u T hu.root (.root (.bnd d))).comp _ _ _)
    rw [show θ.toFree d u T hu.root (.root (.bnd d)) = .ren (.root (.free u)) from if_pos rfl]
    change SubE.Sim U _ (Subst.single (.free u) (.ren (.root (.bnd 0))) (.root (.free u)))
    rw [show Subst.single (σ := σ) (Δ := Δ.insert (.bnd 0) T) (.free u)
      (.ren (.root (.bnd 0))) (.root (.free u)) = .ren (.root (.bnd 0)) from if_pos rfl]
    exact .refl _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show θ.under d 0 T hΔ.root v = (θ v).mono (Ctx.le_insert hΔ.root T) from if_neg hvr]
    change SubE.Sim U _ ((θ.toFree d u T hu.root v).comp _ _ _)
    rw [show θ.toFree d u T hu.root v = (θ v).mono (Ctx.le_insert hu.root T) from if_neg hvr,
      SubE.comp_mono (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen (Ctx.le_insert hu.root T)
        hle _ _ _
        (fun w _ hw' => by
          rw [Subst.single_at_ne (Ctx.ref_rt_ne hu hw'), Subst.at_idRen]
          rfl)
        (hθ v U hlp hv'),
      SubE.comp_idRen]
    exact .refl _

/-- ⭐Instantiating the weakened `θ.under`-body at the η-expanded eigenvariable is `toFree`. -/
theorem WFF.instantiate_toFree {σ : Signature} {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d)
    (hΔ : Δ.SlotsFrom 0) (u : ℕ) (hu : Δ.RootFresh (.free u)) (T : VarType)
    (hs : (Δ.insert (.free u) T).SlotsFrom 0) (ψ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) :
    WFF.instantiate hs (Term.eta (.root (.free u)) T (Ctx.ref_insert_root Δ _ T))
        (WFF.mono ((Ctx.le_insert hu.root T).insert (.bnd 0) T)
          (WFF.subst (VarSymb.shiftSlot ι d 0) (θ.under d 0 T hΔ.root)
            (Subst.ok_under hθ T hΔ.root) (Subst.coh_under hθ hc hΓ T hΔ.root) (hΓ.insert T)
            (hΔ.insert T) ψ)) =
      WFF.subst (VarSymb.slotToFree ι d u) (θ.toFree d u T hu.root)
        (Subst.ok_toFree hθ T hu.root) (Subst.coh_toFree hθ hc hΓ T hu.root) (hΓ.insert T)
        (hΔ.insertFree u T) ψ := by
  have hle : (Δ.insert (.bnd 0) T).Le ((Δ.insert (.free u) T).insert (.bnd 0) T) :=
    (Ctx.le_insert hu.root T).insert (.bnd 0) T
  refine (WFF.subst_mono hle _ _ _ (hΔ.insert T) (hs.insert T) hs _).trans ?_
  refine WFF.subst_comp _ _ _ _ _ _ _ _ _ _ _ _ ?_ ψ
    (Subst.simHomes_comp_id _ _ (fun hU => hc.home hU) rfl (fun _ => HEq.rfl) fun _ => HEq.rfl)
  refine Subst.sim_of ?_ fun hO y X hy => ?_
  swap
  · change Γ.wit y = some X at hy
    refine Eq.mpr (congrArg (WitE.Sim X _) (WitE.comp_mono (Subst.idRen Δ) Subst.ok_idRen
      Subst.coh_idRen hO (Ctx.le_insert hΔ.root T) (Ctx.le_insert hu.root T)
      (Subst.single (.bnd 0) (.tm (Term.eta (σ := σ) (.root (.free u)) T
        (Ctx.ref_insert_root Δ _ T))))
      (Subst.Ok.restrict (Subst.ok_single (Ctx.Le.refl _) rfl) hle)
      (Subst.Coh.restrict (Subst.coh_single (hs.rootFresh le_rfl) (Ctx.Le.refl _) rfl) hle)
      (fun w _ hw' => by
        rw [Subst.single_at_ne (Ctx.ref_rt_ne (hΔ.rootFresh le_rfl) hw'), Subst.at_idRen]
        rfl)
      (fun _ _ _ => rfl) (hθ.wit hO y X hy))) ?_
    rw [WitE.comp_idRen hO (hθ.wit hO y X hy)]
    exact .refl _
  intro v U hlp hv
  by_cases hvr : v = .root (.bnd d)
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    rw [show θ.toFree d u T hu.root (.root (.bnd d)) = .ren (.root (.free u)) from
      if_pos (e := (θ (.root (.bnd d))).mono (Ctx.le_insert hu.root T)) rfl]
    change SubE.Sim T _ ((θ.under d 0 T hΔ.root (.root (.bnd d))).comp _ _ _)
    rw [show θ.under d 0 T hΔ.root (.root (.bnd d)) = .ren (.root (.bnd 0)) from
      if_pos (e := (θ (.root (.bnd d))).mono (Ctx.le_insert hΔ.root T)) rfl]
    change SubE.Sim T _ (Subst.single (.bnd 0)
      (.tm (Term.eta (σ := σ) (.root (.free u)) T (Ctx.ref_insert_root Δ _ T))) (.root (.bnd 0)))
    rw [show Subst.single (.bnd 0)
      (SubE.tm (Term.eta (σ := σ) (.root (.free u)) T (Ctx.ref_insert_root Δ _ T)))
      (.root (.bnd 0)) =
        SubE.tm (Term.eta (σ := σ) (.root (.free u)) T (Ctx.ref_insert_root Δ _ T))
      from if_pos (c := VarSymb.root (.bnd 0) = .root (.bnd 0))
        (t := SubE.tm (Term.eta (σ := σ) (.root (.free u)) T (Ctx.ref_insert_root Δ _ T)))
        (e := SubE.ren (.root (.bnd 0))) rfl]
    exact .ren_eta _ _
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [show θ.toFree d u T hu.root v = (θ v).mono (Ctx.le_insert hu.root T) from if_neg hvr]
    change SubE.Sim U _ ((θ.under d 0 T hΔ.root v).comp _ _ _)
    rw [show θ.under d 0 T hΔ.root v = (θ v).mono (Ctx.le_insert hΔ.root T) from if_neg hvr,
      SubE.comp_mono (Subst.idRen Δ) Subst.ok_idRen Subst.coh_idRen (Ctx.le_insert hΔ.root T)
        (Ctx.le_insert hu.root T) _ _ _
        (fun w _ hw' => by
          rw [Subst.single_at_ne (Ctx.ref_rt_ne (hΔ.rootFresh le_rfl) hw'), Subst.at_idRen]
          rfl)
        (hθ v U hlp hv'),
      SubE.comp_idRen]
    exact .refl _

end V12M
