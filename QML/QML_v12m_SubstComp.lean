import QML.QML_v12m_SubstCongr

/-!
# QML v12m — substituting into weakened formulas

* `mono_mono`, `mono_refl`: weakening twice, weakening along `Γ ≤ Γ`.
* `collapse_mono`: collapsing commutes with weakening.
* `SubE.proj_mono` / `unbox_mono` / `diaBody_mono`: entry operations commute with weakening.
* `subst_mono`: substituting into a weakened formula is substituting into the formula.
-/

namespace V12M

variable [ModalSys]

/-! ## Weakening twice -/

mutual
  theorem Func.mono_refl {σ : Signature} {Γ : Ctx} (h : Γ.Le Γ) :
      {n : ℕ} → (f : Func σ Γ n) → Func.mono h f = f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.mono h g) (Term.mono h t) = _
        rw [Func.mono_refl h g, Term.mono_refl h t]
    termination_by structural _ f => f

  theorem Term.mono_refl {σ : Signature} {Γ : Ctx} (h : Γ.Le Γ) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) → Term.mono h t = t
    | _, _, .var _ _ => rfl
    | _, _, .func f => by
        change Term.func (Func.mono h f) = _
        rw [Func.mono_refl h f]
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change Term.pair (Term.mono h s) (Term.mono h t) = _
        rw [Term.mono_refl h s, Term.mono_refl h t]
    | _, _, .boxtm t => by
        change Term.boxtm (Term.mono h.boxIn t) = _
        rw [Term.mono_refl h.boxIn t]
    | _, _, .diatm x _ t => by
        change Term.diatm x _ (Term.mono (h.diaIn x) t) = _
        rw [Term.mono_refl (h.diaIn x) t]
    termination_by structural _ _ t => t
end

/-! ## Shifting commutes with weakening -/

mutual
  theorem Func.shift_mono {σ : Signature} {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx}
      (h : Ctx.Shifts k Γ₁ Γ₂) (h' : Ctx.Shifts k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁')
      (l₂ : Γ₂.Le Γ₂') :
      {n : ℕ} → (f : Func σ Γ₁ n) →
      Func.shift h' (Func.mono l₁ f) = Func.mono l₂ (Func.shift h f)
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.shift h' (Func.mono l₁ g)) (Term.shift h' (Term.mono l₁ t)) = _
        rw [Func.shift_mono h h' l₁ l₂ g, Term.shift_mono h h' l₁ l₂ t]
        rfl
    termination_by structural _ f => f

  theorem Term.shift_mono {σ : Signature} {k : ℕ} {Γ₁ Γ₂ Γ₁' Γ₂' : Ctx}
      (h : Ctx.Shifts k Γ₁ Γ₂) (h' : Ctx.Shifts k Γ₁' Γ₂') (l₁ : Γ₁.Le Γ₁')
      (l₂ : Γ₂.Le Γ₂') :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      Term.shift h' (Term.mono l₁ t) = Term.mono l₂ (Term.shift h t)
    | _, _, .var _ _ => rfl
    | _, _, .func f => by
        change Term.func (Func.shift h' (Func.mono l₁ f)) = _
        rw [Func.shift_mono h h' l₁ l₂ f]
        rfl
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change Term.pair (Term.shift h' (Term.mono l₁ s)) (Term.shift h' (Term.mono l₁ t)) = _
        rw [Term.shift_mono h h' l₁ l₂ s, Term.shift_mono h h' l₁ l₂ t]
        rfl
    | _, _, .boxtm t => by
        change Term.boxtm (Term.shift h'.boxIn (Term.mono l₁.boxIn t)) = _
        rw [Term.shift_mono h.boxIn h'.boxIn l₁.boxIn l₂.boxIn t]
        rfl
    | _, _, .diatm x _ t => by
        change Term.diatm _ _ (Term.shift (h'.diaIn x) (Term.mono (l₁.diaIn x) t)) = _
        rw [Term.shift_mono (h.diaIn x) (h'.diaIn x) (l₁.diaIn x) (l₂.diaIn _) t]
        rfl
    termination_by structural _ _ t => t
end

namespace SubE

variable {σ : Signature}

theorem unbox_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') :
    ∀ (e : SubE σ Δ), (e.mono h).unbox = e.unbox.mono h.boxIn
  | .hide => rfl
  | .ren _ => rfl
  | .tm t => by cases t <;> rfl

theorem keepE_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') :
    ∀ (e : SubE σ Δ), (e.mono h).keepE = e.keepE.mono h.boxIn
  | .hide => rfl
  | .ren _ => rfl
  | .tm t => by
      cases t with
      | boxtm t =>
          change (SubE.tm (Term.boxtm (Term.mono h.boxIn t))).keepE =
            ((SubE.tm (Term.boxtm t)).keepE).mono h.boxIn
          by_cases hF : ModalSys.Four = true
          · rw [keepE_tm _ hF, keepE_tm _ hF]
            exact congrArg (fun s => SubE.tm (Term.boxtm s))
              (Term.shift_mono _ _ h.boxIn h.boxIn.boxIn t)
          · rw [show (SubE.tm (Term.boxtm (Term.mono h.boxIn t)) : SubE σ Δ').keepE = .hide from
                dif_neg hF,
              show (SubE.tm (Term.boxtm t) : SubE σ Δ).keepE = .hide from dif_neg hF]
            rfl
      | diatm y hy t =>
          change (SubE.tm (Term.diatm y _ (Term.mono (h.diaIn y) t))).keepE =
            ((SubE.tm (Term.diatm y hy t)).keepE).mono h.boxIn
          by_cases hK : ModalSys.Four = true
          · rw [keepE_dia _ _ _ hK, keepE_dia _ _ _ hK]
            exact congrArg (fun s => SubE.tm (Term.diatm _ _ s))
              (Term.shift_mono _ _ (h.diaIn y) (h.boxIn.diaIn _) t)
          · rw [keepE_dia_off _ _ _ hK, keepE_dia_off _ _ _ hK]
            rfl
      | _ => rfl

theorem keptAt_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') (hk : ModalSys.keepOpt = true) (ιx : VarSymb)
    (e : SubE σ Δ) : (e.mono h).keptAt hk ιx = (e.keptAt hk ιx).mono (h.diaIn ιx) := by
  unfold SubE.keptAt
  rw [keepE_mono, ← SubE.atBody_mono, SubE.mono_mono, SubE.mono_mono]

theorem diaBody_mono {Δ Δ' : Ctx} (h : Δ.Le Δ') (ιx : VarSymb) :
    ∀ (e : SubE σ Δ), (e.mono h).diaBody ιx = (e.diaBody ιx).mono (h.diaIn ιx)
  | .hide => rfl
  | .ren _ => rfl
  | .tm (.diatm y hy u) => by
      by_cases hyx : y = ιx
      · subst hyx
        rw [show (SubE.mono h (SubE.tm (Term.diatm y hy u))).diaBody y =
            SubE.tm (Term.mono (Ctx.Le.refl _) (Term.mono (h.diaIn y) u)) from dif_pos rfl,
          show (SubE.tm (Term.diatm y hy u) : SubE σ Δ).diaBody y =
            SubE.tm (Term.mono (Ctx.Le.refl _) u) from dif_pos rfl]
        exact congrArg SubE.tm ((Term.mono_mono _ _ u).trans (Term.mono_mono _ _ u).symm)
      · rw [show (SubE.mono h (SubE.tm (Term.diatm y hy u))).diaBody ιx = SubE.hide from
            dif_neg hyx,
          show (SubE.tm (Term.diatm y hy u) : SubE σ Δ).diaBody ιx = SubE.hide from dif_neg hyx]
        rfl
  | .tm (.var _ _) => rfl
  | .tm (.func _) => rfl
  | .tm .unit => rfl
  | .tm (.pair _ _) => rfl
  | .tm (.boxtm _) => rfl

end SubE

/-! ## Substituting into a weakened formula -/

theorem Subst.Ok.restrict {σ : Signature} {Γ Γ' Δ : Ctx} {θ : Subst σ Δ} (hθ : Subst.Ok Γ' θ)
    (h : Γ.Le Γ') : Subst.Ok Γ θ :=
  ⟨fun v T hlp hv => hθ v T hlp (h v T hv),
    fun hO y X hy => hθ.wit hO y X (h.wit y X hy)⟩

theorem Subst.CohL.restrict {σ : Signature} {ι : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
    {θ : Subst σ Δ} (hc : Subst.CohL ι Γ' θ) (h : Γ.Le Γ') : Subst.CohL ι Γ θ :=
  ⟨fun v T hv p _ => hc.ty v T (h.ref hv) p (by up_free),
    fun hO y X hy p hp _ => hc.wit hO y X (h.wit y X hy) p hp (by up_free),
    fun hO y X z hy hyd hz => hc.opened hO y X z (h.wit y X hy) (h _ _ hyd) hz,
    fun hO y X z hy hyd hz => hc.openedTo hO y X z (h.wit y X hy) (h _ _ hyd) hz,
    fun y X z hy hyd hz => hc.openedT y X z (h.witT hy) (h _ _ hyd) hz,
    fun y X z hy hyd hz => hc.openedToT y X z (h.witT hy) (h _ _ hyd) hz⟩

/-- ⭐**Homes that fit, fit included homes**: level by level, a level that fits a home fits a
    smaller one (`Ok`, `CohL` restricted). -/
theorem Subst.homesFitC_restrict {σ : Signature} : (G G' : Ctx) → Ctx.HomeIncl G (some G') →
    {o : Option Ctx} → (st : SubstStack σ o) → Subst.HomesFitC G' o st → Subst.HomesFitC G o st
  | G, _, _, none, _, _ => by rcases G with ⟨_, _, _, _, _ | _, _⟩ <;> trivial
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, none, _⟩, h, some ⟨_, _, _, _, _, _⟩, st, hf => by
      revert hf
      simp only [Subst.HomesFitC]
      generalize st.top = t
      cases t with
      | none => exact fun _ => trivial
      | some l =>
          exact fun ⟨ι', ho, hc⟩ => ⟨ι', ho.restrict h.toLe, hc.restrict h.toLe⟩
  | ⟨_, _, _, _, none, _⟩, ⟨_, _, _, _, some _, _⟩, h, some ⟨_, _, _, _, _, _⟩, st, hf => by
      revert hf
      simp only [Subst.HomesFitC]
      generalize st.top = t
      cases t with
      | none => exact fun _ => trivial
      | some l =>
          exact fun ⟨⟨ι', ho, hc⟩, _⟩ => ⟨ι', ho.restrict h.toLe, hc.restrict h.toLe⟩
  | ⟨_, _, _, _, some _, _⟩, ⟨_, _, _, _, none, _⟩, h, some _, _, _ =>
      (Ctx.HomeIncl.none_false _ (Ctx.HomeIncl.some_iff.mp h).2.2).elim
  | ⟨_, _, _, _, some G₀, _⟩, ⟨_, _, _, _, some G₀', _⟩, h, some ⟨_, _, _, _, oH, _⟩, st, hf => by
      have h₀ : Ctx.HomeIncl G₀ (some G₀') := (Ctx.HomeIncl.some_iff.mp h).2.2
      revert hf
      simp only [Subst.HomesFitC]
      generalize st.top = t
      cases t with
      | none => exact fun _ => trivial
      | some l =>
          exact fun ⟨⟨ι', ho, hc⟩, hr⟩ => ⟨⟨ι', ho.restrict h.toLe, hc.restrict h.toLe⟩,
            Subst.homesFitC_restrict G₀ G₀' h₀ _ hr⟩
termination_by structural G => G

/-- Homes that fit a source fit a smaller one. -/
theorem Subst.HomesFit.restrict {σ : Signature} {Γ Γ' Δ : Ctx} {θ : Subst σ Δ}
    (hf : Subst.HomesFit Γ' θ) (h : Γ.Le Γ') : Subst.HomesFit Γ θ := by
  intro hU
  have hr := h.home hU
  have hf' := hf hU
  unfold Ctx.HomeRel at hr
  revert hr hf'
  cases Γ.home with
  | none => intro _ _; trivial
  | some G =>
      cases Γ'.home with
      | none => intro hr; exact (Ctx.HomeIncl.none_false _ hr).elim
      | some G' => intro hr hf'; exact Subst.homesFitC_restrict G G' hr _ hf'

theorem Subst.Coh.restrict {σ : Signature} {ι : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
    {θ : Subst σ Δ} (hc : Subst.Coh ι Γ' θ) (h : Γ.Le Γ') : Subst.Coh ι Γ θ where
  toCohL := hc.toCohL.restrict h
  home := hc.home.restrict h

mutual
  theorem Func.subst_mono {σ : Signature} {ι : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
      (h : Γ.Le Γ') (θ : Subst σ Δ) (hθ : Subst.Ok Γ' θ) (hc : Subst.Coh ι Γ' θ) :
      {n : ℕ} → (f : Func σ Γ n) →
      Func.subst ι θ hθ hc (Func.mono h f) = Func.subst ι θ (hθ.restrict h) (hc.restrict h) f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.subst ι θ hθ hc (Func.mono h g))
          (Term.subst ι θ hθ hc (Term.mono h t)) = _
        rw [Func.subst_mono h θ hθ hc g, Term.subst_mono h θ hθ hc t]
        rfl
    termination_by structural _ f => f

  theorem Term.subst_mono {σ : Signature} {ι : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
      (h : Γ.Le Γ') (θ : Subst σ Δ) (hθ : Subst.Ok Γ' θ) (hc : Subst.Coh ι Γ' θ) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ T a) →
      Term.subst ι θ hθ hc (Term.mono h t) = Term.subst ι θ (hθ.restrict h) (hc.restrict h) t
    | _, _, .var _ _ => rfl
    | _, _, .func f => by
        change Term.func (Func.subst ι θ hθ hc (Func.mono h f)) = _
        rw [Func.subst_mono h θ hθ hc f]
        rfl
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change Term.pair (Term.subst ι θ hθ hc (Term.mono h s))
          (Term.subst ι θ hθ hc (Term.mono h t)) = _
        rw [Term.subst_mono h θ hθ hc s, Term.subst_mono h θ hθ hc t]
        rfl
    | _, _, .boxtm t =>
        congrArg Term.boxtm
          (Term.subst_mono h.boxIn θ.box (Subst.ok_box hθ) (Subst.coh_box hθ hc) t)
    | _, _, .diatm x hx t =>
        have hx' : ∃ X, Γ'.ref x = some (.VTypeDia X) := hx.imp fun _ hX => h.ref hX
        congrArg (Term.diatm (ι x) _)
          (Term.subst_mono (h.diaIn x) (θ.dia x (ι x))
            (Subst.ok_dia hθ hx' (hx'.elim fun _ hX => hc x _ hX [] (by up_free)))
                (Subst.coh_dia hθ hc hx') t)
    termination_by structural _ _ t => t
end

theorem Rel.subst_mono {σ : Signature} {ι : VarSymb → VarSymb} {Γ Γ' Δ : Ctx}
    (h : Γ.Le Γ') (θ : Subst σ Δ) (hθ : Subst.Ok Γ' θ) (hc : Subst.Coh ι Γ' θ) :
    {n : ℕ} → (ρ : Rel σ Γ n) →
    Rel.subst ι θ hθ hc (Rel.mono h ρ) = Rel.subst ι θ (hθ.restrict h) (hc.restrict h) ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      change Rel.eval (Rel.subst ι θ hθ hc (Rel.mono h ρ))
        (Term.subst ι θ hθ hc (Term.mono h t)) = _
      rw [Rel.subst_mono h θ hθ hc ρ, Term.subst_mono h θ hθ hc t]
      rfl

end V12M
