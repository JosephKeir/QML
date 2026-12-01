import QML.QML_v12m_SemLoop

/-!
# QML v12m — (Loop_b), the loop successor's objects are the home's, semantically

`Proof.loop_b` (docs §12.82–83): from `◇∃y∃c.(Θ ∧ □∃m.(Q(m, c.box) ∧ ⇑(m.back ≡ s°)))`, a fresh
root `p = (o, z)` at home with `Q(o, z)` and `◇∃y∃c.(Θ ∧ ⇑(c.back ≡ z°) ∧ o.box ≡ s)`.  Sound
with no law on arrows back: the premise's pair `(a, r)` reaches `x`, and `x`'s `□` at the pair
`(r, a)` reaches the home itself, where `m` lives; `o := m`, `z := c` along `r`, and the
conclusion picks `(a, r)` again.

* `Model.sat_plug_congr`: a plugged closed formula reads only the plugged value.
* ⭐`Model.sat_loopB`.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## Plugged closed formulas -/

omit [ModalSys] in
theorem Ctx.noProjLast_empty : Ctx.empty.NoProjLast := fun _ _ h => by cases h

/-- The environment a plug induces: its one object is the term's value. -/
theorem substEnv_plug_eq {Δ₁ Δ₂ : Ctx} {w : M.frame.W} (e₁ : M.Env Δ₁ w) (e₂ : M.Env Δ₂ w)
    {T : VarType} {a₁ a₂ : Ann T} (t₁ : Term σ Δ₁ T a₁) (t₂ : Term σ Δ₂ T a₂)
    (he : interp e₁ t₁ = interp e₂ t₂) :
    substEnv (Subst.single (.bnd 0) (.tm t₁)) (Subst.ok_single (Ctx.empty_le Δ₁) rfl)
        (Ctx.noProjLast_empty.insert _ T) e₁ =
      substEnv (Subst.single (.bnd 0) (.tm t₂)) (Subst.ok_single (Ctx.empty_le Δ₂) rfl)
        (Ctx.noProjLast_empty.insert _ T) e₂ := by
  refine Env.eq_of_val rfl (fun y => (Ctx.insert_wit _ _ _ y).trans (ite_self none))
    (fun v U hv => ?_)
  have hvr : v = .root (.bnd 0) := by
    by_contra hne
    have := Ctx.insert_ne_some hv hne
    cases this
  subst hvr
  have hTU : T = U := by simpa [Ctx.insert] using hv
  subst hTU
  exact (entryVal_congr e₁ (Subst.single_self (Root.bnd 0) (.tm t₁))
    (by rw [Subst.single_self]; rfl) rfl).trans
    (he.trans (entryVal_congr e₂ (Subst.single_self (Root.bnd 0) (.tm t₂))
      (by rw [Subst.single_self]; rfl) rfl).symm)

/-- ⭐**A plugged closed formula reads only the plugged value**: at two points of one world whose
    terms have the same value, it holds at both or neither. -/
theorem sat_plug_congr {Δ₁ Δ₂ : Ctx} {d₁ d₂ : ℕ} (hΔ₁ : Δ₁.SlotsFrom d₁) (hΔ₂ : Δ₂.SlotsFrom d₂)
    {w : M.frame.W} (e₁ : M.Env Δ₁ w) (e₂ : M.Env Δ₂ w) {T : VarType} {a₁ a₂ : Ann T}
    (t₁ : Term σ Δ₁ T a₁) (t₂ : Term σ Δ₂ T a₂) (he : interp e₁ t₁ = interp e₂ t₂)
    (Q : WFF σ (Ctx.empty.insert (.bnd 0) T) 1)
    (hop₁ : ModalSys.T = true → ModalSys.Opt = true → e₁.OpenedT)
    (hop₂ : ModalSys.T = true → ModalSys.Opt = true → e₂.OpenedT)
    (hg₁ : ∀ hU : ModalSys.upOn = true, StackGen (e₁.up hU))
    (hg₂ : ∀ hU : ModalSys.upOn = true, StackGen (e₂.up hU))
    (hnp₁ : ModalSys.upOn = true → Δ₁.NoProjLast ∧ Δ₁.HomesNPL)
    (hnp₂ : ModalSys.upOn = true → Δ₂.NoProjLast ∧ Δ₂.HomesNPL) :
    M.sat e₁ (WFF.plug hΔ₁ t₁ Q) ↔ M.sat e₂ (WFF.plug hΔ₂ t₂ Q) := by
  unfold WFF.plug
  rw [sat_substG _ _ _ _ _ (Ctx.noProjLast_empty.insert _ T) e₁ Q hop₁ (by tf_off) hg₁
      (fun _ => trivial) hnp₁,
    sat_substG _ _ _ _ _ (Ctx.noProjLast_empty.insert _ T) e₂ Q hop₂ (by tf_off) hg₂
      (fun _ => trivial) hnp₂,
    substEnv_plug_eq e₁ e₂ t₁ t₂ he]

/-! ## (Loop_b) -/

/-- ⭐**(Loop_b), semantically** (docs §12.82–83): the premise's successor `x`, reached by the
    pair `(a, r)`, has at its successor along `(r, a)` — the home itself — an object `m` with
    `Q(m, c.box)` and `m` along `a` equal to `s`; the fresh root takes `(m, c along r)`, and the
    conclusion's `◇` picks `(a, r)` again. -/
theorem sat_loopB {Γ : Ctx} [Γ.NoSlots] (hU : ModalSys.upOn = true) {w : M.frame.W}
    (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hup : ∀ hU : ModalSys.upOn = true, Γ.HomesNPL ∧ StackOT (env.up hU) ∧ env.Linked hU)
    {u : ℕ} (hu : Γ.RootFresh (.free u)) (B' C B : VarType) (Θ : WFF σ (Γ.loopBX B' C) 2)
    {as : Ann B} (s : Term σ (Γ.loopBX B' C) B as)
    (Q : WFF σ (Ctx.empty.insert (.bnd 0) (VarType.loopB B C)) 1)
    (h : M.sat env (WFF.loopBPre hU B' C B Θ s Q)) :
    ∃ p : M.frame.Dom (VarType.loopB B C) w,
      M.sat (env.extend (.free u) p) (WFF.loopBHyp hU u hu B' C B Θ s Q) := by
  have hO := ModalSys.Opt_of_upOn hU
  have hTo : ∀ {Δ : Ctx} {v : M.frame.W} (e : M.Env Δ v),
      ModalSys.T = true → ModalSys.Opt = true → e.OpenedT := fun _ hT _ =>
    absurd hT (by rw [ModalSys.noT_of_upOn hU]; decide)
  have hgen : StackGen (env.up hU) := stackGen_of_stackOT _ (hup hU).2.1
  refine Classical.byContradiction fun hne => h fun w₁ c₁ y cv hΦ => hne ?_
  obtain ⟨hΘ, hbox⟩ := hΦ
  set a : M.frame.R w w₁.1 := w₁.2.down with ha
  set r : M.frame.R w₁.1 w := c₁ hU with hr
  set E₂ := ((env.boxPush w₁ c₁).extend (.bnd 0) y).extend (.bnd 1) cv with hE₂
  obtain ⟨m, hQ, hlink⟩ := hbox ⟨w, ⟨r⟩⟩ (fun _ => a)
  set E₃ := (E₂.boxPush ⟨w, ⟨r⟩⟩ (fun _ => a)).extend (.bnd 2) (T := .VTypeBox B) m with hE₃
  -- the loop successor's object read back at `x` is `s` there
  have hnpX : (Γ.loopBX B' C).NoProjLast := ((Ctx.noProjLast_boxIn Γ).insert _ _).insert _ _
  have hm : M.necEval m ⟨w₁.1, ⟨a⟩⟩ = interp E₂ s := by
    rw [← Term.mono_refl (Ctx.Le.refl (Γ.loopBX B' C)) s] at hlink
    have := (sat_copyEq (C := Γ.loopBL B' C B) (H := Γ.loopBX B' C) (K := Γ.loopBX B' C) hO hU
      rfl rfl E₃ hnpX (E₂.boxHome ⟨w, ⟨r⟩⟩ a) (E₂.up hU) HEq.rfl (Ctx.ref_insert_root _ _ _) s
      (Ctx.Le.refl _) (Ctx.Le.refl _)).mp hlink
    rw [Env.boxHome_toEnv E₂ _ _ hU, Term.mono_refl] at this
    exact this
  set p₀ : M.frame.Dom (VarType.loopB B C) w := (m, M.necEval cv ⟨w, ⟨r⟩⟩) with hp₀
  refine ⟨p₀, ?_, ?_⟩
  · refine (sat_plug_congr (Ctx.loopBL_slots B' C B) (Ctx.NoSlots.slots.insertFree u _) E₃
      (env.extend (.free u) _) _ _ ?_ Q (hTo _) (hTo _) ?_ ?_ ?_ ?_).mp hQ
    · have hp : (Γ.insert (.free u) (VarType.loopB B C)).ref (.root (.free u)) =
          some (VarType.loopB B C) := Ctx.ref_insert_root _ _ _
      rw [interp_eta _ _ hp]
      refine Prod.ext ?_ ?_
      · exact (interp_eta E₃ _ _).trans ((Env.extend_root _ _ _ _).trans
          (congrArg Prod.fst (Env.extend_root env _ p₀ hp).symm))
      · refine Eq.trans ?_
          (congrArg Prod.snd (Env.extend_root env _ p₀ hp).symm)
        change interp E₃ (Term.mono _ _) = _
        rw [interp_mono (Env.agree_extend _ (Ctx.loopBX_slots B' C).boxIn.rf m), interp_eta,
          Env.ref_nonproj' _ (by decide)]
        exact congrArg (fun x => M.necEval x _) (Env.extend_root _ _ _ _)
    · exact fun hU' => Env.stackGen_boxPush E₂ ⟨w, ⟨r⟩⟩ (c := fun _ => a) hU'
        (Env.stackGen_boxPush env w₁ hU' (stackGen_of_stackOT _ (hup hU').2.1))
    · exact fun hU' => stackGen_of_stackOT _ (hup hU').2.1
    · exact fun hU' => ⟨(Ctx.noProjLast_boxIn _).insert _ _,
        Ctx.HomesNPL.boxIn hnpX (Ctx.HomesNPL.boxIn hnp (hup hU').1)⟩
    · exact fun hU' => ⟨hnp.insert _ _, (hup hU').1⟩
  · intro hall
    set E₂' := (((env.extend (.free u) p₀).boxPush w₁ c₁).extend (.bnd 0) y).extend (.bnd 1) cv
      with hE₂'
    have agE : Env.Agree (Ctx.le_loopBX_insert hu (VarType.loopB B C) B' C) E₂ E₂' :=
      Env.extend_agree (Env.extend_agree (Env.boxPush_agree (Env.agree_extend env hu p₀) w₁
        (c := c₁) (c' := c₁)) (.bnd 0) y) (.bnd 1) cv
    refine hall w₁ c₁ y cv ⟨?_, ?_, ?_⟩
    · exact (sat_mono agE Θ
        (fun _ => Env.extend_witAgree (Env.extend_witAgree
          (Env.boxPush_witAgree (Env.agree_extend env hu _) w₁) _ y) _ cv)
        (Env.extend_upAgree (Env.extend_upAgree (Env.boxPush_upAgree (Env.agree_extend env hu _)
          (fun _ _ _ _ => rfl) (Env.upAgree_extend env hu _) w₁) (.bnd 0) y) (.bnd 1) cv)).mpr hΘ
    · rw [sat_up_of_view E₂' hU rfl _ (P := ⟨w, E₂'.upEnvOf
          ((env.extend (.free u) p₀).boxHome w₁ (c₁ hU)) ((env.extend (.free u) p₀).up hU)⟩) (by
          change Env.upPair _ (Frame.Stack.push _ _) = _
          exact Env.upPair_push _ _ _),
        sat_eqH hO, interp_eta, interp_eta, Env.ref_nonproj' _ (by decide), Env.upEnvOf_val,
        Env.upVal_back]
      refine (congrArg (fun x => M.necEval x _) (Env.extend_root _ _ _ _)).trans ?_
      rw [Env.ref_snd _ ((Ctx.ref_up_loopBX_root _ B' C _).trans (Ctx.ref_insert_root _ _ _))]
      change _ = (E₂'.upVal ((env.extend (.free u) p₀).boxHome w₁ (c₁ hU))
        (VarSymb.root (.free u)).upShift (VarType.loopB B C)
        ((Ctx.ref_up_loopBX_root _ B' C _).trans (Ctx.ref_insert_root _ _ _))).2
      rw [Env.upVal_shift]
      exact congrArg Prod.snd (Env.extend_root env _ p₀ (Ctx.ref_insert_root _ _ _)).symm
    · have hs₀ := (Ctx.NoSlots.slots (Γ := Γ)).insertFree u (VarType.loopB B C)
      have a₁ := Env.agree_extend ((env.extend (.free u) p₀).boxPush w₁ c₁) hs₀.boxIn.rf y
      have a₂ := Env.agree_extend (((env.extend (.free u) p₀).boxPush w₁ c₁).extend (.bnd 0) y)
        (hs₀.boxIn.insert B').rf cv
      rw [sat_eqH hO, interp_mono agE, ← hm,
        interp_mono (fun x T hx => (a₁ x T hx).trans (a₂ x T _)), interp_eta,
        Env.ref_nonproj' _ (by decide)]
      change M.necEval ((env.extend (.free u) p₀).ref (T := .VTypeBox B)
        (.step (.root (.free u)) .fst) (Ctx.ref_fst_of (Ctx.ref_insert_root _ _ _))) w₁ = _
      rw [Env.ref_fst _ (Ctx.ref_insert_root _ _ _)]
      exact congrArg (fun x => M.necEval (Prod.fst x) w₁)
        (Env.extend_root env _ p₀ (Ctx.ref_insert_root _ _ _))

end Model

end V12M
