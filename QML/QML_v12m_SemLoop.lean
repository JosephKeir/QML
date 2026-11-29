import QML.QML_v12m_SemUpNameW

/-!
# QML v12m — the loop rule, semantically (docs §12.76)

`Proof.loop`: the loop successor, the home entered back from here along the stack's own arrows
`(r, a)`, satisfies every `□`-hypothesis, the home's closed facts and every round-trip clause
`WFF.loopRT`; what it says of here (`⇑φ°`) holds here.

* `Env.eq_of_val`, ⭐`sat_mono_closed`: a formula over a small home-less context without witnesses
  reads the same at any two points of one world agreeing on its objects.
* ⭐`sat_loopRT`, ⭐`sat_loop`.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## Closed formulas -/

/-- Over a home-less context without witnesses, an environment is its objects. -/
theorem Env.eq_of_val {S : Ctx} (hS : S.home = none) (hw : ∀ y, S.wit y = none) {w : M.frame.W}
    {e₁ e₂ : M.Env S w} (hv : ∀ v T h, e₁ v T h = e₂ v T h) : e₁ = e₂ := by
  obtain ⟨v₁, w₁, o₁, u₁⟩ := e₁
  obtain ⟨v₂, w₂, o₂, u₂⟩ := e₂
  have e₁ : v₁ = v₂ := funext fun v => funext fun T => funext fun h => hv v T h
  subst e₁
  have e₂ : w₁ = w₂ := funext fun y => funext fun X => funext fun h => by
    rw [hw y] at h
    cases h
  subst e₂
  have key : ∀ (a b : M.frame.Stack S.home w), a = b := by
    rw [hS]
    intro _ _
    rfl
  have e₃ : u₁ = u₂ := funext fun hU => key _ _
  subst e₃
  rfl

/-- ⭐**A closed formula reads the same at two points of one world** agreeing on its objects: over
    a home-less context without witnesses it reads no stack and no witness. -/
theorem sat_mono_closed {S Γ₁ Γ₂ : Ctx} {d : ℕ} (hS : S.home = none) (hw : ∀ y, S.wit y = none)
    (h₁ : S.Le Γ₁) (h₂ : S.Le Γ₂) {w : M.frame.W} (e₁ : M.Env Γ₁ w) (e₂ : M.Env Γ₂ w)
    (hv : ∀ v T (h : S v = some T), e₁ v T (h₁ v T h) = e₂ v T (h₂ v T h)) (φ : WFF σ S d) :
    M.sat e₁ (WFF.mono h₁ φ) ↔ M.sat e₂ (WFF.mono h₂ φ) := by
  rw [sat_mono (Env.agree_restrict h₁ e₁) φ (fun _ _ _ _ => rfl) (fun _ => rfl),
    sat_mono (Env.agree_restrict h₂ e₂) φ (fun _ _ _ _ => rfl) (fun _ => rfl),
    Env.eq_of_val hS hw (e₁ := e₁.restrict h₁) (e₂ := e₂.restrict h₂) (fun v T h => hv v T h)]

/-! ## The loop successor -/

theorem sat_up_of_view {Γ : Ctx} {d : ℕ} {w : M.frame.W} (env : M.Env Γ w)
    (hU : ModalSys.upOn = true) (hh : Γ.home.isSome = true) (φ : WFF σ Γ.up d)
    {P : (w₀ : M.frame.W) × M.Env Γ.up w₀} (hP : env.upView hU = some P) :
    M.sat env (.up hU hh φ) ↔ M.sat P.2 φ := by
  rw [sat_up, hP]
  rfl

/-- `⇑`'s view of a push is the pushing environment, one level out. -/
theorem Env.upView_boxPush {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (hU : ModalSys.upOn = true) (w' : M.frame.Acc w) (c : M.frame.Back w') :
    (env.boxPush w' c).upView hU =
      some ⟨w, (env.boxPush w' c).upEnvOf (env.boxHome w' (c hU)) (env.up hU)⟩ := by
  change (env.boxPush w' c).upPair (Frame.Stack.push (env.boxHome w' (c hU)) (env.up hU)) = _
  rw [Env.upPair_push]
  rfl

/-- ⭐**The loop successor** (docs §12.76): at a context with a genuine home, the home entered back
    from here along the stack's arrow back `r` (and back along its arrow in `a`) satisfies the
    home's closed facts and every round-trip clause. -/
theorem sat_loop {Γ : Ctx} [Γ.NoSlots] [Γ.HomeSlotsI 0] (hU : ModalSys.upOn = true)
    (hh : Γ.home.isSome = true) {w : M.frame.W} (env : M.Env Γ w) (hnp : Γ.NoProjLast)
    (hup : Γ.HomesNPL ∧ StackOT (env.up hU)) (ψ : WFF σ Ctx.empty 0)
    (hψ : M.sat env (.up hU hh (ψ.mono (Ctx.empty_le _)))) :
    ∃ (w' : M.frame.Acc w) (c : M.frame.Back w'),
      M.sat (env.boxPush w' c) (ψ.mono (Ctx.empty_le _)) ∧
      ∀ A ρ, M.sat (env.boxPush w' c) (WFF.loopRT hU hh A ρ) := by
  rcases Γ with ⟨ty, wit, wd, ac, _ | H, lk⟩
  · cases hh
  have hnpH : H.HomeNPL := hup.1
  obtain ⟨d, s₀, e, ⟨-, hgen⟩, -⟩ := stackOT_top (env.up hU) hup.2
  obtain ⟨a, r, hback, -⟩ := hgen (ModalSys.B_of_upOn hU)
  have hP : env.upView hU = some ⟨d.w₀, env.upEnvOf d s₀⟩ := by
    change env.upPair (env.up hU) = _
    rw [e, Env.upPair_push]
  refine ⟨⟨d.w₀, ⟨r⟩⟩, fun _ => a, ?_, ?_⟩
  · rw [sat_up_of_view env hU hh _ hP] at hψ
    exact (sat_mono_closed rfl (fun _ => rfl) (Ctx.empty_le _) (Ctx.empty_le _)
      (env.upEnvOf d s₀) (env.boxPush ⟨d.w₀, ⟨r⟩⟩ fun _ => a) (fun _ _ h => nomatch h) ψ).mp hψ
  · intro A ρ n hl
    have hT₀ : ∀ {Δ : Ctx} {v : M.frame.W} (en : M.Env Δ v), ModalSys.T = true →
        ModalSys.Opt = true → en.OpenedT := fun _ hT' _ =>
      absurd hT' (by rw [ModalSys.noT_of_upOn hU]; decide)
    have hnpC : (Ctx.loopBody ⟨ty, wit, wd, ac, some H, lk⟩ A).NoProjLast :=
      (Ctx.noProjLast_boxIn _).insert _ _
    set Ln := (env.boxPush ⟨d.w₀, ⟨r⟩⟩ fun _ => a).extend (.bnd 0) n with hLn
    set V := Ln.upEnvOf (env.boxHome ⟨d.w₀, ⟨r⟩⟩ a) (env.up hU) with hV
    have h₁ := hl ⟨w, ⟨a⟩⟩ (fun _ => r)
    rw [sat_up_of_view _ hU rfl _ (Env.upView_boxPush _ hU _ _),
      sat_instantiate _ (Ctx.noProjLast_upFrom hnpC) _ _ _ (hT₀ _)] at h₁
    rw [sat_up_of_view Ln hU rfl _ (P := ⟨w, V⟩) (by
        change Env.upPair _ (Frame.Stack.push (env.boxHome ⟨d.w₀, ⟨r⟩⟩ a) (env.up hU)) = _
        exact Env.upPair_push _ _ _)]
    rw [sat_up_of_view V hU hh _ (P := ⟨d.w₀, V.upEnvOf d s₀⟩) (by
        change Env.upPair _ (env.up hU) = _
        rw [e]
        exact Env.upPair_push _ _ _)]
    dsimp only
    refine (sat_instantiate _ (Ctx.noProjLast_upFrom (Ctx.homeNPL_iff.mp hnpH).1) _ _ _
      (hT₀ _)).mpr ?_
    refine (sat_mono_closed rfl (fun _ => rfl) _ _ _ _ ?_ ρ).mp h₁
    intro v T hv
    have hvr : v = .root (.bnd 1) := by
      by_contra hne
      have := Ctx.insert_ne_some hv hne
      cases this
    subst hvr
    have hTA : T = A := by simpa [Ctx.insert] using hv.symm
    subst hTA
    erw [Env.extend_root, Env.extend_root]
    dsimp only
    rw [interp_eta, interp_eta, Env.ref_nonproj' _ (by decide), Env.ref_nonproj' _ (by decide)]
    rw [Env.upEnvOf_val, Env.upEnvOf_val, Env.upVal_back, Env.upVal_back, hback,
      Env.ref_nonproj' _ (by decide), Env.ref_nonproj' _ (by decide), Env.upEnvOf_val,
      Env.upVal_back]
    rfl

end Model

end V12M
