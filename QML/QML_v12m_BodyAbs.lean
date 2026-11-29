import QML.QML_v12m_BBackLimit
import QML.QML_v12m_BodyAbsSyntax

/-! The semantics of `WFF.bodyAbsA` (the syntax is in `QML_v12m_BodyAbsSyntax`). -/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model σ} {Γ : Ctx} [Γ.NoSlots] {w : M.frame.W}

/-- `sat_viewBody_here` at an explicit declaration `h` of the witness, as the truth lemma has it. -/
theorem sat_viewBody_here' [ModalSys.NoOpt] (env : M.Env Γ w) (hT : ModalSys.T = true) {x : VarSymb}
    (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) {Y : VarType} (h : Γ.ref x = some (.VTypeDia Y))
    {X T : VarType} {a₁ : Ann X}
    (bd : Term σ (Γ.diaIn x) X a₁) (χ : WFF σ (Γ.boxIn.insert (.bnd 0) (.VTypeProd X T)) 1)
    (hm : M.frame.reflAcc hT w ∈ (M.posEval (env.ref x h)).1)
    (e : M.frame.Dom T w) :
    M.sat ((env.diaPush x h ⟨M.frame.reflAcc hT w, hm⟩).extend (.bnd 0) e)
        (WFF.viewBody hx bd χ) ↔
      M.sat ((env.boxPush (M.frame.reflAcc hT w)).extend (T := .VTypeProd X T) (.bnd 0)
        (interp (env.diaPush x h ⟨M.frame.reflAcc hT w, hm⟩) bd, e)) χ := by
  set en := env.diaPush x h ⟨M.frame.reflAcc hT w, hm⟩
  unfold WFF.viewBody
  rw [sat_bodyRepl (Ctx.noProjLast_diaIn Γ x)]
  have hpair : interp (en.extend (.bnd 0) e)
      (Term.pair (Term.mono (Ctx.le_insert (Ctx.NoSlots.slots (Γ := Γ.diaIn x)).root T) bd)
        (Term.eta (.root (.bnd 0)) T (Ctx.ref_insert_root (Γ.diaIn x) (.bnd 0) T))) =
      ((interp en bd, e) : M.frame.Dom (.VTypeProd X T) w) := by
    change (interp _ (Term.mono _ bd), interp _ (Term.eta _ _ _)) = _
    rw [interp_mono (Env.agree_extend en (Ctx.NoSlots.slots (Γ := Γ.diaIn x)).root e),
      interp_eta]
    exact congrArg _ (Env.extend_root _ _ _ _)
  rw [hpair]
  exact sat_mono (Env.extend_agree (Env.diaPush_boxIn env h
    ⟨M.frame.reflAcc hT w, hm⟩) (.bnd 0) _) χ

end Model

end V12M
