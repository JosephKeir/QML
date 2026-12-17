import QML.QML_v14_Completeness

/-!
# QML v14 — strong D, derived

V13's strong D (`∃o : ◇𝟙. ◇_o ⊤`, some possible object has a nonempty extent; `WFF.dStrong`)
was an axiom of its own behind the flag `DStrongW`.  V14 retires the flag: D's strong laws are
its rows (`docs/v14-plan.md` §8 item 3), `onto`/`inj` at kind `ser`, and strong D is the dia
onto row read at `𝟙` (`Proof.dStrong`), derived semantically, through completeness: the row's
model condition (`Model.Onto.diaD`) gives, at some successor of the focus's world, a `◇𝟙` object
at the focus with a content there.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Strong D holds in every model of D's dia onto row. -/
theorem Model.sat_dStrong_of {M : Model.{u} σ} (hO : M.Onto) (hD : ModalSys.D = true)
    (hs : ModalSys.onto .dia .ser = true) {Γ : Ctx} {η : Env M} (hη : η.Fits Γ.tree) :
    sat η (WFF.dStrong (σ := σ) Γ) := by
  obtain ⟨v, -, P⟩ := hO.diaD hD hs Γ.toView .unit (η.wsem η.ρ₀) hη.arrowW
    (.dia fun _ _ _ => .unit)
  obtain ⟨p, h, -⟩ := P PUnit.unit
  exact (Model.sat_dStrong η).mpr ⟨p, v, h⟩

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐**Strong D, derived**: with D's dia onto row on, some possible object has a nonempty extent,
    `∃o : ◇𝟙. ◇_o ⊤`, in every context. -/
theorem Proof.dStrong (hD : ModalSys.D = true) (hs : ModalSys.onto .dia .ser = true)
    (Γ : Ctx) : Nonempty (Proof σ Γ [] (WFF.dStrong Γ)) :=
  completeness fun _ _ hO _ hη => Model.sat_dStrong_of hO hD hs hη

end V14
