import QML.QML_v12m_TCanonName
import QML.QML_v12m_ReadName

/-!
# QML v12m — the KT tree: identity names' sentences

The world-free reading of an identity view at a name is `QML_v12m_ReadName`; here the staged
tree's identity names (`TCanon.IdName`) give its sentence.
-/

namespace V12M

-- `NoFourO` is a scope assumption (4 off with `Opt`, until 4c), asked of every declaration
set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoFourO]

namespace TCanon

variable {σ : Signature} (hT : ModalSys.T = true) (hO : ModalSys.Opt = true)

open Canon

variable {N₀ : ℕ} {hT hO}

/-- ⭐**An identity name's sentence is `nameSent`** at its stage: `x` realised here, its content
    `≡` to the name. -/
theorem IdName.nameSent_mem {w : World σ N₀} {x : VarSymb} (d : IdName hT hO w x) :
    (⟨d.i₀, nameSent hT hO ((w.L.ctx_le d.hi).ref d.hx)
      (Term.eta (.root (.free d.c)) d.A d.hc)⟩ : w.L.sys.Sentence σ) ∈ w.T := by
  have h := d.hname
  rw [instantiate_optNameT hO (w.L.ctx_le d.hi) (Ctx.witT_of hT hO d.hx)] at h
  exact h

end TCanon

end V12M
