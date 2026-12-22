import QML.QML_v14_LinKit
import QML.QML_v14_NDSeq
import QML.QML_v14_WffEq

/-!
# QML v14 — linear trees: abstracting a fresh entry

⭐`WFF.abstract`: every formula at a context with a new free root at the focus is a binder's
body at that root (`instFresh`): the root sent to the slot, then back.  The packing's `∀`s for
the premise's entries come from it (`docs/v14-plan.md` §7.2p, Stage A).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐**Abstraction**: a formula at a context with a new free root is the body of a binder,
    the root then instantiated (`instFresh`'s inverse). -/
theorem WFF.abstract {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (ψ : WFF σ (Γ.addEntry T hT)) :
    ∃ χ : WFF σ (Γ.bind T hT), χ.instFresh = ψ := by
  have hκ : (Subst.id.set Γ.newRoot (.ren (.root ⟨Γ.focus, .bnd Γ.sd⟩)) : Subst σ).OnC
      (Γ.addEntry T hT) (Γ.bind T hT) :=
    Subst.OnC.fresh hT (Γ.le_bind T hT) rfl rfl (Γ.ty_slot T hT)
  have hId : (Subst.id.set Γ.newRoot (.ren Γ.freshAddr) : Subst σ).OnC
      (Γ.addEntry T hT) (Γ.addEntry T hT) :=
    Subst.OnC.fresh hT (Γ.le_addEntry T hT) rfl rfl (Γ.ty_fresh T hT)
  refine ⟨WFF.subst hκ ψ, ?_⟩
  unfold WFF.instFresh
  refine eq_of_heq ((WFF.subst_subst' ψ hκ _ hId ?_).trans (WFF.subst_idOn ψ hId rfl ?_))
  · intro r hr
    by_cases e : r = Γ.newRoot
    · subst e
      rw [Subst.set_self, Subst.set_self]
      refine .ren _ ?_
      change _ = (Subst.inst Γ _).root _
      rw [Subst.inst_slot]
    · rw [Subst.set_ne e, Subst.set_ne e]
      refine .ren _ ?_
      change _ = (Subst.inst Γ _).root r
      have hs : r ≠ ⟨Γ.focus, .bnd Γ.sd⟩ := fun e' => by
        rcases Ctx.entry_addEntry_cases Γ T hT hr.choose_spec with ⟨h, _⟩ | h
        · exact e h
        · subst e'
          exact Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot _) Γ.focus ⟨_, h⟩
      rw [Subst.inst_ne Γ _ hs]
      rfl
  · intro r _
    by_cases e : (⟨r.pos, r.name⟩ : Root) = Γ.newRoot
    · rw [e, Subst.set_self]
    · rw [Subst.set_ne e]
      rfl

end V14
