import QML.QML_v12m_RetUnliftC
import QML.QML_v12m_BCompNamed

/-!
# QML v12m — strong B on S5: `Back` at the own arrow, in a canonical world

The canonical-model half of `QML_v12m_RetUnliftC` (whose derivations are in the proof library).
-/

namespace V12M

variable [ModalSys] {σ : Signature}

open BArrow

section Leg

variable {A : VarType}


/-- ⭐**`Back` at the own arrow** (`back_here`), in a world: a plain carrier read here twice is
    interchangeable with its value, at every later stage. -/
theorem BWorld.back_here_rel (w : BWorld σ) (hS : ModalSys.BStrong = true)
    (hT : ModalSys.T = true) {i : ℕ} {a₀ : Ann A} (bd : Term σ (w.ctx i).boxIn.boxIn A a₀)
    {a : Ann A} (t : Term σ (w.ctx i) A a)
    (hmem : WFF.back hS .nec (Term.boxtm (Term.boxtm bd)) t ∈ w.M i) :
    Canon.DTerm.Rel (S := w.sys) (T := w.T)
      ⟨i, _, Term.collapse (Ctx.collapses_boxIn_self hT _)
        (Term.collapse (Ctx.collapses_boxIn_self hT _) bd)⟩ ⟨i, a, t⟩ := by
  intro j hj hj' χ
  have hm := w.sub hj _ hmem
  have key : ∀ φ : WFF σ ((w.ctx j).insert (.bnd 0) A) 1,
      WFF.instantiate Ctx.NoSlots.slots (Term.mono (w.le hj) t) φ ∈ w.M j →
      WFF.instantiate Ctx.NoSlots.slots (Term.mono (w.le hj)
        (Term.collapse (Ctx.collapses_boxIn_self hT _)
          (Term.collapse (Ctx.collapses_boxIn_self hT _) bd))) φ ∈ w.M j := by
    intro φ hφ
    have h := BWorld.mem_of_provable (Δ := [_, _]) (fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hψ
        · exact hm
        · rw [List.mem_singleton.mp hψ]; exact hφ)
      ⟨Proof.back_here hS hT (Term.mono (w.le hj).boxIn.boxIn bd)
        (Term.mono (w.le hj) t) φ (Proof.lookup List.mem_cons_self)
        (Proof.lookup (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    rwa [Term.collapse_mono (Ctx.collapses_boxIn_self hT (w.ctx i).boxIn)
        (Ctx.collapses_boxIn_self hT (w.ctx j).boxIn) (w.le hj).boxIn.boxIn
        (w.le hj).boxIn,
      Term.collapse_mono (Ctx.collapses_boxIn_self hT (w.ctx i))
        (Ctx.collapses_boxIn_self hT (w.ctx j)) (w.le hj).boxIn (w.le hj)] at h
  change WFF.instantiate _ (Term.mono (w.le hj) _) χ ∈ w.M j ↔
    WFF.instantiate _ (Term.mono (w.le hj') t) χ ∈ w.M j
  refine ⟨fun h => ?_, key χ⟩
  by_contra hn
  exact (w.mcs j).neg_mem_iff.mp (key χ.neg ((w.mcs j).neg_mem_iff.mpr hn)) h

end Leg

end V12M
