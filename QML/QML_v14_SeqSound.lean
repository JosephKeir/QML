import QML.QML_v14_SeqND
import QML.QML_v14_Full

/-!
# QML v14 — tree sequents are sound

As V13's `QML_v13_SeqSound`.  ⭐Through natural deduction (`Der.toND`) and its soundness in every
full model (`Proof.sound`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐⭐**Tree sequents are sound**: in a full model, an environment fitting the tree that satisfies
    every formula on the left satisfies one on the right. -/
theorem Der.sound {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ) (hΔ : HypsIn Δ C)
    (hΘ : HypsIn Θ C) {M : Model σ} (hM : M.Full) (hO : M.Onto) (η : Env M) (hη : η.Fits C.tree)
    (hs : ∀ x ∈ Δ, sat η x.2) : ∃ x ∈ Θ, sat η x.2 := by
  by_contra hn
  refine (d.toND hΔ hΘ).sound hM hO η hη (fun x hx => (Der.hypsIn hΔ hΘ x hx).tree)
    (fun x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact fun h => hn ⟨y, hy, h⟩

/-- ⭐**The empty sequent at the root has no derivation.** -/
theorem Der.consistent {k : Bool} : ¬ Nonempty (Der σ k Ctx.root [] []) := fun ⟨d⟩ =>
  Proof.consistent ⟨d.toND (fun _ h => by cases h) (fun _ h => by cases h)⟩

end V14
