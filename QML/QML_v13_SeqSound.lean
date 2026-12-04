import QML.QML_v13_SeqND
import QML.QML_v13_Full

/-!
# QML v13 — tree sequents are sound

Spec §5.19.  ⭐Through natural deduction (`Der.toND`) and its soundness in every model
(`Proof.sound_model`).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- ⭐⭐**Tree sequents are sound**: an environment fitting the tree that satisfies every formula
    on the left satisfies one on the right. -/
theorem Der.sound {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ) (hΔ : HypsIn Δ C)
    (hΘ : HypsIn Θ C) (M : Model.{u} σ) (η : Env M) (hη : η.Fits C.tree)
    (hs : ∀ x ∈ Δ, sat η x.2) : ∃ x ∈ Θ, sat η x.2 := by
  by_contra hn
  refine (d.toND hΔ hΘ).sound_model M η hη (fun x hx => (Der.hypsIn hΔ hΘ x hx).tree)
    (fun x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact fun h => hn ⟨y, hy, h⟩

end V13
