import QML.QML_v14_SeqND
import QML.QML_v14_Full

/-!
# QML v14 — tree sequents are sound

As V13's `QML_v13_SeqSound`.  ⭐Through natural deduction (`Der.Raw.toND`) and its soundness in every
full model (`Proof.sound`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Soundness of raw derivations whose formulas lie within the sequent's tree. -/
theorem Der.Raw.sound {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ)
    (hΔ : HypsIn Δ C)
    (hΘ : HypsIn Θ C) {M : Model σ} (hM : M.Full) (hO : M.Onto) (η : Env M) (hη : η.Fits C.tree)
    (hs : ∀ x ∈ Δ, sat η x.2) : ∃ x ∈ Θ, sat η x.2 := by
  by_contra hn
  refine (d.toND hΔ hΘ).sound hM hO η hη (fun x hx => (Der.Raw.hypsIn hΔ hΘ x hx).tree)
    (fun x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact fun h => hn ⟨y, hy, h⟩

/-- ⭐⭐**Tree sequents are sound**: in a full model, an environment fitting the tree that satisfies
    every formula on the left satisfies one on the right. -/
theorem Der.sound {k : Bool} {C : Ctx} {Δ Θ : List (HypAt σ C)} (d : Der σ k C Δ Θ) {M : Model σ}
    (hM : M.Full) (hO : M.Onto) (η : Env M) (hη : η.Fits C.tree) (hs : ∀ x ∈ Δ, sat η x.fml) :
    ∃ x ∈ Θ, sat η x.fml := by
  obtain ⟨_, hx, h⟩ := Der.Raw.sound d (HypsIn.toHyp Δ) (HypsIn.toHyp Θ) hM hO η hη fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hs y hy
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨y, hy, h⟩

/-- ⭐**The empty sequent at the root has no derivation.** -/
theorem Der.Raw.consistent {k : Bool} : ¬ Nonempty (Der.Raw σ k Ctx.root [] []) := fun ⟨d⟩ =>
  Proof.Raw.consistent ⟨d.toND (fun _ h => by cases h) (fun _ h => by cases h)⟩

end V14
