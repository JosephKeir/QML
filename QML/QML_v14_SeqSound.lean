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

/-- Soundness, for hypotheses at their own contexts. -/
theorem Proof.Img.sound {M : Model σ} (hM : M.Full) (hO : M.Laws) {Γ : Ctx} {H : List (Hyp σ)}
    {φ : WFF σ Γ}
    {hin : HypsIn H Γ} (p : Proof.Img σ Γ H φ hin) (η : Env M) (hη : η.Fits Γ.tree)
    (hH : ∀ x ∈ H, sat η x.2) : sat η φ := by
  refine Pf.sound hM hO p η hη fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.mp hx
  exact (sat_wk (Ctx.inc_on (hin y hy)) y.2 η).mpr (hH y hy)

/-- Soundness of raw derivations whose formulas lie within the sequent's tree. -/
theorem Der.Raw.sound {k : Bool} {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ)
    (hΔ : HypsIn Δ C)
    (hΘ : HypsIn Θ C) {M : Model σ} (hM : M.Full) (hO : M.Laws) (η : Env M) (hη : η.Fits C.tree)
    (hs : ∀ x ∈ Δ, sat η x.2) : ∃ x ∈ Θ, sat η x.2 := by
  by_contra hn
  refine (d.toND hΔ hΘ).sound hM hO η hη (fun x hx => ?_)
  rcases List.mem_append.mp hx with hx | hx
  · exact hs x hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact fun h => hn ⟨y, hy, h⟩

/-- ⭐⭐**Tree sequents are sound**: in a full model, an environment fitting the tree that satisfies
    every formula on the left satisfies one on the right. -/
theorem Der.sound {k : Bool} {C : Ctx} {Δ Θ : List (HypAt σ C)} (d : Der σ k C Δ Θ) {M : Model σ}
    (hM : M.Full) (hO : M.Laws) (η : Env M) (hη : η.Fits C.tree) (hs : ∀ x ∈ Δ, sat η x.fml) :
    ∃ x ∈ Θ, sat η x.fml := by
  obtain ⟨_, hx, h⟩ := Der.Raw.sound d (HypsIn.toHyp Δ) (HypsIn.toHyp Θ) hM hO η hη fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hs y hy
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact ⟨y, hy, h⟩

/-- ⭐**The empty sequent at the root has no derivation.** -/
theorem Der.Raw.consistent {k : Bool} : ¬ Nonempty (Der.Raw σ k Ctx.root [] []) := fun ⟨d⟩ =>
  Proof.consistent ⟨d.toND (fun _ h => by cases h) (fun _ h => by cases h)⟩

end V14
