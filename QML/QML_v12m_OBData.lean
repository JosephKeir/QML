import QML.QML_v12m_OBDescend
import QML.QML_v12m_BCanonWorld

/-!
# QML v12m — the data of OB's canonical model (docs §12.88 2 (P), E1)

`OBData` is what OB's canonical model needs from a construction, as `BData` is for B, in OA's shape
(§12.88): worlds (`BArrow.BWorld`, so stage languages, maximal consistent theories and the
Henkin properties), a symmetric accessibility, and along each arrow a stage map, an **item map**
and a **witness map** typing the source's full `□` view, with **up-local** necessity transfer and
existence for failing up-local necessities.

There are no labels: `◇_x` goes through the bridge `¬□¬◇⁰_{boxWit x}`, and `x`'s extent along an
arrow is read off its witness map (§12.88 1).  Strong B adds no fields of its own (§12.88 6); D's
link commitments will.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

/-- ⭐**The data of OB's canonical model.** -/
structure OBData (σ : Signature) where
  W : Type
  actual : W
  w : W → BWorld σ
  R : W → W → Prop
  /-- Weak B: the arrows come in pairs. -/
  symm : ∀ {s t}, R s t → R t s
  /-- The stage of the target where a stage of the source is sent. -/
  stg : W → W → ℕ → ℕ
  stg_mono : ∀ {s t}, R s t → ∀ {i i' : ℕ}, i ≤ i' → stg s t i ≤ stg s t i'
  /-- The arrow's item map and witness map. -/
  f : W → W → VarSymb → LEnt σ
  fw : W → W → VarSymb → ℕ
  entOk : ∀ {s t}, R s t → ∀ i, EntOk ((w s).ctx i).boxIn ((w t).ctx (stg s t i)) (f s t)
  witOk : ∀ {s t}, R s t → ∀ i, WitOkE ((w s).ctx i) ((w t).ctx (stg s t i)) (fw s t)
  /-- ⭐Up-local necessity transfer along an arrow. -/
  tr : ∀ {s t} (h : R s t) (i : ℕ) (ψ : WFF σ ((w s).ctx i).boxIn 0), ψ.upReach = 0 →
    .box ψ ∈ (w s).M i →
    WFF.subst (eIdxW (f s t) (fw s t)) (eSW σ _ (f s t) (fw s t))
      (ok_eSW (entOk h i) (witOk h i)) (coh_eSW (entOk h i) (witOk h i))
      Ctx.NoSlots.slots Ctx.NoSlots.slots ψ ∈ (w t).M (stg s t i)
  /-- ⭐A failing up-local necessity has an arrow where its translation fails. -/
  ex : ∀ (s : W) (i : ℕ) (ψ : WFF σ ((w s).ctx i).boxIn 0), ψ.upReach = 0 →
    .box ψ ∉ (w s).M i →
    ∃ (t : W) (h : R s t),
      (WFF.subst (eIdxW (f s t) (fw s t)) (eSW σ _ (f s t) (fw s t))
        (ok_eSW (entOk h i) (witOk h i)) (coh_eSW (entOk h i) (witOk h i))
        Ctx.NoSlots.slots Ctx.NoSlots.slots ψ).neg ∈ (w t).M (stg s t i)

end OBArrow

end V12M
