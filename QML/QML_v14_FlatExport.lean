import QML.QML_v12_Proof

/-!
# The web tool's flat K mode: export support

The proof tool's flat K mode (`docs/web-tool-plan.md` §13) writes derivations in the original
language, `□` and `◇_x` primitive, contexts a list of typed variables, weak K only.  It exports
them to V12's calculus (`QML_v12_Proof`, frozen; sound and complete for K), which is exactly
that language.  This file is what the exported files need besides V12: hypotheses moved between
lists by explicit membership proofs (the tool's hypotheses are sets, V12's lists).
-/

namespace V12.FlatExport

variable {σ : Signature} {Γ : Ctx}

/-- Every hypothesis of one list, found in another: one membership proof each. -/
inductive HypsIn : List (WFF σ Γ 0) → List (WFF σ Γ 0) → Type where
  | nil {Δ'} : HypsIn [] Δ'
  | cons {φ Δ Δ'} : φ ∈ Δ' → HypsIn Δ Δ' → HypsIn (φ :: Δ) Δ'

theorem HypsIn.sub : {Δ Δ' : List (WFF σ Γ 0)} → HypsIn Δ Δ' → ∀ ψ ∈ Δ, ψ ∈ Δ'
  | _, _, .nil, _, h => absurd h List.not_mem_nil
  | _, _, .cons hm h, ψ, hψ => by
      rcases List.mem_cons.mp hψ with rfl | hψ
      · exact hm
      · exact h.sub ψ hψ

/-- A proof moved to a list holding its hypotheses (`Proof.ofSubset`). -/
def re {Δ Δ' : List (WFF σ Γ 0)} {φ : WFF σ Γ 0} (h : HypsIn Δ Δ') (p : Proof σ Γ Δ φ) :
    Proof σ Γ Δ' φ :=
  Proof.ofSubset h.sub p

end V12.FlatExport
