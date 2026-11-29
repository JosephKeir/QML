import QML.QML_v12m_Eq

/-!
# QML v12m — provability as a proposition

`Provable Δ φ`: some derivation of `φ` from `Δ` exists, with the rules as lemmas.  Part of the
proof library (`QML_v12m_ProofLib`), apart from the theories of `QML_v12m_Theory` (maximal
consistent sets, Lindenbaum by Zorn), which are metatheory.
-/

namespace V12M

variable [ModalSys]

/-- Provability, as a proposition. -/
def Provable {σ : Signature} {Γ : Ctx} (Δ : List (WFF σ Γ 0)) (φ : WFF σ Γ 0) : Prop :=
  Nonempty (Proof σ Γ Δ φ)

namespace Provable

variable {σ : Signature} {Γ : Ctx} {Δ Δ' : List (WFF σ Γ 0)} {φ ψ χ : WFF σ Γ 0}

theorem mono (h : ∀ θ ∈ Δ, θ ∈ Δ') (p : Provable Δ φ) : Provable Δ' φ :=
  p.map (Proof.ofSubset h)

theorem of_mem (h : φ ∈ Δ) : Provable Δ φ := ⟨Proof.lookup h⟩

theorem mp (p : Provable Δ (φ.imp ψ)) (q : Provable Δ φ) : Provable Δ ψ :=
  p.elim fun p => q.elim fun q => ⟨.imp_elim p q⟩

theorem imp_intro (p : Provable (φ :: Δ) ψ) : Provable Δ (φ.imp ψ) := p.map .imp_intro

theorem cut (p : Provable Δ φ) (q : Provable (φ :: Δ) ψ) : Provable Δ ψ := mp (imp_intro q) p

theorem bot_elim (p : Provable Δ .bot) : Provable Δ φ := p.map (.bot_elim φ)

theorem top : Provable Δ (.top : WFF σ Γ 0) := ⟨.top_intro⟩

theorem and_intro (p : Provable Δ φ) (q : Provable Δ ψ) : Provable Δ (φ.and ψ) :=
  p.elim fun p => q.elim fun q => ⟨.and_intro p q⟩

theorem and_elim_l (p : Provable Δ (φ.and ψ)) : Provable Δ φ := p.map .and_elim_l

theorem and_elim_r (p : Provable Δ (φ.and ψ)) : Provable Δ ψ := p.map .and_elim_r

theorem or_intro_l (p : Provable Δ φ) : Provable Δ (φ.or ψ) := p.map (.or_intro_l ψ)

theorem or_intro_r (p : Provable Δ ψ) : Provable Δ (φ.or ψ) := p.map (.or_intro_r φ)

theorem or_elim (p : Provable Δ (φ.or ψ)) (q : Provable (φ :: Δ) χ) (r : Provable (ψ :: Δ) χ) :
    Provable Δ χ :=
  p.elim fun p => q.elim fun q => r.elim fun r => ⟨.or_elim p q r⟩

theorem lem (φ : WFF σ Γ 0) : Provable Δ (φ.or φ.neg) := ⟨.lem φ⟩

theorem byContra (p : Provable (φ.neg :: Δ) .bot) : Provable Δ φ :=
  or_elim (lem φ) (of_mem List.mem_cons_self) (bot_elim p)

end Provable

end V12M
