import QML.QML_v13_Subst

/-!
# QML v13 — the size of a formula

The number of connectives, quantifiers and modal formers (`WFF.sz`), kept by moving, weakening,
substituting and instantiating: the measure of the truth lemma and of identity and cut in the tree
sequents.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Size -/

/-- The number of connectives, quantifiers and modal formers. -/
def WFF.sz : {Γ : Ctx} → WFF σ Γ → ℕ
  | _, .atom _ => 0
  | _, .eq _ _ => 0
  | _, .top => 0
  | _, .bot => 0
  | _, .and φ ψ => φ.sz + ψ.sz + 1
  | _, .or φ ψ => φ.sz + ψ.sz + 1
  | _, .imp φ ψ => φ.sz + ψ.sz + 1
  | _, .allAt _ _ _ φ => φ.sz + 1
  | _, .exAt _ _ _ φ => φ.sz + 1
  | _, .box φ => φ.sz + 1
  | _, .optx _ _ φ => φ.sz + 1
  | _, .up _ φ => φ.sz + 1

theorem WFF.sz_move {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {ρ : Pos → Pos} {ν : Root → Name} {Γ' : Ctx} (h : Γ.Moves ρ Γ' ν),
      (φ.move h).sz = φ.sz := by
  induction φ with
  | atom => intros; rfl
  | eq => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, i₁, i₂]
  | or φ ψ i₁ i₂ => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, i₁, i₂]
  | imp φ ψ i₁ i₂ => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, i₁, i₂]
  | allAt i hi T φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | exAt i hi T φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | box φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | optx y hy φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | up hh φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]

theorem WFF.sz_mono {Γ : Ctx} (φ : WFF σ Γ) : ∀ {Γ' : Ctx} (h : Γ.Le Γ'), (φ.mono h).sz = φ.sz := by
  induction φ with
  | atom => intros; rfl
  | eq => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro Γ' h; simp only [WFF.mono, WFF.sz, i₁, i₂]
  | or φ ψ i₁ i₂ => intro Γ' h; simp only [WFF.mono, WFF.sz, i₁, i₂]
  | imp φ ψ i₁ i₂ => intro Γ' h; simp only [WFF.mono, WFF.sz, i₁, i₂]
  | allAt i hi T φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | exAt i hi T φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | box φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | optx y hy φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]
  | up hh φ ih => intro Γ' h; simp only [WFF.mono, WFF.sz, ih]

theorem WFF.sz_subst {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {θ : Subst σ} {Δ : Ctx} (h : θ.OnC Γ Δ), (φ.subst θ h).sz = φ.sz := by
  induction φ with
  | atom => intros; rfl
  | eq => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | or φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | imp φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | allAt i hi T φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | exAt i hi T φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | box φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | optx y hy φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | up hh φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]

theorem WFF.sz_inst {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) (t : Term σ Γ.toView T) :
    (φ.inst t).sz = φ.sz := WFF.sz_subst φ _

theorem WFF.sz_instFresh {Γ : Ctx} {T : VarType} (φ : WFF σ (Γ.bind T)) :
    φ.instFresh.sz = φ.sz := by
  unfold WFF.instFresh
  rw [WFF.sz_inst, WFF.sz_mono]

theorem WFF.sz_instAt {Γ : Ctx} {i : ℕ} {T : VarType} (φ : WFF σ (Γ.bindAt i T))
    (t : Term σ (Γ.toView.at (Γ.node i) (Γ.has_node i)) T) : (φ.instAt t).sz = φ.sz :=
  WFF.sz_subst φ _

theorem WFF.sz_instFreshAt {Γ : Ctx} {i : ℕ} {T : VarType} (φ : WFF σ (Γ.bindAt i T)) :
    φ.instFreshAt.sz = φ.sz := by
  unfold WFF.instFreshAt
  rw [WFF.sz_instAt, WFF.sz_mono]

end V13
