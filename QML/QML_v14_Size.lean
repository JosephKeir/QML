import QML.QML_v14_Proof

/-!
# QML v14 — the size of a formula

As V13's `QML_v13_Size`.  The number of connectives, quantifiers and modal formers (`WFF.sz`),
kept by moving, substituting and instantiating: the measure of identity and cut in the tree
sequents.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- The number of connectives, quantifiers and modal formers. -/
def WFF.sz : {Γ : Ctx} → WFF σ Γ → ℕ
  | _, .atom _ => 0
  | _, .eq _ _ => 0
  | _, .top => 0
  | _, .bot => 0
  | _, .and φ ψ => φ.sz + ψ.sz + 1
  | _, .or φ ψ => φ.sz + ψ.sz + 1
  | _, .imp φ ψ => φ.sz + ψ.sz + 1
  | _, .all _ _ φ => φ.sz + 1
  | _, .ex _ _ φ => φ.sz + 1
  | _, .nu _ _ φ => φ.sz + 1
  | _, .goto _ _ φ => φ.sz + 1
  | _, .opn _ _ φ => φ.sz + 1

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
  | all T hT φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | ex T hT φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | nu m hm φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | goto t ha φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]
  | opn y hy φ ih => intro ρ ν Γ' h; simp only [WFF.move, WFF.sz, ih]

theorem WFF.sz_subst {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {θ : Subst σ} {Δ : Ctx} (h : θ.OnC Γ Δ), (WFF.subst h φ).sz = φ.sz := by
  induction φ with
  | atom => intros; rfl
  | eq => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | or φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | imp φ ψ i₁ i₂ => intro θ Δ h; simp only [WFF.subst, WFF.sz, i₁, i₂]
  | all T hT φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | ex T hT φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | nu m hm φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | goto t ha φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]
  | opn y hy φ ih => intro θ Δ h; simp only [WFF.subst, WFF.sz, ih]

theorem WFF.sz_wk {Γ Γ' : Ctx} (φ : WFF σ Γ) (h : Γ.Inc Γ') : (φ.wk h).sz = φ.sz :=
  WFF.sz_move φ _

theorem WFF.sz_inst {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT))
    (t : Term σ Γ.toView T) : (φ.inst t).sz = φ.sz := WFF.sz_subst φ _

theorem WFF.sz_instEta {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    φ.instEta.sz = φ.sz := WFF.sz_subst φ _

theorem WFF.sz_instFresh {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    φ.instFresh.sz = φ.sz := WFF.sz_subst φ _

end V14
