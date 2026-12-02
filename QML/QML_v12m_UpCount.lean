import QML.QML_v12m_OBName

/-!
# QML v12m — the number of `⇑`s in a formula (docs §12.88 3, E3)

The first truth lemma for B with `◇⁰` is for **`⇑`-free** formulas (§12.88 3): they are closed
under subformulas, every one is up-local (`WFF.upReach_le_upCount`), and the translations the
truth lemma uses keep them `⇑`-free (`WFF.upCount_subst_le`: substitution sends `⇑` to `⇑` or
`⊥`; `WFF.upCount_mono`).
-/

namespace V12M

variable [ModalSys] {σ : Signature}

/-- ⭐The number of `⇑`s in a formula. -/
def WFF.upCount : {Γ : Ctx} → {d : ℕ} → WFF σ Γ d → ℕ
  | _, _, .atom _ => 0
  | _, _, .eq _ _ => 0
  | _, _, .top => 0
  | _, _, .bot => 0
  | _, _, .and φ ψ => φ.upCount + ψ.upCount
  | _, _, .or φ ψ => φ.upCount + ψ.upCount
  | _, _, .imp φ ψ => φ.upCount + ψ.upCount
  | _, _, .all _ φ => φ.upCount
  | _, _, .ex _ φ => φ.upCount
  | _, _, .box φ => φ.upCount
  | _, _, .dia _ _ φ => φ.upCount
  | _, _, .here _ _ _ _ => 0
  | _, _, .back _ _ _ _ => 0
  | _, _, .retS _ _ _ Φ => Φ.upCount
  | _, _, .retxS _ _ _ _ _ Φ => Φ.upCount
  | _, _, .link _ _ _ Φ => Φ.upCount
  | _, _, .linkx _ _ _ _ _ Φ => Φ.upCount
  | _, _, .optx _ _ _ _ φ => φ.upCount
  | _, _, .up _ _ φ => φ.upCount + 1

/-- ⭐**A `⇑`-free formula is up-local**: the reach is at most the count. -/
theorem WFF.upReach_le_upCount : ∀ {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d), φ.upReach ≤ φ.upCount
  | _, _, .atom _ => le_rfl
  | _, _, .eq _ _ => le_rfl
  | _, _, .top => le_rfl
  | _, _, .bot => le_rfl
  | _, _, .and φ ψ => by
      have := WFF.upReach_le_upCount φ
      have := WFF.upReach_le_upCount ψ
      change max _ _ ≤ _ + _
      omega
  | _, _, .or φ ψ => by
      have := WFF.upReach_le_upCount φ
      have := WFF.upReach_le_upCount ψ
      change max _ _ ≤ _ + _
      omega
  | _, _, .imp φ ψ => by
      have := WFF.upReach_le_upCount φ
      have := WFF.upReach_le_upCount ψ
      change max _ _ ≤ _ + _
      omega
  | _, _, .all _ φ => WFF.upReach_le_upCount φ
  | _, _, .ex _ φ => WFF.upReach_le_upCount φ
  | _, _, .box φ =>
      (Nat.sub_le _ _).trans (WFF.upReach_le_upCount φ)
  | _, _, .dia _ _ φ =>
      (Nat.sub_le _ _).trans (WFF.upReach_le_upCount φ)
  | _, _, .here _ _ _ _ => le_rfl
  | _, _, .back _ _ _ _ => le_rfl
  | _, _, .retS _ _ _ Φ =>
      (Nat.sub_le _ _).trans (WFF.upReach_le_upCount Φ)
  | _, _, .retxS _ _ _ _ _ Φ =>
      (Nat.sub_le _ _).trans (WFF.upReach_le_upCount Φ)
  | _, _, .link _ _ _ Φ =>
      (Nat.sub_le _ _).trans (WFF.upReach_le_upCount Φ)
  | _, _, .linkx _ _ _ _ _ Φ =>
      (Nat.sub_le _ _).trans (WFF.upReach_le_upCount Φ)
  | _, _, .optx _ _ _ _ φ => WFF.upReach_le_upCount φ
  | _, _, .up _ _ φ => Nat.succ_le_succ (WFF.upReach_le_upCount φ)

theorem WFF.upReach_eq_zero {Γ : Ctx} {d : ℕ} {φ : WFF σ Γ d} (h : φ.upCount = 0) :
    φ.upReach = 0 :=
  Nat.le_zero.mp (h ▸ WFF.upReach_le_upCount φ)

/-- Weakening keeps the count. -/
theorem WFF.upCount_mono : ∀ {Γ Γ' : Ctx} {d : ℕ} (h : Γ.Le Γ') (φ : WFF σ Γ d),
    (WFF.mono h φ).upCount = φ.upCount
  | _, _, _, _, .atom _ => rfl
  | _, _, _, _, .eq _ _ => rfl
  | _, _, _, _, .top => rfl
  | _, _, _, _, .bot => rfl
  | _, _, _, h, .and φ ψ => congrArg₂ (· + ·) (WFF.upCount_mono h φ) (WFF.upCount_mono h ψ)
  | _, _, _, h, .or φ ψ => congrArg₂ (· + ·) (WFF.upCount_mono h φ) (WFF.upCount_mono h ψ)
  | _, _, _, h, .imp φ ψ => congrArg₂ (· + ·) (WFF.upCount_mono h φ) (WFF.upCount_mono h ψ)
  | _, _, _, h, .all T φ => WFF.upCount_mono (h.insert _ T) φ
  | _, _, _, h, .ex T φ => WFF.upCount_mono (h.insert _ T) φ
  | _, _, _, h, .box φ => WFF.upCount_mono h.boxIn φ
  | _, _, _, h, .dia x _ φ => WFF.upCount_mono (h.diaIn x) φ
  | _, _, _, _, .here _ _ _ _ => rfl
  | _, _, _, _, .back _ _ _ _ => rfl
  | _, _, _, h, .retS _ _ _ Φ => WFF.upCount_mono (h.boxIn.insert _ _) Φ
  | _, _, _, h, .retxS _ y _ _ _ Φ => WFF.upCount_mono ((h.diaIn y).insert _ _) Φ
  | _, _, _, h, .link _ _ _ Φ => WFF.upCount_mono (h.boxIn.insert _ _) Φ
  | _, _, _, h, .linkx _ _ y _ _ Φ => WFF.upCount_mono ((h.diaIn y).insert _ _) Φ
  | _, _, _, h, .optx _ .arrow y _ φ => WFF.upCount_mono (h.optIn y) φ
  | _, _, _, h, .up hU _ φ => congrArg (· + 1) (WFF.upCount_mono (h.up hU) φ)
  | _, _, _, h, .optx _ .ident y _ φ => WFF.upCount_mono (h.optInT y) φ

/-- ⭐**Substitution never adds a `⇑`**: `⇑` goes to `⇑` or `⊥`, a present value drops a `◇⁰`, an
    absent one gives `⊥`. -/
theorem WFF.upCount_subst_le : ∀ {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d') (φ : WFF σ Γ d),
    (WFF.subst ι θ hθ hc hΓ hΔ φ).upCount ≤ φ.upCount
  | _, _, _, _, _, _, _, _, _, _, .atom _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .eq _ _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .top => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .bot => le_rfl
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .and φ ψ =>
      Nat.add_le_add (WFF.upCount_subst_le θ hθ hc hΓ hΔ φ) (WFF.upCount_subst_le θ hθ hc hΓ hΔ ψ)
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .or φ ψ =>
      Nat.add_le_add (WFF.upCount_subst_le θ hθ hc hΓ hΔ φ) (WFF.upCount_subst_le θ hθ hc hΓ hΔ ψ)
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .imp φ ψ =>
      Nat.add_le_add (WFF.upCount_subst_le θ hθ hc hΓ hΔ φ) (WFF.upCount_subst_le θ hθ hc hΓ hΔ ψ)
  | _, _, _, _, _, _, _, _, _, _, .all _ φ => WFF.upCount_subst_le _ _ _ _ _ φ
  | _, _, _, _, _, _, _, _, _, _, .ex _ φ => WFF.upCount_subst_le _ _ _ _ _ φ
  | _, _, _, _, _, _, _, _, _, _, .box φ => WFF.upCount_subst_le _ _ _ _ _ φ
  | _, _, _, _, _, _, _, _, _, _, .dia _ _ φ => WFF.upCount_subst_le _ _ _ _ _ φ
  | _, _, _, _, _, _, _, _, _, _, .here _ _ _ _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .back _ _ _ _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .retS _ _ _ Φ => WFF.upCount_subst_le _ _ _ _ _ Φ
  | _, _, _, _, _, _, _, _, _, _, .retxS _ _ _ _ _ Φ => WFF.upCount_subst_le _ _ _ _ _ Φ
  | _, _, _, _, _, _, _, _, _, _, .link _ _ _ Φ => WFF.upCount_subst_le _ _ _ _ _ Φ
  | _, _, _, _, _, _, _, _, _, _, .linkx _ _ _ _ _ Φ => WFF.upCount_subst_le _ _ _ _ _ Φ
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .optx hO .arrow y hy φ => by
      by_cases hwt : (θ.wit y).isWit = true
      · rw [WFF.subst_optx_wit ι θ hθ hc hΓ hΔ hO y hy φ hwt]
        exact WFF.upCount_subst_le _ _ _ _ _ φ
      · have hwt' : (θ.wit y).isWit = false := by simpa using hwt
        by_cases hv : (θ.wit y).isVal = true
        · rw [WFF.subst_optx_val ι θ hθ hc hΓ hΔ hO y hy φ hwt' hv]
          exact WFF.upCount_subst_le _ _ _ _ _ φ
        · rw [WFF.subst_optx_absent ι θ hθ hc hΓ hΔ hO y hy φ hwt' (by simpa using hv)]
          exact Nat.zero_le _
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .up hU hh φ => by
      cases hT : ModalSys.T
      · cases hF : ModalSys.Four
        · cases hl : (θ.home hU).topD with
          | none =>
              rw [WFF.subst_up_none θ hθ hc hΓ hΔ hU hh φ hl]
              exact Nat.zero_le _
          | some l =>
              rw [WFF.subst_up_of θ hθ hc hΓ hΔ hU hh φ hT hF hl]
              exact Nat.succ_le_succ (WFF.upCount_subst_le _ _ _ _ _ φ)
        · rw [WFF.subst_up_TF θ hθ hc hΓ hΔ hU hh φ
            fun h => Bool.noConfusion (hF.symm.trans h.2)]
          exact Nat.zero_le _
      · rw [WFF.subst_up_TF θ hθ hc hΓ hΔ hU hh φ
          fun h => Bool.noConfusion (hT.symm.trans h.1)]
        exact Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .optx _ .ident _ _ φ => WFF.upCount_subst_le _ _ _ _ _ φ

end V12M
