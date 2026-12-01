import QML.QML_v12m_WitSplit
import QML.QML_v12m_Completeness

/-!
# QML v12m — reading an arrow witness at a name by substitution (docs §12.90, E2-0)

OB's truth lemma reads `◇⁰_y χ` at a world through a name `t` for `y`'s content.  Under `⇑` the
name-reading recursion `readNamesD` has no `⇑` case, and its level count is ambiguous there
(§12.90 1).  So OB reads by **substitution with an optional value** (§12.57 (V)): the witness `y`
to `.val t`, which sends `◇⁰_y χ` to `χ[y.dia := t]` (`WFF.subst_optx_val`).  Substitution is
directed by the context, and its `⇑` case is real.

* ⭐`WFF.size_subst_le`: substitution never enlarges a formula, with `⇑` on (`WFF.size_subst`
  asks `⇑` off and no optional values, for an equality).
* `WFF.atValT`: `ψ[t/y]` at a term `t` of the context itself (a declared name), and
  ⭐`Proof.witValIffT`: `ψ, ◇⁰_y (y.dia ≡ t) ⊢ ψ[t/y]` and back (`Proof.witValIff` at a fresh
  root, here at any term).
* `WFF.readValT`: `y`'s view read at `t`; ⭐`WFF.atValT_optx`: `(◇⁰_y χ)[t/y]` is it, and
  ⭐`WFF.size_readValT_lt`: it is smaller than `◇⁰_y χ`, so a truth lemma by size reaches it.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Substitution never enlarges -/

/-- ⭐**Substitution never enlarges a formula**, with `⇑` on and optional values allowed: `⇑` goes
    to `⇑` or `⊥`, a present value drops a `◇⁰`, an absent one gives `⊥`. -/
theorem WFF.size_subst_le : ∀ {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ}
    (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d') (φ : WFF σ Γ d),
    (WFF.subst ι θ hθ hc hΓ hΔ φ).size ≤ φ.size
  | _, _, _, _, _, _, _, _, _, _, .atom _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .eq _ _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .top => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .bot => le_rfl
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .and φ ψ =>
      Nat.succ_le_succ (Nat.add_le_add (WFF.size_subst_le θ hθ hc hΓ hΔ φ)
        (WFF.size_subst_le θ hθ hc hΓ hΔ ψ))
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .or φ ψ =>
      Nat.succ_le_succ (Nat.add_le_add (WFF.size_subst_le θ hθ hc hΓ hΔ φ)
        (WFF.size_subst_le θ hθ hc hΓ hΔ ψ))
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .imp φ ψ =>
      Nat.succ_le_succ (Nat.add_le_add (WFF.size_subst_le θ hθ hc hΓ hΔ φ)
        (WFF.size_subst_le θ hθ hc hΓ hΔ ψ))
  | _, _, _, _, _, _, _, _, _, _, .all _ φ => Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ φ)
  | _, _, _, _, _, _, _, _, _, _, .ex _ φ => Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ φ)
  | _, _, _, _, _, _, _, _, _, _, .box φ => Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ φ)
  | _, _, _, _, _, _, _, _, _, _, .dia _ _ φ =>
      Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ φ)
  | _, _, _, _, _, _, _, _, _, _, .here _ _ _ _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .back _ _ _ _ => le_rfl
  | _, _, _, _, _, _, _, _, _, _, .retS _ S _ Φ =>
      Nat.succ_le_succ (Nat.add_le_add_right (WFF.size_subst_le _ _ _ _ _ Φ) _)
  | _, _, _, _, _, _, _, _, _, _, .retxS _ _ _ S _ Φ =>
      Nat.succ_le_succ (Nat.add_le_add_right (WFF.size_subst_le _ _ _ _ _ Φ) _)
  | _, _, _, _, _, _, _, _, _, _, .link _ _ _ Φ =>
      Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ Φ)
  | _, _, _, _, _, _, _, _, _, _, .linkx _ _ _ _ _ Φ =>
      Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ Φ)
  | ι, _, _, _, _, θ, hθ, hc, hΓ, hΔ, .optx hO .arrow y hy φ => by
      by_cases hwt : (θ.wit y).isWit = true
      · rw [WFF.subst_optx_wit ι θ hθ hc hΓ hΔ hO y hy φ hwt]
        exact Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ φ)
      · have hwt' : (θ.wit y).isWit = false := by simpa using hwt
        by_cases hv : (θ.wit y).isVal = true
        · rw [WFF.subst_optx_val ι θ hθ hc hΓ hΔ hO y hy φ hwt' hv]
          exact (WFF.size_subst_le _ _ _ _ _ φ).trans (Nat.le_succ _)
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
              exact Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ φ)
        · rw [WFF.subst_up_TF θ hθ hc hΓ hΔ hU hh φ
            fun h => Bool.noConfusion (hF.symm.trans h.2)]
          exact Nat.zero_le _
      · rw [WFF.subst_up_TF θ hθ hc hΓ hΔ hU hh φ
          fun h => Bool.noConfusion (hT.symm.trans h.1)]
        exact Nat.zero_le _
  | _, _, _, _, _, _, _, _, _, _, .optx _ .ident _ _ φ =>
      Nat.succ_le_succ (WFF.size_subst_le _ _ _ _ _ φ)

/-! ## Reading at a declared name -/

section Name

variable {Γ : Ctx} [Γ.Presented] {y : VarSymb} {X : VarType}

/-- The reading of `ψ` at the value `t` for `y`, `ψ[t/y]`, at a term of `Γ` itself. -/
noncomputable abbrev WFF.atValT (hy : Γ.wit y = some X) (hcf : Γ.ContentFree y) {b : Ann X}
    (t : Term σ Γ X b) (ψ : WFF σ Γ 0) : WFF σ Γ 0 :=
  WFF.subst (Subst.setWitIdx y (.val t)) (Subst.setWit Γ y (.val t))
    (Subst.ok_setWit (Ctx.Le.refl Γ) hy (e := .val t) rfl)
    (Subst.coh_setWit (Ctx.Le.refl Γ) hy hcf (e := .val t) rfl fun h => (h : False).elim)
    Ctx.NoSlots.slots Ctx.NoSlots.slots ψ

/-- `◇⁰_y (y.dia ≡ t)`: the name sentence for `y` at `t`. -/
abbrev WFF.witIsT (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X) {b : Ann X}
    (t : Term σ Γ X b) : WFF σ Γ 0 :=
  witIs hO X ⟨X, hy⟩ (Term.eta (.step y .dia) X (Ctx.ref_optIn_content hy)) t

/-- ⭐**Read at a named value, given the name**, at a declared name `t`:
    `ψ, ◇⁰_y (y.dia ≡ t) ⊢ ψ[t/y]`, and back. -/
noncomputable def Proof.witValIffT (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {b : Ann X} (t : Term σ Γ X b) (ψ : WFF σ Γ 0) :
    Proof σ Γ [ψ, WFF.witIsT hO hy t] (WFF.atValT hy hcf t ψ) ×
      Proof σ Γ [WFF.atValT hy hcf t ψ, WFF.witIsT hO hy t] ψ := by
  have hrel : Subst.EqRelH hO [WFF.witIsT hO hy t] Γ
      (Subst.setWit Γ y (WitE.etaAt hy)) (Subst.setWit Γ y (.val t)) := by
    refine Subst.eqRelH_of (fun v T _ _ => .same _) fun y' Y hy' => ?_
    by_cases h : y' = y
    · subst h
      rw [hy] at hy'
      cases hy'
      rw [Subst.setWit_wit_self, Subst.setWit_wit_self]
      exact .val _ _ _ List.mem_cons_self
    · rw [Subst.setWit_wit_ne h, Subst.setWit_wit_ne h]
      exact .same _
  have k := Proof.substEqH hO Ctx.NoSlots.slots ψ Γ _ _
    (Subst.ok_setWit (Ctx.Le.refl Γ) hy (WitE.okW_etaAt hy))
    (Subst.ok_setWit (Ctx.Le.refl Γ) hy (e := .val t) rfl)
    (Subst.coh_setWit (Ctx.Le.refl Γ) hy hcf (WitE.okW_etaAt hy) (WitE.idx_etaAt hy))
    (Subst.coh_setWit (Ctx.Le.refl Γ) hy hcf (e := .val t) rfl fun h => (h : False).elim)
    _ ⟨hrel, HomeRel.of_home_eq fun _ => rfl⟩
  rw [WFF.subst_setWit_eta (Ctx.Le.refl Γ) hy hcf, WFF.mono_refl] at k
  exact k

theorem setWit_val_isWit {b : Ann X} (t : Term σ Γ X b) :
    ((Subst.setWit Γ y (.val t)).wit y).isWit = false := by
  rw [Subst.setWit_wit_self]
  rfl

theorem setWit_val_isVal {b : Ann X} (t : Term σ Γ X b) :
    ((Subst.setWit Γ y (.val t)).wit y).isVal = true := by
  rw [Subst.setWit_wit_self]
  rfl

/-- ⭐**`y`'s view read at the value `t`**: `χ[y.dia := t]`, a formula of `Γ`. -/
noncomputable abbrev WFF.readValT (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {b : Ann X} (t : Term σ Γ X b) (χ : WFF σ (Γ.optIn y) 0) :
    WFF σ Γ 0 :=
  WFF.subst (Subst.setWitIdx y (.val t)) ((Subst.setWit Γ y (.val t)).optVal y)
    (Subst.ok_optVal (Subst.ok_setWit (Ctx.Le.refl Γ) hy (e := .val t) rfl) hO hy
      (setWit_val_isVal t))
    (Subst.coh_optVal (Subst.ok_setWit (Ctx.Le.refl Γ) hy (e := .val t) rfl)
      (Subst.coh_setWit (Ctx.Le.refl Γ) hy hcf (e := .val t) rfl fun h => (h : False).elim) hO hy
      (setWit_val_isVal t))
    (Ctx.NoSlots.slots.optIn y) Ctx.NoSlots.slots χ

/-- ⭐**`◇⁰_y χ` read at `t` is `χ` read at `t`**: the optional value drops the `◇⁰`. -/
theorem WFF.atValT_optx (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {b : Ann X} (t : Term σ Γ X b) (χ : WFF σ (Γ.optIn y) 0) :
    WFF.atValT hy hcf t (.optx hO .arrow y ⟨X, hy⟩ χ) = WFF.readValT hO hy hcf t χ :=
  WFF.subst_optx_val _ _ _ _ _ _ hO y ⟨X, hy⟩ χ (setWit_val_isWit t) (setWit_val_isVal t)

/-- ⭐**The reading is smaller than `◇⁰_y χ`**, so a truth lemma by size reaches it. -/
theorem WFF.size_readValT_lt (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {b : Ann X} (t : Term σ Γ X b) (χ : WFF σ (Γ.optIn y) 0) :
    (WFF.readValT hO hy hcf t χ).size < (WFF.optx hO .arrow y ⟨X, hy⟩ χ).size :=
  Nat.lt_succ_of_le (WFF.size_subst_le _ _ _ _ _ χ)

/-- ⭐**Reading `◇⁰_y χ` at a name, given the name**: `◇⁰_y (y.dia ≡ t) ⊢ ◇⁰_y χ ↔ χ[y.dia := t]`,
    one way. -/
noncomputable def Proof.opt_readValT (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {b : Ann X} (t : Term σ Γ X b) (χ : WFF σ (Γ.optIn y) 0) :
    Proof σ Γ [.optx hO .arrow y ⟨X, hy⟩ χ, WFF.witIsT hO hy t] (WFF.readValT hO hy hcf t χ) := by
  have k := (Proof.witValIffT hO hy hcf t (.optx hO .arrow y ⟨X, hy⟩ χ)).1
  rwa [WFF.atValT_optx] at k

/-- The other way: `◇⁰_y (y.dia ≡ t), χ[y.dia := t] ⊢ ◇⁰_y χ`. -/
noncomputable def Proof.readValT_opt (hO : ModalSys.Opt = true) (hy : Γ.wit y = some X)
    (hcf : Γ.ContentFree y) {b : Ann X} (t : Term σ Γ X b) (χ : WFF σ (Γ.optIn y) 0) :
    Proof σ Γ [WFF.readValT hO hy hcf t χ, WFF.witIsT hO hy t] (.optx hO .arrow y ⟨X, hy⟩ χ) := by
  have k := (Proof.witValIffT hO hy hcf t (.optx hO .arrow y ⟨X, hy⟩ χ)).2
  rwa [WFF.atValT_optx] at k

end Name

end V12M
