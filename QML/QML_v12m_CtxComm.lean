import QML.QML_v12m_SlotsFresh

/-!
# QML v12m — contexts: extensionality, and a declaration commuting with an opening

* `Ctx.ext'`: contexts with the same declarations and witnesses are equal.
* ⭐`Ctx.insert_optInT_comm` (identity kind, moved from `QML_v12m_TCanonOpenT`),
  `Ctx.insert_optIn_comm` (arrow kind), together `Ctx.insert_optInK_comm`: a fresh declaration
  commutes with an opening, so a context built in any order of births and openings is the one
  with the births first (the nested calculus `GKN`'s nodes, docs §12.50).
* `Ctx.optIn_optInT_comm`: an arrow opening commutes with an identity opening.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

/-- Contexts with the same declarations and witnesses are equal. -/
theorem Ctx.ext' {Γ Δ : Ctx} (h₁ : Γ.ty = Δ.ty) (h₂ : Γ.wit = Δ.wit)
    (h₃ : Γ.home = Δ.home := by rfl) (h₄ : Γ.linked = Δ.linked := by rfl) : Γ = Δ := by
  cases Γ
  cases Δ
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  rfl

/-- Opening the identity view of an address that is not a possibility here changes nothing. -/
theorem Ctx.optInT_of_witT_none {Γ : Ctx} {y : VarSymb} (h : Γ.witT y = none) :
    Γ.optInT y = Γ := by
  refine Ctx.ext' (funext fun v => ?_) rfl
  change Γ.optInTTy y v = Γ v
  unfold Ctx.optInTTy
  by_cases hv : v = .step y .at
  · rw [if_pos hv, h]
  · rw [if_neg hv]

/-- ⭐A fresh declaration commutes with an identity opening that takes effect. -/
theorem Ctx.insert_optInT_comm {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) {y : VarSymb}
    {X : VarType} (hy : Γ.witT y = some X) (T : VarType) :
    (Γ.optInT y).insert (.free u) T = (Γ.insert (.free u) T).optInT y := by
  have hyI : (Γ.insert (.free u) T).witT y = some X := (Ctx.le_insert hu T).witT hy
  have hrt : y.rt ≠ .free u := fun he => by
    have h₁ := Ctx.ref_none_of_rootFresh hu y he
    rw [(Ctx.witT_spec hy).2.2] at h₁
    cases h₁
  refine Ctx.ext' (funext fun v => ?_) rfl
  change (if v = .root (.free u) then some T
      else if v.rt = .free u then none else Γ.optInTTy y v) =
    (Γ.insert (.free u) T).optInTTy y v
  unfold Ctx.optInTTy
  by_cases hv : v = .step y .at
  · subst hv
    have hab : (VarSymb.step y .at).rt ≠ .free u := hrt
    rw [if_neg (fun h => by cases h), if_pos rfl, if_pos rfl, hyI, hy, if_neg hab]
  · rw [if_neg hv, if_neg hv]
    rfl

/-- ⭐An arrow opening commutes with an identity opening that takes effect. -/
theorem Ctx.optIn_optInT_comm {Γ : Ctx} {y : VarSymb} {X : VarType} (hy : Γ.witT y = some X)
    (z : VarSymb) : (Γ.optInT y).optIn z = (Γ.optIn z).optInT y := by
  have hyI : (Γ.optIn z).witT y = some X := (Ctx.le_optIn Γ z).witT hy
  refine Ctx.ext' (funext fun v => ?_) rfl
  change (if v = .step z .dia then (match Γ.wit z with
      | some X' => some X' | none => Γ.optInTTy y v) else Γ.optInTTy y v) =
    (Γ.optIn z).optInTTy y v
  unfold Ctx.optInTTy
  by_cases hv : v = .step y .at
  · subst hv
    rw [if_neg (fun h => by cases h), if_pos rfl, if_pos rfl, hy, hyI]
  · rw [if_neg hv, if_neg hv]
    rfl

/-- ⭐**A declaration commutes with an arrow opening**: the opening writes only at `y.dia`, which
    a declaration hides exactly when it hides the witness `y`, and both keep the witnesses. -/
theorem Ctx.insert_optIn_comm (Γ : Ctx) (r : Root) (T : VarType) (y : VarSymb) :
    (Γ.optIn y).insert r T = (Γ.insert r T).optIn y := by
  refine Ctx.ext' (funext fun v => ?_) rfl
  show (Γ.optIn y).insert r T v = (Γ.insert r T).optIn y v
  rw [Ctx.insert_apply, Ctx.optIn_apply, Ctx.optIn_apply, Ctx.insert_wit]
  by_cases hv : v = .step y .dia
  · subst hv
    have hne : VarSymb.step y .dia ≠ .root r := fun h => by cases h
    have hrt : (VarSymb.step y .dia).rt = y.rt := rfl
    rw [if_neg hne, if_pos rfl, if_pos rfl, Ctx.insert_apply, if_neg hne, hrt]
    by_cases hy : y.rt = r
    · simp [hy]
    · simp only [if_neg hy]
  · rw [if_neg hv, if_neg hv]
    rfl

/-- ⭐**A fresh declaration commutes with an opening of either kind** that takes effect. -/
theorem Ctx.insert_optInK_comm {Γ : Ctx} {u : ℕ} (hu : Γ.RootFresh (.free u)) (T : VarType) :
    ∀ {κ : WitKind} {y : VarSymb} {X : VarType}, Γ.witK κ y = some X →
      (Γ.optInK κ y).insert (.free u) T = (Γ.insert (.free u) T).optInK κ y
  | .arrow, y, _, _ => Ctx.insert_optIn_comm Γ _ T y
  | .ident, _, _, hy => Ctx.insert_optInT_comm hu hy T

end V12M
