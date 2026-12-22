import QML.QML_v14_LinPath

/-!
# QML v14 — linear trees: leaves

A leaf of a packing is a formula at the packed context whose weakening is the hypothesis read on
the sequent's tree (`Emb`).  Inverting the weakening gives the leaves of a rule's new
hypotheses: the components of a connective (`Emb.and`, …).  Also: stacked formulas have no top
`goto` (`WFF.strip_of_stk`), and a side's hypotheses about a place after one more
(`Hyps.at_cons`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

theorem List.Forall₂.exists_of_mem_right {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ {b : β}, b ∈ l₂ → ∃ a ∈ l₁, R a b
  | _, _, .nil, _, hb => absurd hb List.not_mem_nil
  | _, _, .cons h hs, _, hb => by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, h⟩
      · obtain ⟨a, ha, hr⟩ := List.Forall₂.exists_of_mem_right hs hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-! ## Strips -/

/-- A stacked formula has no top `goto`: it is its own strip. -/
theorem WFF.strip_of_stk : ∀ {Γ : Ctx} {φ : WFF σ Γ}, φ.Stk → φ.strip = ⟨Γ, φ⟩
  | _, .atom _, _ => rfl
  | _, .eq _ _, _ => rfl
  | _, .top, _ => rfl
  | _, .bot, _ => rfl
  | _, .and _ _, _ => rfl
  | _, .or _ _, _ => rfl
  | _, .imp _ _, _ => rfl
  | _, .all _ _ _, _ => rfl
  | _, .ex _ _ _, _ => rfl
  | _, .nu _ _ _, _ => rfl
  | _, .opn _ _ _, _ => rfl
  | _, .goto _ _ _, h => h.elim

theorem Hyps.at_cons (x : Hyp σ) (Δ : List (Hyp σ)) (q : Pos) :
    Hyps.at (x :: Δ) q = (if x.strip.1.focus = q then [x.strip] else []) ++ Hyps.at Δ q := by
  by_cases h : x.strip.1.focus = q
  · rw [Hyps.at_cons_of x Δ h, if_pos h]
    rfl
  · rw [Hyps.at_cons_ne x Δ h, if_neg h]
    rfl

/-- A stacked hypothesis about the focus. -/
theorem Hyps.at_cons_stk {Γ : Ctx} {φ : WFF σ Γ} (hφ : φ.Stk) (Δ : List (Hyp σ)) (q : Pos) :
    Hyps.at (⟨Γ, φ⟩ :: Δ) q =
      (if Γ.focus = q then [(⟨Γ, φ⟩ : Hyp σ)] else []) ++ Hyps.at Δ q := by
  rw [Hyps.at_cons]
  change (if (φ.strip).1.focus = q then [φ.strip] else []) ++ _ = _
  rw [WFF.strip_of_stk hφ]

/-! ## Leaves, inverted -/

/-- ⭐**A leaf of a conjunction is a conjunction of leaves.** -/
theorem Emb.and {C P Γ : Ctx} {y : WFF σ P} {a b : WFF σ Γ} (h : Emb C P y ⟨Γ, a.and b⟩) :
    ∃ y₁ y₂, y = y₁.and y₂ ∧ Emb C P y₁ ⟨Γ, a⟩ ∧ Emb C P y₂ ⟨Γ, b⟩ := by
  obtain ⟨hx, hi, e⟩ := h
  cases y <;> try cases e
  case and y₁ y₂ =>
    injection e with _ e₁ e₂
    exact ⟨y₁, y₂, rfl, ⟨hx, hi, e₁⟩, ⟨hx, hi, e₂⟩⟩

theorem Emb.or {C P Γ : Ctx} {y : WFF σ P} {a b : WFF σ Γ} (h : Emb C P y ⟨Γ, a.or b⟩) :
    ∃ y₁ y₂, y = y₁.or y₂ ∧ Emb C P y₁ ⟨Γ, a⟩ ∧ Emb C P y₂ ⟨Γ, b⟩ := by
  obtain ⟨hx, hi, e⟩ := h
  cases y <;> try cases e
  case or y₁ y₂ =>
    injection e with _ e₁ e₂
    exact ⟨y₁, y₂, rfl, ⟨hx, hi, e₁⟩, ⟨hx, hi, e₂⟩⟩

theorem Emb.imp {C P Γ : Ctx} {y : WFF σ P} {a b : WFF σ Γ} (h : Emb C P y ⟨Γ, a.imp b⟩) :
    ∃ y₁ y₂, y = y₁.imp y₂ ∧ Emb C P y₁ ⟨Γ, a⟩ ∧ Emb C P y₂ ⟨Γ, b⟩ := by
  obtain ⟨hx, hi, e⟩ := h
  cases y <;> try cases e
  case imp y₁ y₂ =>
    injection e with _ e₁ e₂
    exact ⟨y₁, y₂, rfl, ⟨hx, hi, e₁⟩, ⟨hx, hi, e₂⟩⟩

theorem Emb.bot {C P Γ : Ctx} {y : WFF σ P} (h : Emb C P y ⟨Γ, .bot⟩) : y = .bot := by
  obtain ⟨hx, hi, e⟩ := h
  cases y <;> first | rfl | cases e

theorem Emb.top {C P Γ : Ctx} {y : WFF σ P} (h : Emb C P y ⟨Γ, .top⟩) : y = .top := by
  obtain ⟨hx, hi, e⟩ := h
  cases y <;> first | rfl | cases e

/-- Leaves of hypotheses that read the same on the tree weaken alike. -/
theorem Emb.focus {C P : Ctx} {y : WFF σ P} {x : Hyp σ} (h : Emb C P y x) :
    P.focus = x.1.focus := by
  obtain ⟨_, hi, _⟩ := h
  exact hi.focus.symm

end V14
