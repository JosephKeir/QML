import QML.QML_v13_Leibniz

/-!
# QML v13 — countably many formulas

Over a signature with countably many function and relation symbols, there are countably many
hypotheses (a context and a formula there), terms, and requests for the strong laws.  Contexts are
indices of every constructor, so the `Countable` deriving handler does not apply to formulas: they
are encoded by hand into a tree of natural numbers, forgetting the contexts, and the encoding is
injective at each context.  Contexts and views are finite data, so they are countable too.
-/

namespace V13

set_option linter.unusedSectionVars false

deriving instance Countable for VarType
deriving instance Countable for Name
deriving instance Countable for Root
deriving instance Countable for Step
deriving instance Countable for VarSymb
deriving instance Countable for Entry
deriving instance Countable for Layer

variable [ModalSys]

instance : Countable View :=
  Function.Injective.countable (f := fun V : View => (V.tree, V.bd, V.focus)) fun V V' h => by
    obtain ⟨L, b, f, _, _⟩ := V
    obtain ⟨L', b', f', _, _⟩ := V'
    cases h
    rfl

instance : Countable Ctx :=
  Function.Injective.countable (f := fun Γ : Ctx => (Γ.toView, Γ.past)) fun Γ Γ' h => by
    obtain ⟨V, P, _, _⟩ := Γ
    obtain ⟨V', P', _, _⟩ := Γ'
    cases h
    rfl

/-- Codes: binary trees with natural-number tags. -/
inductive Code where
  | leaf (n : ℕ)
  | node (tag : ℕ) (a b : Code)
deriving Countable

/-- A fixed injection of a countable type into `ℕ`. -/
noncomputable def natCode {α : Type} [Countable α] : α → ℕ :=
  Classical.choose (Countable.exists_injective_nat α)

theorem natCode_injective {α : Type} [Countable α] : Function.Injective (natCode (α := α)) :=
  Classical.choose_spec (Countable.exists_injective_nat α)

/-- The kind of a strong law. -/
def Cover.kind {L : Tree} {p q : Pos} {T U : VarType} : Cover L p q T U → ℕ
  | .box _ _ _ => 0
  | .dia _ _ _ => 1
  | .liftB _ _ => 2
  | .liftD _ _ => 3
  | .ext _ _ => 4

instance (L : Tree) (p q : Pos) (T U : VarType) : Countable (Cover L p q T U) :=
  Function.Injective.countable (f := Cover.kind) fun c c' h => by
    cases c <;> cases c' <;> first | rfl | cases h

section Terms

variable {σ : Signature} [Countable σ.FuncSyms]

mutual
  noncomputable def Func.code : {V : View} → {n : ℕ} → Func σ V n → Code
    | _, _, .F f => .node 0 (.leaf (natCode f.1)) (.leaf 0)
    | _, _, .eval g t => .node 1 (Func.code g) (Term.code t)

  noncomputable def Term.code : {V : View} → {T : VarType} → Term σ V T → Code
    | _, _, .var v _ => .node 2 (.leaf (natCode v)) (.leaf 0)
    | _, _, .func f => .node 3 (Func.code f) (.leaf 0)
    | _, _, .unit => .node 4 (.leaf 0) (.leaf 0)
    | _, _, .pair s t => .node 5 (Term.code s) (Term.code t)
    | _, _, .boxtm t => .node 6 (Term.code t) (.leaf 0)
    | _, _, .diatm x _ t => .node 7 (.leaf (natCode x)) (Term.code t)
end

mutual
  theorem Func.code_inj : {V : View} → {n : ℕ} → (f g : Func σ V n) → f.code = g.code → f = g
    | _, _, .F f, .F g, h => by
        simp only [Func.code, Code.node.injEq, Code.leaf.injEq, and_true, true_and] at h
        have := natCode_injective h
        congr 1
        exact Subtype.ext this
    | _, _, .F _, .eval _ _, h => by simp [Func.code] at h
    | _, _, .eval _ _, .F _, h => by simp [Func.code] at h
    | _, _, .eval g t, .eval g' t', h => by
        simp only [Func.code, Code.node.injEq, true_and] at h
        rw [Func.code_inj g g' h.1, Term.code_inj t t' h.2]

  theorem Term.code_inj : {V : View} → {T : VarType} → (t s : Term σ V T) →
      t.code = s.code → t = s
    | _, _, .var v _, .var v' _, h => by
        simp only [Term.code, Code.node.injEq, Code.leaf.injEq, and_true, true_and] at h
        cases natCode_injective h
        rfl
    | _, _, .var _ _, .func _, h => by simp [Term.code] at h
    | _, _, .func _, .var _ _, h => by simp [Term.code] at h
    | _, _, .func f, .func f', h => by
        simp only [Term.code, Code.node.injEq, and_true, true_and] at h
        rw [Func.code_inj f f' h]
    | _, _, .unit, .unit, _ => rfl
    | _, _, .pair s t, .pair s' t', h => by
        simp only [Term.code, Code.node.injEq, true_and] at h
        rw [Term.code_inj s s' h.1, Term.code_inj t t' h.2]
    | _, _, .boxtm t, .boxtm t', h => by
        simp only [Term.code, Code.node.injEq, and_true, true_and] at h
        rw [Term.code_inj t t' h]
    | _, _, .diatm x _ t, .diatm x' _ t', h => by
        simp only [Term.code, Code.node.injEq, Code.leaf.injEq, true_and] at h
        obtain ⟨h₁, h₂⟩ := h
        cases natCode_injective h₁
        rw [Term.code_inj t t' h₂]
end

instance (V : View) (T : VarType) : Countable (Term σ V T) :=
  Function.Injective.countable (f := Term.code) (fun t s h => Term.code_inj t s h)

end Terms

section Formulas

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

noncomputable def Rel.code : {V : View} → {n : ℕ} → Rel σ V n → Code
  | _, _, .R r => .node 8 (.leaf (natCode r.1)) (.leaf 0)
  | _, _, .eval ρ t => .node 9 (Rel.code ρ) (Term.code t)

noncomputable def WFF.code : {Γ : Ctx} → WFF σ Γ → Code
  | _, .atom ρ => .node 10 (Rel.code ρ) (.leaf 0)
  | _, .eq t s => .node 11 (Term.code t) (Term.code s)
  | _, .top => .node 12 (.leaf 0) (.leaf 0)
  | _, .bot => .node 13 (.leaf 0) (.leaf 0)
  | _, .and φ ψ => .node 14 (WFF.code φ) (WFF.code ψ)
  | _, .or φ ψ => .node 15 (WFF.code φ) (WFF.code ψ)
  | _, .imp φ ψ => .node 16 (WFF.code φ) (WFF.code ψ)
  | _, .allAt i _ T φ => .node 17 (.node 22 (.leaf i) (.leaf (natCode T))) (WFF.code φ)
  | _, .exAt i _ T φ => .node 18 (.node 22 (.leaf i) (.leaf (natCode T))) (WFF.code φ)
  | _, .box φ => .node 19 (WFF.code φ) (.leaf 0)
  | _, .optx x _ φ => .node 20 (.leaf (natCode x)) (WFF.code φ)
  | _, .up _ φ => .node 21 (WFF.code φ) (.leaf 0)

theorem Rel.code_inj : {V : View} → {n : ℕ} → (ρ ρ' : Rel σ V n) → ρ.code = ρ'.code → ρ = ρ'
  | _, _, .R r, .R r', h => by
      simp only [Rel.code, Code.node.injEq, Code.leaf.injEq, and_true, true_and] at h
      congr 1
      exact Subtype.ext (natCode_injective h)
  | _, _, .R _, .eval _ _, h => by simp [Rel.code] at h
  | _, _, .eval _ _, .R _, h => by simp [Rel.code] at h
  | _, _, .eval ρ t, .eval ρ' t', h => by
      simp only [Rel.code, Code.node.injEq, true_and] at h
      rw [Rel.code_inj ρ ρ' h.1, Term.code_inj t t' h.2]

theorem WFF.code_inj {Γ : Ctx} (φ ψ : WFF σ Γ) (h : φ.code = ψ.code) : φ = ψ := by
  revert ψ
  induction φ with
  | atom ρ =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and, true_and,
        and_true] at h
      rw [Rel.code_inj _ _ h]
  | eq t s =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [Term.code_inj _ _ h.1, Term.code_inj _ _ h.2]
  | top =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, and_true] at h
      rfl
  | bot =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, and_true] at h
      rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | allAt i hi T φ ih =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
      cases natCode_injective h₁
      rw [ih _ h₂]
  | exAt i hi T φ ih =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
      cases natCode_injective h₁
      rw [ih _ h₂]
  | box φ ih =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and, true_and,
        and_true] at h
      rw [ih _ h]
  | optx x hx φ ih =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      obtain ⟨h₁, h₂⟩ := h
      cases natCode_injective h₁
      rw [ih _ h₂]
  | up hh φ ih =>
      intro ψ h
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and, true_and,
        and_true] at h
      rw [ih _ h]

instance (Γ : Ctx) : Countable (WFF σ Γ) :=
  Function.Injective.countable (f := WFF.code) (fun φ ψ h => WFF.code_inj φ ψ h)

instance : Countable (Hyp σ) := inferInstanceAs (Countable (Σ Γ : Ctx, WFF σ Γ))

end Formulas

end V13
