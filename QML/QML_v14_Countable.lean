import QML.QML_v14_EqHLaws

/-!
# QML v14 — countably many formulas

As V13's.  Over a signature with countably many function and relation symbols there are countably
many hypotheses (a context and a formula there).  Contexts are indices of every constructor, so
terms and formulas are encoded by hand into trees of natural numbers, forgetting the contexts; the
encoding is injective at each context.  A term's type is an index computed from its parts (`ν`'s
and `◇`'s bodies closed), so injectivity for terms is stated across types (`HEq`).  Contexts are
finite data, so they are countable too.

Classical (`natCode`): this is metatheory.
-/

namespace V14

set_option linter.unusedSectionVars false

deriving instance Countable for WRef
deriving instance Countable for Name
deriving instance Countable for Root
deriving instance Countable for Step
deriving instance Countable for Addr
deriving instance Countable for Ty
deriving instance Countable for Layer

variable [ModalSys]

instance : Countable View :=
  Function.Injective.countable (f := fun V : View => (V.tree, V.bd, V.focus)) fun V V' h => by
    obtain ⟨L, b, f, _, _⟩ := V
    obtain ⟨L', b', f', _, _⟩ := V'
    cases h
    rfl

instance : Countable Ctx :=
  Function.Injective.countable (f := fun Γ : Ctx => Γ.toView) fun Γ Γ' h => by
    obtain ⟨V, _⟩ := Γ
    obtain ⟨V', _⟩ := Γ'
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

section Terms

variable {σ : Signature} [Countable σ.FuncSyms]

mutual
  noncomputable def Func.code : {V : View} → {n : ℕ} → Func σ V n → Code
    | _, _, .F f => .node 0 (.leaf (natCode f.1)) (.leaf 0)
    | _, _, .eval g t => .node 1 (Func.code g) (Term.code t)

  noncomputable def Term.code : {V : View} → {T : Ty} → Term σ V T → Code
    | _, _, .var v _ => .node 2 (.leaf (natCode v)) (.leaf 0)
    | _, _, .func f => .node 3 (Func.code f) (.leaf 0)
    | _, _, .unit => .node 4 (.leaf 0) (.leaf 0)
    | _, _, .pair s t => .node 5 (Term.code s) (Term.code t)
    | _, _, .nutm t => .node 6 (Term.code t) (.leaf 0)
    | _, _, .atm t _ u => .node 7 (.leaf (natCode t)) (Term.code u)
    | _, _, .diatm x _ _ u => .node 8 (.leaf (natCode x)) (Term.code u)
end

mutual
  theorem Func.code_inj : {V : View} → {n n' : ℕ} → (f : Func σ V n) → (g : Func σ V n') →
      f.code = g.code → n = n' ∧ HEq f g
    | _, _, _, .F ⟨f, hf⟩, .F ⟨g, hg⟩, h => by
        simp only [Func.code, Code.node.injEq, Code.leaf.injEq, and_true, true_and] at h
        cases natCode_injective h
        subst hf hg
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .F _, .eval _ _, h => by simp [Func.code] at h
    | _, _, _, .eval _ _, .F _, h => by simp [Func.code] at h
    | _, _, _, .eval g t, .eval g' t', h => by
        simp only [Func.code, Code.node.injEq, true_and] at h
        obtain ⟨e₁, h₁⟩ := Func.code_inj g g' h.1
        obtain ⟨-, h₂⟩ := Term.code_inj t t' h.2
        cases Nat.succ.inj e₁
        cases eq_of_heq h₁
        cases eq_of_heq h₂
        exact ⟨rfl, HEq.rfl⟩

  theorem Term.code_inj : {V : View} → {T T' : Ty} → (t : Term σ V T) → (s : Term σ V T') →
      t.code = s.code → T = T' ∧ HEq t s
    | _, _, _, .var v _, .var v' _, h => by
        simp only [Term.code, Code.node.injEq, Code.leaf.injEq, and_true, true_and] at h
        cases natCode_injective h
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .func f, .func f', h => by
        simp only [Term.code, Code.node.injEq, and_true, true_and] at h
        cases eq_of_heq (Func.code_inj f f' h).2
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .unit, .unit, _ => ⟨rfl, HEq.rfl⟩
    | _, _, _, .pair s t, .pair s' t', h => by
        simp only [Term.code, Code.node.injEq, true_and] at h
        obtain ⟨e₁, h₁⟩ := Term.code_inj s s' h.1
        obtain ⟨e₂, h₂⟩ := Term.code_inj t t' h.2
        subst e₁ e₂
        cases eq_of_heq h₁
        cases eq_of_heq h₂
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .nutm t, .nutm t', h => by
        simp only [Term.code, Code.node.injEq, and_true, true_and] at h
        obtain ⟨e, h₁⟩ := Term.code_inj t t' h
        subst e
        cases eq_of_heq h₁
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .atm t _ u, .atm t' _ u', h => by
        simp only [Term.code, Code.node.injEq, Code.leaf.injEq, true_and] at h
        cases natCode_injective h.1
        obtain ⟨e, h₁⟩ := Term.code_inj u u' h.2
        subst e
        cases eq_of_heq h₁
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .diatm x _ _ u, .diatm x' _ _ u', h => by
        simp only [Term.code, Code.node.injEq, Code.leaf.injEq, true_and] at h
        cases natCode_injective h.1
        obtain ⟨e, h₁⟩ := Term.code_inj u u' h.2
        subst e
        cases eq_of_heq h₁
        exact ⟨rfl, HEq.rfl⟩
    | _, _, _, .var _ _, .func _, h
    | _, _, _, .var _ _, .unit, h
    | _, _, _, .var _ _, .pair _ _, h
    | _, _, _, .var _ _, .nutm _, h
    | _, _, _, .var _ _, .atm _ _ _, h
    | _, _, _, .var _ _, .diatm _ _ _ _, h
    | _, _, _, .func _, .var _ _, h
    | _, _, _, .func _, .unit, h
    | _, _, _, .func _, .pair _ _, h
    | _, _, _, .func _, .nutm _, h
    | _, _, _, .func _, .atm _ _ _, h
    | _, _, _, .func _, .diatm _ _ _ _, h
    | _, _, _, .unit, .var _ _, h
    | _, _, _, .unit, .func _, h
    | _, _, _, .unit, .pair _ _, h
    | _, _, _, .unit, .nutm _, h
    | _, _, _, .unit, .atm _ _ _, h
    | _, _, _, .unit, .diatm _ _ _ _, h
    | _, _, _, .pair _ _, .var _ _, h
    | _, _, _, .pair _ _, .func _, h
    | _, _, _, .pair _ _, .unit, h
    | _, _, _, .pair _ _, .nutm _, h
    | _, _, _, .pair _ _, .atm _ _ _, h
    | _, _, _, .pair _ _, .diatm _ _ _ _, h
    | _, _, _, .nutm _, .var _ _, h
    | _, _, _, .nutm _, .func _, h
    | _, _, _, .nutm _, .unit, h
    | _, _, _, .nutm _, .pair _ _, h
    | _, _, _, .nutm _, .atm _ _ _, h
    | _, _, _, .nutm _, .diatm _ _ _ _, h
    | _, _, _, .atm _ _ _, .var _ _, h
    | _, _, _, .atm _ _ _, .func _, h
    | _, _, _, .atm _ _ _, .unit, h
    | _, _, _, .atm _ _ _, .pair _ _, h
    | _, _, _, .atm _ _ _, .nutm _, h
    | _, _, _, .atm _ _ _, .diatm _ _ _ _, h
    | _, _, _, .diatm _ _ _ _, .var _ _, h
    | _, _, _, .diatm _ _ _ _, .func _, h
    | _, _, _, .diatm _ _ _ _, .unit, h
    | _, _, _, .diatm _ _ _ _, .pair _ _, h
    | _, _, _, .diatm _ _ _ _, .nutm _, h
    | _, _, _, .diatm _ _ _ _, .atm _ _ _, h => by simp [Term.code] at h
end

instance (V : View) (T : Ty) : Countable (Term σ V T) :=
  Function.Injective.countable (f := Term.code) fun t s h => eq_of_heq (Term.code_inj t s h).2

end Terms

section Formulas

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

noncomputable def Rel.code : {V : View} → {n : ℕ} → Rel σ V n → Code
  | _, _, .R r => .node 9 (.leaf (natCode r.1)) (.leaf 0)
  | _, _, .eval ρ t => .node 10 (Rel.code ρ) (Term.code t)

noncomputable def WFF.code : {Γ : Ctx} → WFF σ Γ → Code
  | _, .atom ρ => .node 11 (Rel.code ρ) (.leaf 0)
  | _, .eq t s => .node 12 (Term.code t) (Term.code s)
  | _, .top => .node 13 (.leaf 0) (.leaf 0)
  | _, .bot => .node 14 (.leaf 0) (.leaf 0)
  | _, .and φ ψ => .node 15 (WFF.code φ) (WFF.code ψ)
  | _, .or φ ψ => .node 16 (WFF.code φ) (WFF.code ψ)
  | _, .imp φ ψ => .node 17 (WFF.code φ) (WFF.code ψ)
  | _, .all T _ φ => .node 18 (.leaf (natCode T)) (WFF.code φ)
  | _, .ex T _ φ => .node 19 (.leaf (natCode T)) (WFF.code φ)
  | _, .nu m _ φ => .node 20 (.leaf (natCode m)) (WFF.code φ)
  | _, .goto t _ φ => .node 21 (.leaf (natCode t)) (WFF.code φ)
  | _, .opn y _ φ => .node 22 (.leaf (natCode y)) (WFF.code φ)

theorem Rel.code_inj : {V : View} → {n : ℕ} → (ρ ρ' : Rel σ V n) → ρ.code = ρ'.code → ρ = ρ'
  | _, _, .R ⟨r, hr⟩, .R ⟨r', hr'⟩, h => by
      simp only [Rel.code, Code.node.injEq, Code.leaf.injEq, and_true, true_and] at h
      cases natCode_injective h
      rfl
  | _, _, .R _, .eval _ _, h => by simp [Rel.code] at h
  | _, _, .eval _ _, .R _, h => by simp [Rel.code] at h
  | _, _, .eval ρ t, .eval ρ' t', h => by
      simp only [Rel.code, Code.node.injEq, true_and] at h
      rw [Rel.code_inj ρ ρ' h.1, eq_of_heq (Term.code_inj t t' h.2).2]

theorem WFF.code_inj {Γ : Ctx} (φ ψ : WFF σ Γ) (h : φ.code = ψ.code) : φ = ψ := by
  induction φ with
  | atom ρ =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and, true_and,
        and_true] at h
      rw [Rel.code_inj _ _ h]
  | eq t s =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [eq_of_heq (Term.code_inj _ _ h.1).2, eq_of_heq (Term.code_inj _ _ h.2).2]
  | top => cases ψ <;> simp_all [WFF.code]
  | bot => cases ψ <;> simp_all [WFF.code]
  | and φ₁ φ₂ ih₁ ih₂ =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | or φ₁ φ₂ ih₁ ih₂ =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | imp φ₁ φ₂ ih₁ ih₂ =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Nat.reduceEqDiff, false_and,
        true_and] at h
      rw [ih₁ _ h.1, ih₂ _ h.2]
  | all T hT φ ih =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      cases natCode_injective h.1
      rw [ih _ h.2]
  | ex T hT φ ih =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      cases natCode_injective h.1
      rw [ih _ h.2]
  | nu m hm φ ih =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      cases natCode_injective h.1
      rw [ih _ h.2]
  | goto t ha φ ih =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      cases natCode_injective h.1
      rw [ih _ h.2]
  | opn y hy φ ih =>
      cases ψ <;> simp only [WFF.code, Code.node.injEq, Code.leaf.injEq, Nat.reduceEqDiff,
        false_and, true_and] at h
      cases natCode_injective h.1
      rw [ih _ h.2]

instance (Γ : Ctx) : Countable (WFF σ Γ) :=
  Function.Injective.countable (f := WFF.code) (fun φ ψ h => WFF.code_inj φ ψ h)

instance : Countable (Hyp σ) := inferInstanceAs (Countable (Σ Γ : Ctx, WFF σ Γ))

end Formulas

end V14
