import QML.QML_v14_EqHLaws
import QML.QML_v14_DecEq

/-!
# QML v14 — countably many formulas

As V13's.  Over a signature with countably many function and relation symbols there are countably
many hypotheses (a context and a formula there).  Terms and formulas are encoded by
`QML_v14_DecEq`'s codes (`Term.dcode`, `WFF.dcode`: trees with data at the leaves, forgetting the
contexts, injective at each context); the codes are countable, their leaves read as numbers by
`natCode`.  Contexts are finite data, so they are countable too.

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

section Codes

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]

instance : Countable (Leaf σ) :=
  Function.Injective.countable
    (f := fun l : Leaf σ => match l with
      | .nat n => (Sum.inl n : ℕ ⊕ σ.FuncSyms ⊕ σ.RelSyms ⊕ Pos ⊕ Addr ⊕ Ty)
      | .func f => .inr (.inl f)
      | .rel r => .inr (.inr (.inl r))
      | .pos p => .inr (.inr (.inr (.inl p)))
      | .addr a => .inr (.inr (.inr (.inr (.inl a))))
      | .ty T => .inr (.inr (.inr (.inr (.inr T)))))
    (by intro a b h; cases a <;> cases b <;> simp_all)

/-- A code with data leaves, its leaves read as numbers. -/
noncomputable def DCode.toCode : DCode σ → Code
  | .leaf l => .leaf (natCode l)
  | .node t a b => .node t a.toCode b.toCode

theorem DCode.toCode_inj : ∀ a b : DCode σ, a.toCode = b.toCode → a = b
  | .leaf _, .leaf _, h => by
      cases natCode_injective (Code.leaf.inj h); rfl
  | .node _ a b, .node _ a' b', h => by
      simp only [DCode.toCode, Code.node.injEq] at h
      rw [h.1, DCode.toCode_inj a a' h.2.1, DCode.toCode_inj b b' h.2.2]
  | .leaf _, .node _ _ _, h | .node _ _ _, .leaf _, h => by cases h

instance : Countable (DCode σ) :=
  Function.Injective.countable (f := DCode.toCode) fun a b => DCode.toCode_inj a b

/-! ## Terms and formulas -/

instance (V : View) (T : Ty) : Countable (Term σ V T) :=
  Function.Injective.countable (f := Term.dcode) fun t s h => eq_of_heq (Term.dcode_inj t s h).2

instance (Γ : Ctx) : Countable (WFF σ Γ) :=
  Function.Injective.countable (f := WFF.dcode) (fun φ ψ h => WFF.dcode_inj φ ψ h)

instance : Countable (Hyp σ) := inferInstanceAs (Countable (Σ Γ : Ctx, WFF σ Γ))

end Codes

end V14
