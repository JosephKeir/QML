import QML.QML_v12m_Symbols

/-!
# QML v12m — terms

Terms are typed intrinsically by a plain type and its witness annotation.  Only base-typed
addresses are terms; modal, pair and unit terms are built by their constructors.  Annotations are
plain constructor applications (`boxtm : … → Term σ Γ (□A) (.box a)`), so `DecidableEq` derives.
-/

namespace V12M

structure Signature where
  FuncSyms : Type
  RelSyms : Type
  funcArity : FuncSyms → ℕ
  relArity : RelSyms → ℕ
  [decEqF : DecidableEq FuncSyms]
  [decEqR : DecidableEq RelSyms]

attribute [instance] Signature.decEqF Signature.decEqR

variable [ModalSys]

mutual
  inductive Func (σ : Signature) : Ctx → ℕ → Type where
    | F {Γ : Ctx} {n : ℕ} (f : {f : σ.FuncSyms // σ.funcArity f = n}) : Func σ Γ n
    | eval {Γ : Ctx} {n : ℕ} : Func σ Γ (n + 1) → Term σ Γ .Var .var → Func σ Γ n
  deriving DecidableEq

  inductive Term (σ : Signature) : Ctx → (T : VarType) → Ann T → Type where
    | var {Γ : Ctx} (v : VarSymb) (h : Γ.ref v = some .Var) : Term σ Γ .Var .var
    | func {Γ : Ctx} : Func σ Γ 0 → Term σ Γ .Var .var
    | unit {Γ : Ctx} : Term σ Γ .VTypeOne .one
    | pair {Γ : Ctx} {A B : VarType} {a : Ann A} {b : Ann B} :
        Term σ Γ A a → Term σ Γ B b → Term σ Γ (.VTypeProd A B) (.prod a b)
    | boxtm {Γ : Ctx} {A : VarType} {a : Ann A} :
        Term σ Γ.boxIn A a → Term σ Γ (.VTypeBox A) (.box a)
    /-- `x` is the promoted witness: `x : ◇X` outside, its content `x.dia : X` inside. -/
    | diatm {Γ : Ctx} {A : VarType} {a : Ann A} (x : VarSymb)
        (hx : ∃ X, Γ.ref x = some (.VTypeDia X)) :
        Term σ (Γ.diaIn x) A a → Term σ Γ (.VTypeDia A) (.dia x a)
  deriving DecidableEq
end

/-! ## Weakening -/

mutual
  def Func.mono {σ : Signature} : {Γ Γ' : Ctx} → Γ.Le Γ' → {n : ℕ} → Func σ Γ n → Func σ Γ' n
    | _, _, _, _, .F f => .F f
    | _, _, h, _, .eval g t => .eval (Func.mono h g) (Term.mono h t)

  /-- ⭐Moving to a context with more visible positions: annotations untouched. -/
  def Term.mono {σ : Signature} : {Γ Γ' : Ctx} → Γ.Le Γ' → {T : VarType} → {a : Ann T} →
      Term σ Γ T a → Term σ Γ' T a
    | _, _, h, _, _, .var v hv => .var v (h.ref hv)
    | _, _, h, _, _, .func f => .func (Func.mono h f)
    | _, _, _, _, _, .unit => .unit
    | _, _, h, _, _, .pair s t => .pair (Term.mono h s) (Term.mono h t)
    | _, _, h, _, _, .boxtm t => .boxtm (Term.mono h.boxIn t)
    | _, _, h, _, _, .diatm x hx t =>
        .diatm x (hx.imp fun _ hX => h.ref hX) (Term.mono (h.diaIn x) t)
end

mutual
  theorem Func.mono_mono {σ : Signature} {Γ₁ Γ₂ Γ₃ : Ctx} (h₁ : Γ₁.Le Γ₂) (h₂ : Γ₂.Le Γ₃) :
      {n : ℕ} → (f : Func σ Γ₁ n) → Func.mono h₂ (Func.mono h₁ f) = Func.mono (h₁.trans h₂) f
    | _, .F _ => rfl
    | _, .eval g t => by
        change Func.eval (Func.mono h₂ (Func.mono h₁ g)) (Term.mono h₂ (Term.mono h₁ t)) = _
        rw [Func.mono_mono h₁ h₂ g, Term.mono_mono h₁ h₂ t]
        rfl
    termination_by structural _ f => f

  theorem Term.mono_mono {σ : Signature} {Γ₁ Γ₂ Γ₃ : Ctx} (h₁ : Γ₁.Le Γ₂) (h₂ : Γ₂.Le Γ₃) :
      {T : VarType} → {a : Ann T} → (t : Term σ Γ₁ T a) →
      Term.mono h₂ (Term.mono h₁ t) = Term.mono (h₁.trans h₂) t
    | _, _, .var _ _ => rfl
    | _, _, .func f => by
        change Term.func (Func.mono h₂ (Func.mono h₁ f)) = _
        rw [Func.mono_mono h₁ h₂ f]
        rfl
    | _, _, .unit => rfl
    | _, _, .pair s t => by
        change Term.pair (Term.mono h₂ (Term.mono h₁ s)) (Term.mono h₂ (Term.mono h₁ t)) = _
        rw [Term.mono_mono h₁ h₂ s, Term.mono_mono h₁ h₂ t]
        rfl
    | _, _, .boxtm t => by
        change Term.boxtm (Term.mono h₂.boxIn (Term.mono h₁.boxIn t)) = _
        rw [Term.mono_mono h₁.boxIn h₂.boxIn t]
        rfl
    | _, _, .diatm x _ t => by
        change Term.diatm x _ (Term.mono (h₂.diaIn x) (Term.mono (h₁.diaIn x) t)) = _
        rw [Term.mono_mono (h₁.diaIn x) (h₂.diaIn x) t]
        rfl
    termination_by structural _ _ t => t
end

mutual
  theorem Func.mono_inj {σ : Signature} {Γ Γ' : Ctx} (h : Γ.Le Γ') :
      {n : ℕ} → {f g : Func σ Γ n} → Func.mono h f = Func.mono h g → f = g
    | _, .F _, .F _, e => by cases e; rfl
    | _, .eval f t, .eval g s, e => by
        change Func.eval (Func.mono h f) (Term.mono h t) =
          Func.eval (Func.mono h g) (Term.mono h s) at e
        rw [Func.eval.injEq] at e
        rw [Func.mono_inj h e.1, Term.mono_inj h e.2]
    | _, .F _, .eval _ _, e => by cases e
    | _, .eval _ _, .F _, e => by cases e

  /-- ⭐Weakening is injective. -/
  theorem Term.mono_inj {σ : Signature} {Γ Γ' : Ctx} (h : Γ.Le Γ') :
      {T : VarType} → {a : Ann T} → {t s : Term σ Γ T a} → Term.mono h t = Term.mono h s → t = s
    | _, _, .var _ _, .var _ _, e => by cases e; rfl
    | _, _, .func f, .func g, e => by
        change Term.func (Func.mono h f) = Term.func (Func.mono h g) at e
        rw [Term.func.injEq] at e
        rw [Func.mono_inj h e]
    | _, _, .var _ _, .func _, e => by cases e
    | _, _, .func _, .var _ _, e => by cases e
    | _, _, .unit, .unit, _ => rfl
    | _, _, .pair t₁ t₂, .pair s₁ s₂, e => by
        change Term.pair (Term.mono h t₁) (Term.mono h t₂) =
          Term.pair (Term.mono h s₁) (Term.mono h s₂) at e
        rw [Term.pair.injEq] at e
        rw [Term.mono_inj h e.1, Term.mono_inj h e.2]
    | _, _, .boxtm t, .boxtm s, e => by
        change Term.boxtm (Term.mono h.boxIn t) = Term.boxtm (Term.mono h.boxIn s) at e
        rw [Term.boxtm.injEq] at e
        rw [Term.mono_inj h.boxIn e]
    | _, _, .diatm x _ t, .diatm _ _ s, e => by
        change Term.diatm x _ (Term.mono (h.diaIn x) t) =
          Term.diatm x _ (Term.mono (h.diaIn x) s) at e
        rw [Term.diatm.injEq] at e
        rw [Term.mono_inj (h.diaIn x) e]
end

/-- Weakening by a fresh root. -/
def Term.weaken {σ : Signature} {Γ : Ctx} {r : Root} (hr : Γ (.root r) = none) (T : VarType)
    {S : VarType} {a : Ann S} (t : Term σ Γ S a) : Term σ (Γ.insert r T) S a :=
  Term.mono (Ctx.le_insert hr T) t


/-- ⭐At a `◇`-free type the annotation is unique (`Ann.eq_of_diaFree`), so a term may be read at any
    of them.  This is the only bookkeeping `◇`-freeness costs: `eqRec` compares terms at **one**
    annotation, and two η-expansions of different addresses carry syntactically different ones. -/
def Term.castAnn {σ : Signature} {Γ : Ctx} {A : VarType} (hA : A.diaFree = true) {a a' : Ann A}
    (t : Term σ Γ A a) : Term σ Γ A a' :=
  Ann.eq_of_diaFree hA a a' ▸ t


/-- Reading a term at another annotation, as a `Sigma` equation: what the substitution lemmas
    produce and what `eqRec_congr` consumes. -/
theorem Term.sigma_castAnn {σ : Signature} {Γ : Ctx} {A : VarType} (hA : A.diaFree = true)
    {a a' : Ann A} (t : Term σ Γ A a) :
    (⟨a, t⟩ : Σ b, Term σ Γ A b) = ⟨a', Term.castAnn (a' := a') hA t⟩ := by
  obtain rfl := Ann.eq_of_diaFree hA a a'
  rfl

end V12M
