import QML.QML_v13_Ctx

/-!
# QML v13 — terms

As v12m's terms (spec §5.1), over the stacked contexts.
* `var`: a visible address of base type (`Ctx.ty`).  Variables of other types are reached through
  their components and items (η-expansion, later).
* `boxtm t`: a necessary object, from a term `t` of the layer above (`Ctx.push`).
* `diatm x t`: a possible object built on the possible object `x : ◇X`, from a term `t` of the layer
  above with `x`'s content `x.dia` opened there.  Its annotation records `x`.
-/

namespace V13

variable [ModalSys]

mutual
  /-- Function symbols applied to some of their arguments. -/
  inductive Func (σ : Signature) : Ctx → ℕ → Type where
    | F {Γ : Ctx} {n : ℕ} (f : {f : σ.FuncSyms // σ.funcArity f = n}) : Func σ Γ n
    | eval {Γ : Ctx} {n : ℕ} : Func σ Γ (n + 1) → Term σ Γ .Var .var → Func σ Γ n

  /-- ⭐**Terms**, typed and annotated. -/
  inductive Term (σ : Signature) : Ctx → (T : VarType) → Ann T → Type where
    | var {Γ : Ctx} (v : VarSymb) (h : Γ.ty v = some .Var) : Term σ Γ .Var .var
    | func {Γ : Ctx} : Func σ Γ 0 → Term σ Γ .Var .var
    | unit {Γ : Ctx} : Term σ Γ .VTypeOne .one
    | pair {Γ : Ctx} {A B : VarType} {a : Ann A} {b : Ann B} :
        Term σ Γ A a → Term σ Γ B b → Term σ Γ (.VTypeProd A B) (.prod a b)
    | boxtm {Γ : Ctx} {A : VarType} {a : Ann A} :
        Term σ Γ.push A a → Term σ Γ (.VTypeBox A) (.box a)
    | diatm {Γ : Ctx} {A : VarType} {a : Ann A} (x : VarSymb)
        (hx : ∃ X, Γ.ty x = some (.VTypeDia X)) :
        Term σ (Γ.push.openW (.step x .dia)) A a → Term σ Γ (.VTypeDia A) (.dia x a)
end

end V13
