import QML.QML_v13_Ctx

/-!
# QML v13 — terms

As v12m's terms (spec §5.1), over the stacked contexts, without annotations (spec D14).
* `var`: a visible address of base type (`Ctx.ty`).  Variables of other types are reached through
  their components and items (η-expansion, later).
* `boxtm t`: a necessary object, from a term `t` of the layer above (`Ctx.push`).
* `diatm y t`: a possible object built on the content `y`, one layer up, of a possible object held
  here (`Ctx.Poss`), from a term `t` there with `y` opened (spec D17).  It is present where `y` is:
  a term redescribes contents, and never makes a new extent (D18).
-/

namespace V13

variable [ModalSys]

mutual
  /-- Function symbols applied to some of their arguments. -/
  inductive Func (σ : Signature) : Ctx → ℕ → Type where
    | F {Γ : Ctx} {n : ℕ} (f : {f : σ.FuncSyms // σ.funcArity f = n}) : Func σ Γ n
    | eval {Γ : Ctx} {n : ℕ} : Func σ Γ (n + 1) → Term σ Γ .Var → Func σ Γ n

  /-- ⭐**Terms**, typed. -/
  inductive Term (σ : Signature) : Ctx → VarType → Type where
    | var {Γ : Ctx} (v : VarSymb) (h : Γ.ty v = some .Var) : Term σ Γ .Var
    | func {Γ : Ctx} : Func σ Γ 0 → Term σ Γ .Var
    | unit {Γ : Ctx} : Term σ Γ .VTypeOne
    | pair {Γ : Ctx} {A B : VarType} : Term σ Γ A → Term σ Γ B → Term σ Γ (.VTypeProd A B)
    | boxtm {Γ : Ctx} {A : VarType} : Term σ Γ.push A → Term σ Γ (.VTypeBox A)
    | diatm {Γ : Ctx} {A : VarType} (y : VarSymb) (hy : ∃ X, Γ.Poss y X) :
        Term σ (Γ.push.openW y) A → Term σ Γ (.VTypeDia A)
end

end V13
