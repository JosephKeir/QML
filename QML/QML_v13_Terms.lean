import QML.QML_v13_Ctx

/-!
# QML v13 — terms

Terms at a view (spec §5.1, §5.17): they do not depend on the route.
* `var`: a visible address of base type (`View.Ty`).  Variables of other types are reached through
  their components and values (η-expansion, later).
* `boxtm t`: a necessary object, from a term `t` up a new, frozen branch (`View.push`).
* `diatm y t`: a possible object built on the content `y`, up that branch, of a possible object held
  in the tree (`View.Poss`), from a term `t` there with `y` opened (spec D17).  It is present where
  `y` is: a term redescribes contents, and never makes a new extent (D18).
-/

namespace V13

variable [ModalSys]

mutual
  /-- Function symbols applied to some of their arguments. -/
  inductive Func (σ : Signature) : View → ℕ → Type where
    | F {V : View} {n : ℕ} (f : {f : σ.FuncSyms // σ.funcArity f = n}) : Func σ V n
    | eval {V : View} {n : ℕ} : Func σ V (n + 1) → Term σ V .Var → Func σ V n

  /-- ⭐**Terms**, typed. -/
  inductive Term (σ : Signature) : View → VarType → Type where
    | var {V : View} (v : VarSymb) (h : V.Ty v .Var) : Term σ V .Var
    | func {V : View} : Func σ V 0 → Term σ V .Var
    | unit {V : View} : Term σ V .VTypeOne
    | pair {V : View} {A B : VarType} : Term σ V A → Term σ V B → Term σ V (.VTypeProd A B)
    | boxtm {V : View} {A : VarType} : Term σ (V.push true) A → Term σ V (.VTypeBox A)
    | diatm {V : View} {A : VarType} (y : VarSymb) (hy : ∃ X, V.Poss y X) :
        Term σ (V.pushW y hy) A → Term σ V (.VTypeDia A)
end

end V13
