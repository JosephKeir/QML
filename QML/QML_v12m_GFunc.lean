import QML.QML_v12m_Terms

/-!
# QML v12m — the function algebra

`GFunc σ A B`: the definable maps between types (moved from `QML_v12m_Model`, which evaluates them
in a frame, `GFunc.eval`).  Syntax: the proof library builds terms from them (`Canon.applyG`).
-/

namespace V12M

variable [ModalSys]


/-! ## The function algebra -/

/-- Definable maps between types. -/
inductive GFunc (σ : Signature) : VarType → VarType → Type where
  | id (A : VarType) : GFunc σ A A
  | comp {A B C : VarType} : GFunc σ B C → GFunc σ A B → GFunc σ A C
  | fst {A B : VarType} : GFunc σ (.VTypeProd A B) A
  | snd {A B : VarType} : GFunc σ (.VTypeProd A B) B
  | pair {A B C : VarType} : GFunc σ A B → GFunc σ A C → GFunc σ A (.VTypeProd B C)
  | unit (A : VarType) : GFunc σ A .VTypeOne
  | func {A : VarType} (f : σ.FuncSyms) :
      (Fin (σ.funcArity f) → GFunc σ A .Var) → GFunc σ A .Var
  /-- Apply a map inside a box. -/
  | boxMap {A B : VarType} : GFunc σ A B → GFunc σ (.VTypeBox A) (.VTypeBox B)
  /-- Two necessary objects make a necessary pair. -/
  | boxPair (A B : VarType) :
      GFunc σ (.VTypeProd (.VTypeBox A) (.VTypeBox B)) (.VTypeBox (.VTypeProd A B))
  /-- The necessary unit. -/
  | boxUnit : GFunc σ .VTypeOne (.VTypeBox .VTypeOne)
  /-- Apply a map inside a diamond. -/
  | diaMap {A B : VarType} : GFunc σ A B → GFunc σ (.VTypeDia A) (.VTypeDia B)
  /-- A necessary object rides along inside a possible one. -/
  | strength (A B : VarType) :
      GFunc σ (.VTypeProd (.VTypeBox A) (.VTypeDia B)) (.VTypeDia (.VTypeProd A B))
  /-- Under T: a necessary object read at the current world. -/
  | extract {A : VarType} (hT : ModalSys.T = true) : GFunc σ (.VTypeBox A) A
  /-- Under 4: a necessary object kept at each accessible world. -/
  | dup {A : VarType} (hF : ModalSys.Four = true) :
      GFunc σ (.VTypeBox A) (.VTypeBox (.VTypeBox A))
  /-- Under 4: a possible object kept, restricted, at each accessible world (staged: without T,
      docs §3 4, Finding 4). -/
  | dkeep {A : VarType} (hF : ModalSys.Four = true) :
      GFunc σ (.VTypeDia A) (.VTypeBox (.VTypeDia A))

/-- Under 4, keep an object of a keepable type: `dup` for a necessary object, `dkeep` for a
    possible one. -/
def GFunc.keep {σ : Signature} (hF : ModalSys.Four = true) :
    {T : VarType} → T.keepable = true → GFunc σ T (.VTypeBox T)
  | .VTypeBox _, _ => .dup hF
  | .VTypeDia _, _ => .dkeep hF
  | .Var, h => False.elim (Bool.false_ne_true h)
  | .VTypeOne, h => False.elim (Bool.false_ne_true h)
  | .VTypeProd _ _, h => False.elim (Bool.false_ne_true h)

end V12M
