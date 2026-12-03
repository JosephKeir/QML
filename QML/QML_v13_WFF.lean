import QML.QML_v13_Terms

/-!
# QML v13 — formulas

The uniform formers (spec §2.1, §5.4, D2, D6): atoms, `=` at `Var`, the connectives, `∀`/`∃`
(locally nameless, binder depth `d`), `□` (a fresh layer, `Ctx.push`), `◇⁰_y` (the witness `y`
opened at the focus, `Ctx.openW`) and `⇑` (the focus one layer down, `Ctx.down`).

Defined, not primitive: `¬`, `◇ := ¬□¬`, `◇_x := ◇◇⁰_{x.dia}` (D2), `□⁰`, and later `≡`.
-/

namespace V13

variable [ModalSys]

/-- Relation symbols applied to some of their arguments. -/
inductive Rel (σ : Signature) : Ctx → ℕ → Type where
  | R {Γ : Ctx} {n : ℕ} (r : {r : σ.RelSyms // σ.relArity r = n}) : Rel σ Γ n
  | eval {Γ : Ctx} {n : ℕ} : Rel σ Γ (n + 1) → Term σ Γ .Var → Rel σ Γ n

/-- ⭐**Formulas** at a context, with `d` binders in scope. -/
inductive WFF (σ : Signature) : Ctx → ℕ → Type where
  | atom {Γ : Ctx} {d : ℕ} : Rel σ Γ 0 → WFF σ Γ d
  | eq {Γ : Ctx} {d : ℕ} : Term σ Γ .Var → Term σ Γ .Var → WFF σ Γ d
  | top {Γ : Ctx} {d : ℕ} : WFF σ Γ d
  | bot {Γ : Ctx} {d : ℕ} : WFF σ Γ d
  | and {Γ : Ctx} {d : ℕ} : WFF σ Γ d → WFF σ Γ d → WFF σ Γ d
  | or {Γ : Ctx} {d : ℕ} : WFF σ Γ d → WFF σ Γ d → WFF σ Γ d
  | imp {Γ : Ctx} {d : ℕ} : WFF σ Γ d → WFF σ Γ d → WFF σ Γ d
  | all {Γ : Ctx} {d : ℕ} (T : VarType) : WFF σ (Γ.bind d T) (d + 1) → WFF σ Γ d
  | ex {Γ : Ctx} {d : ℕ} (T : VarType) : WFF σ (Γ.bind d T) (d + 1) → WFF σ Γ d
  /-- `□φ`: `φ` at every successor, a fresh layer above the focus. -/
  | box {Γ : Ctx} {d : ℕ} : WFF σ Γ.push d → WFF σ Γ d
  /-- `◇⁰_y φ`: the witness `y` is present here, and `φ` holds with its content. -/
  | optx {Γ : Ctx} {d : ℕ} (y : VarSymb) (hy : ∃ X, Γ.wit y = some X) :
      WFF σ (Γ.openW y) d → WFF σ Γ d
  /-- `⇑φ`: `φ` at the layer below (the world this one was entered from). -/
  | up {Γ : Ctx} {d : ℕ} (hh : 0 < Γ.focus) : WFF σ Γ.down d → WFF σ Γ d

namespace WFF

variable {σ : Signature} {Γ : Ctx} {d : ℕ}

/-- Negation. -/
abbrev neg (φ : WFF σ Γ d) : WFF σ Γ d := .imp φ .bot

/-- `◇φ := ¬□¬φ`. -/
abbrev dia (φ : WFF σ Γ.push d) : WFF σ Γ d := (WFF.box φ.neg).neg

/-- `□⁰_y φ := ¬◇⁰_y¬φ`. -/
abbrev boxOpt (y : VarSymb) (hy : ∃ X, Γ.wit y = some X) (φ : WFF σ (Γ.openW y) d) :
    WFF σ Γ d :=
  (WFF.optx y hy φ.neg).neg

/-- ⭐**`◇_x φ := ◇◇⁰_{x.dia} φ`** (D2): some successor where `x`'s content is present, with `φ`
    of it.  `hy` says that `x.dia` is a witness of the layer above. -/
abbrev diaX (x : VarSymb) (hy : ∃ X, Γ.push.wit (.step x (.dia 1)) = some X)
    (φ : WFF σ (Γ.push.openW (.step x (.dia 1))) d) : WFF σ Γ d :=
  WFF.dia (WFF.optx (.step x (.dia 1)) hy φ)

/-- `□_x φ := ¬◇_x¬φ`. -/
abbrev boxX (x : VarSymb) (hy : ∃ X, Γ.push.wit (.step x (.dia 1)) = some X)
    (φ : WFF σ (Γ.push.openW (.step x (.dia 1))) d) : WFF σ Γ d :=
  (diaX x hy φ.neg).neg

end WFF

end V13
