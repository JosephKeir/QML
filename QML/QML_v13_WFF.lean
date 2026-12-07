import QML.QML_v13_Terms

/-!
# QML v13 — formulas

The uniform formers (spec §2.1, §5.4, D2, D6): atoms, `=` at `Var`, the connectives, `∀ⁱ`/`∃ⁱ`
(locally nameless: the slot's name is the number of binders in scope; the slot at the walk's node
`i` steps back, spec §5.20), `□` (up a new branch,
`Ctx.push`), `◇⁰_y` (the witness `y` opened at the focus, `Ctx.openW`) and `⇑` (the last move
undone,
`Ctx.down`).

Defined, not primitive: `¬`, `◇ := ¬□¬`, `◇_x := ◇◇⁰_{x.dia}` (D2), `□⁰`, and later `≡`.
-/

namespace V13

variable [ModalSys]

/-- Relation symbols applied to some of their arguments. -/
inductive Rel (σ : Signature) : View → ℕ → Type where
  | R {V : View} {n : ℕ} (r : {r : σ.RelSyms // σ.relArity r = n}) : Rel σ V n
  | eval {V : View} {n : ℕ} : Rel σ V (n + 1) → Term σ V .Var → Rel σ V n

/-- ⭐**Formulas** at a context. -/
inductive WFF (σ : Signature) : Ctx → Type where
  | atom {Γ : Ctx} : Rel σ Γ.toView 0 → WFF σ Γ
  | eq {Γ : Ctx} : Term σ Γ.toView .Var → Term σ Γ.toView .Var → WFF σ Γ
  | top {Γ : Ctx} : WFF σ Γ
  | bot {Γ : Ctx} : WFF σ Γ
  | and {Γ : Ctx} : WFF σ Γ → WFF σ Γ → WFF σ Γ
  | or {Γ : Ctx} : WFF σ Γ → WFF σ Γ → WFF σ Γ
  | imp {Γ : Ctx} : WFF σ Γ → WFF σ Γ → WFF σ Γ
  /-- `∀ⁱx:A φ`: every object of type `A` at the walk's node `i` steps back (`i = 0`: here). -/
  | allAt {Γ : Ctx} (i : ℕ) (hi : i ≤ Γ.past.length) (T : VarType) :
      WFF σ (Γ.bindAt i T) → WFF σ Γ
  /-- `∃ⁱx:A φ`: some object of type `A` at the walk's node `i` steps back. -/
  | exAt {Γ : Ctx} (i : ℕ) (hi : i ≤ Γ.past.length) (T : VarType) :
      WFF σ (Γ.bindAt i T) → WFF σ Γ
  /-- `□φ`: `φ` at every successor, up a new branch. -/
  | box {Γ : Ctx} : WFF σ Γ.push → WFF σ Γ
  /-- `◇⁰_y φ`: the witness `y` is present here, and `φ` holds with its content. -/
  | optx {Γ : Ctx} (y : VarSymb) (hy : ∃ X, Γ.Wit y X) : WFF σ (Γ.openW y hy) → WFF σ Γ
  /-- `⇑φ`: `φ` where the last move came from. -/
  | up {Γ : Ctx} (hh : Γ.past ≠ []) : WFF σ (Γ.down hh) → WFF σ Γ

namespace WFF

variable {σ : Signature} {Γ : Ctx}

/-- `∀x:A φ`: the binder here (`∀⁰`). -/
abbrev all (T : VarType) (φ : WFF σ (Γ.bind T)) : WFF σ Γ := .allAt 0 (Nat.zero_le _) T φ

/-- `∃x:A φ`: the binder here (`∃⁰`). -/
abbrev ex (T : VarType) (φ : WFF σ (Γ.bind T)) : WFF σ Γ := .exAt 0 (Nat.zero_le _) T φ

/-- Negation. -/
abbrev neg (φ : WFF σ Γ) : WFF σ Γ := .imp φ .bot

/-- `◇φ := ¬□¬φ`. -/
abbrev dia (φ : WFF σ Γ.push) : WFF σ Γ := (WFF.box φ.neg).neg

/-- `□⁰_y φ := ¬◇⁰_y¬φ`. -/
abbrev boxOpt (y : VarSymb) (hy : ∃ X, Γ.Wit y X) (φ : WFF σ (Γ.openW y hy)) : WFF σ Γ :=
  (WFF.optx y hy φ.neg).neg

/-- ⭐**`◇_x φ := ◇◇⁰_{x.dia} φ`** (D2): some successor where `x`'s content is present, with `φ`
    of it.  `hy` says that `x.dia` is a witness up the new branch. -/
abbrev diaX (x : VarSymb) (hy : ∃ X, Γ.push.Wit (.step x (.dia Γ.new)) X)
    (φ : WFF σ (Γ.push.openW (.step x (.dia Γ.new)) hy)) : WFF σ Γ :=
  WFF.dia (WFF.optx (.step x (.dia Γ.new)) hy φ)

/-- `□_x φ := ¬◇_x¬φ`. -/
abbrev boxX (x : VarSymb) (hy : ∃ X, Γ.push.Wit (.step x (.dia Γ.new)) X)
    (φ : WFF σ (Γ.push.openW (.step x (.dia Γ.new)) hy)) : WFF σ Γ :=
  (diaX x hy φ.neg).neg

end WFF

end V13
