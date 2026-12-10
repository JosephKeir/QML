import QML.QML_v14_Terms

/-!
# QML v14 — formulas

The formers (`docs/v14-plan.md` §2.2): atoms, `=` at base type, the connectives, `∀`/`∃` at the
focus over any well-formed type, and the three modal formers:
* `ν_m φ`: `φ` at every successor of the held world `m`, a new branch (`Ctx.nu`); the focus stays;
* `goto t φ`: `φ` at `t`, one move from the focus (`Ctx.goto`);
* `◇⁰_y φ`: the possible content `y` is present where it lives, and `φ` holds with it opened
  (`Ctx.openW`); the focus is not involved.

Derived: `¬`, `□φ := ν. goto ▢0 φ`, `◇ := ¬□¬`, `◇_x φ := ◇◇⁰_{x.dia ▢0} φ`, `□_x := ¬◇_x¬`.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Moves into a new branch -/

/-- ⭐**Going up a new branch is a move.** -/
theorem View.arrow_addChild (V : View) (m : Pos) (hm : V.tree.Has m) (f : Bool) :
    (V.addChild m hm f).tree.Arrow m (V.newAt m) :=
  .up ((Tree.le_add (V.not_has_bd _) f).sk.has _ hm) ⟨Layer.new f, if_pos rfl⟩

/-- ⭐**A possible object held at `m` has a possible content up a new branch of `m`.** -/
theorem View.wit_addChild (V : View) (m : Pos) (hm : V.tree.Has m) (f : Bool) {x : Addr}
    {X : V14.Ty} (hx : V.tree.Ref x (.dia X)) (hp : x.pos = .free m) :
    (V.addChild m hm f).tree.Wit (.step x (.dia (.free (V.newAt m)))) (X.inst 0 (V.newAt m)) := by
  refine ⟨X, (Tree.le_add (V.not_has_bd _) f).ref hx, ?_, rfl⟩
  change Tree.ArrowW _ x.pos _
  rw [hp]
  exact V.arrow_addChild m hm f

namespace Ctx

/-- `ν_m`'s new branch is one move from `m`. -/
theorem arrow_nu (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) : (Γ.nu m hm).tree.Arrow m (Γ.newAt m) :=
  Γ.toView.arrow_addChild m hm false

/-- The possible content, up `ν`'s new branch at the focus, of a possible object held here. -/
abbrev cont (Γ : Ctx) (x : Addr) : Addr := .step x (.dia (.free (Γ.newAt Γ.focus)))

theorem wit_cont (Γ : Ctx) {x : Addr} (hx : ∃ X, Γ.toView.Ty x (.dia X)) :
    ∃ X, (Γ.nu Γ.focus Γ.here).tree.Wit (Γ.cont x) X :=
  hx.elim fun _ h => ⟨_, Γ.toView.wit_addChild _ Γ.here false h.2 h.1⟩

end Ctx

/-! ## Formulas -/

/-- Relation symbols applied to some of their arguments. -/
inductive Rel (σ : Signature) : View → ℕ → Type where
  | R {V : View} {n : ℕ} (r : {r : σ.RelSyms // σ.relArity r = n}) : Rel σ V n
  | eval {V : View} {n : ℕ} : Rel σ V (n + 1) → Term σ V .base → Rel σ V n

/-- ⭐**Formulas** at a context. -/
inductive WFF (σ : Signature) : Ctx → Type where
  | atom {Γ : Ctx} : Rel σ Γ.toView 0 → WFF σ Γ
  | eq {Γ : Ctx} : Term σ Γ.toView .base → Term σ Γ.toView .base → WFF σ Γ
  | top {Γ : Ctx} : WFF σ Γ
  | bot {Γ : Ctx} : WFF σ Γ
  | and {Γ : Ctx} : WFF σ Γ → WFF σ Γ → WFF σ Γ
  | or {Γ : Ctx} : WFF σ Γ → WFF σ Γ → WFF σ Γ
  | imp {Γ : Ctx} : WFF σ Γ → WFF σ Γ → WFF σ Γ
  /-- `∀x:T φ`: every object of `T` at the focus. -/
  | all {Γ : Ctx} (T : Ty) (hT : Γ.toView.WfTy T) :
      WFF σ (Γ.bind T (hT.supp Γ.good Γ.here)) → WFF σ Γ
  /-- `∃x:T φ`: some object of `T` at the focus. -/
  | ex {Γ : Ctx} (T : Ty) (hT : Γ.toView.WfTy T) :
      WFF σ (Γ.bind T (hT.supp Γ.good Γ.here)) → WFF σ Γ
  /-- `ν_m φ`: `φ` at every successor of the held world `m`, a new branch; the focus stays. -/
  | nu {Γ : Ctx} (m : Pos) (hm : Γ.tree.Has m) : WFF σ (Γ.nu m hm) → WFF σ Γ
  /-- `goto t φ`: `φ` at `t`, one move from the focus. -/
  | goto {Γ : Ctx} (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) : WFF σ (Γ.goto t ha) → WFF σ Γ
  /-- `◇⁰_y φ`: the possible content `y` is present where it lives, and `φ` holds with it. -/
  | opn {Γ : Ctx} (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) : WFF σ (Γ.openW y hy) → WFF σ Γ

namespace WFF

variable {σ : Signature} {Γ : Ctx}

/-- Negation. -/
abbrev neg (φ : WFF σ Γ) : WFF σ Γ := .imp φ .bot

/-- `□`'s body context: the new branch at the focus, moved to. -/
abbrev boxCtx (Γ : Ctx) : Ctx :=
  (Γ.nu Γ.focus Γ.here).goto (Γ.newAt Γ.focus) (Γ.arrow_nu Γ.focus Γ.here)

/-- ⭐**`□φ := ν. goto ▢0 φ`.** -/
abbrev box (φ : WFF σ (boxCtx Γ)) : WFF σ Γ := .nu _ Γ.here (.goto _ (Γ.arrow_nu _ Γ.here) φ)

/-- `◇φ := ¬□¬φ`. -/
abbrev dia (φ : WFF σ (boxCtx Γ)) : WFF σ Γ := (box φ.neg).neg

/-- `◇_x`'s body context: `□`'s, with `x`'s content there opened. -/
abbrev diaXCtx (Γ : Ctx) (x : Addr) (hx : ∃ X, Γ.toView.Ty x (.dia X)) : Ctx :=
  (boxCtx Γ).openW (Γ.cont x) (Γ.wit_cont hx)

/-- ⭐**`◇_x φ := ◇◇⁰_{x.dia ▢0} φ`**: some successor where `x`'s content is present, with `φ` of
    it. -/
abbrev diaX (x : Addr) (hx : ∃ X, Γ.toView.Ty x (.dia X)) (φ : WFF σ (diaXCtx Γ x hx)) :
    WFF σ Γ :=
  dia (.opn (Γ.cont x) (Γ.wit_cont hx) φ)

/-- `□_x φ := ¬◇_x¬φ`. -/
abbrev boxX (x : Addr) (hx : ∃ X, Γ.toView.Ty x (.dia X)) (φ : WFF σ (diaXCtx Γ x hx)) :
    WFF σ Γ :=
  (diaX x hx φ.neg).neg

end WFF

end V14
