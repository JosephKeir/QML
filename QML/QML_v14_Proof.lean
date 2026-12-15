import QML.QML_v14_EqHDef

/-!
# QML v14 — natural deduction on trees

`docs/v14-plan.md` §2.2.  ⭐`Proof σ Γ H φ`: the formula `φ` at the context `Γ` (a tree and a
focus in it) from the hypotheses `H`.  Each hypothesis carries its own context; they all speak of
one tree, and soundness assumes their trees lie within the conclusion's.

* **Layer-local rules**: connectives, `∀`/`∃` at the focus, `=`.  `∀`-introduction and
  `∃`-elimination take a fresh free root (`WFF.instFresh`); `∀`-elimination and `∃`-introduction
  take any term of the slot's type at the focus (`WFF.inst`).  Variables are at base type only;
  an address of another type enters as its η-expansion (`Term.eta`).
* ⭐**`ν`**: introduction goes up a new branch of `m` (fresh for the hypotheses, whose trees lie
  within the old one); elimination sends that branch to any `l` one move from `m` (`ν`'s graft,
  `Ctx.nuE`).  The only rule that T, B, 4 and 5 will change, through `Tree.Arrow`.
* **`goto t`**: `φ` at `t` and `goto t φ` here are interchangeable.
* **`◇⁰_y`**: its introduction needs `y` opened (V13's `optx_intro`); its elimination opens it.
* **`⊥` is global**: at one place of the tree it gives anything at any other.
* ⭐**`use`**: a proof used in a larger context, its hypotheses proved there (weakening and cut).

K only: no D, no strong laws yet.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Contexts on one tree -/

/-- ⭐**`Γ` included in `Γ'`**: the same focus and next bound name, the tree grown. -/
structure Ctx.Inc (Γ Γ' : Ctx) : Prop where
  tree : Γ.tree.Le Γ'.tree
  focus : Γ'.focus = Γ.focus
  sd : Γ.sd = Γ'.sd

namespace Ctx.Inc

theorem refl (Γ : Ctx) : Γ.Inc Γ := ⟨.refl _, rfl, rfl⟩

theorem trans {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') : Γ.Inc Γ'' :=
  ⟨h.tree.trans h'.tree, h'.focus.trans h.focus, h.sd.trans h'.sd⟩

/-- Inclusion is a move along the identity. -/
theorem moves {Γ Γ' : Ctx} (h : Γ.Inc Γ') : Γ.Moves (fun p => p) Γ' (fun r => r.name) :=
  ⟨⟨h.focus, Tree.Moves.of_le h.tree⟩, h.sd⟩

end Ctx.Inc

/-- ⭐**Weakening**: a formula in a larger context. -/
def WFF.wk {Γ Γ' : Ctx} (φ : WFF σ Γ) (h : Γ.Inc Γ') : WFF σ Γ' := φ.move h.moves

namespace Ctx

theorem inc_addEntry (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) : Γ.Inc (Γ.addEntry T hT) :=
  ⟨Γ.le_addEntry T hT, rfl, (Tree.nextSlot_modify (f := Layer.addE T) (fun _ => rfl) _ _).symm⟩

theorem inc_nu (Δ : Ctx) (m : Pos) (hm : Δ.tree.Has m) : Δ.Inc (Δ.nu m hm) :=
  ⟨Tree.le_add (Δ.toView.not_has_bd m) false, rfl, rfl⟩

theorem inc_openW (Γ : Ctx) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) : Γ.Inc (Γ.openW y hy) :=
  ⟨Tree.le_openW Γ.tree y, rfl, (Tree.nextSlot_openW _ _).symm⟩

/-- ⭐**`ν`-elimination's move**: `ν_m`'s new branch sent to `l`, one move from `m`. -/
theorem nuE (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) {l : Pos} (ha : Γ.tree.Arrow m l) :
    (Γ.nu m hm).Moves (upd (fun p => p) (Γ.newAt m) l) Γ (fun r => r.name) := by
  refine ⟨⟨?_, (Tree.Moves.of_le (Tree.Le.refl Γ.tree)).graft Γ.good hm ha
    (fun _ => Γ.thawed l ha.has.2)⟩, rfl⟩
  change Γ.focus = upd (fun p => p) (Γ.newAt m) l Γ.focus
  rw [upd_ne (Γ.toView.ne_newAt Γ.here m)]

/-- ⭐**The lift's move**: `ν_m`'s new branch sent to `ν_t`'s, one move from `m` there. -/
theorem liftE (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) {t : Pos} (ht : Γ.tree.Has t)
    (ha : (Γ.nu t ht).tree.Arrow m (Γ.newAt t)) :
    (Γ.nu m hm).Moves (upd (fun p => p) (Γ.newAt m) (Γ.newAt t)) (Γ.nu t ht)
      (fun r => r.name) := by
  refine ⟨⟨?_, (Tree.Moves.of_le (Γ.inc_nu t ht).tree).graft Γ.good hm ha
    (fun _ => (Γ.nu t ht).thawed _ ha.has.2)⟩, rfl⟩
  change Γ.focus = upd (fun p => p) (Γ.newAt m) (Γ.newAt t) Γ.focus
  rw [upd_ne (Γ.toView.ne_newAt Γ.here m)]

/-- ⭐**A lift pair's new branch is one move from the focus.** -/
theorem liftArrow (Γ : Ctx) {k : Kind} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) :
    (Γ.nu t hl.has).tree.Arrow Γ.focus (Γ.newAt t) :=
  Tree.LiftK.succ ((Γ.nu t hl.has).thawed _ ((Γ.inc_nu t hl.has).tree.sk.has _ Γ.here))
    ((Γ.inc_nu t hl.has).tree.sk.liftK hl) (Γ.arrow_nu t hl.has)

/-- ⭐**The tree of `Δ` is within that of `Γ`.** -/
structure In (Δ Γ : Ctx) : Prop where
  tree : Δ.tree.Le Γ.tree
  sd : Δ.sd = Γ.sd

theorem In.refl (Γ : Ctx) : Γ.In Γ := ⟨.refl _, rfl⟩

theorem In.trans {Γ Γ' Γ'' : Ctx} (h : Γ.In Γ') (h' : Γ'.In Γ'') : Γ.In Γ'' :=
  ⟨h.tree.trans h'.tree, h.sd.trans h'.sd⟩

theorem Inc.in {Γ Γ' : Ctx} (h : Γ.Inc Γ') : Γ.In Γ' := ⟨h.tree, h.sd⟩

/-- ⭐**The focus of `Δ`, in the tree of `Γ`.** -/
def on (Δ Γ : Ctx) (h : Δ.In Γ) : Ctx where
  toView := ⟨Γ.tree, Γ.bd, Δ.focus, Γ.good, h.tree.sk.has _ Δ.here⟩
  thawed := Γ.thawed

theorem inc_on {Δ Γ : Ctx} (h : Δ.In Γ) : Δ.Inc (Δ.on Γ h) := ⟨h.tree, rfl, h.sd⟩

/-- Contexts with the same focus have the same place on a tree. -/
theorem on_focus {Γ Γ' C : Ctx} (hx : Γ.In C) (hx' : Γ'.In C) (e : Γ.focus = Γ'.focus) :
    Γ.on C hx = Γ'.on C hx' := by
  obtain ⟨⟨L, b, f, g, h⟩, th⟩ := Γ
  obtain ⟨⟨L', b', f', g', h'⟩, th'⟩ := Γ'
  dsimp only at e
  subst e
  rfl

end Ctx

/-! ## Hypotheses -/

/-- A hypothesis: a formula at its own context. -/
abbrev Hyp (σ : Signature) : Type := Σ Γ : Ctx, WFF σ Γ

/-- The hypotheses' trees are within the context's. -/
def HypsIn (H : List (Hyp σ)) (Γ : Ctx) : Prop := ∀ x ∈ H, x.1.In Γ

theorem HypsIn.mono {E : List (Hyp σ)} {Δ Δ' : Ctx} (h : HypsIn E Δ) (hle : Δ.In Δ') :
    HypsIn E Δ' := fun x hx => (h x hx).trans hle

theorem HypsIn.cons {E : List (Hyp σ)} {Δ : Ctx} (h : HypsIn E Δ) {x : Hyp σ} (hx : x.1.In Δ) :
    HypsIn (x :: E) Δ := fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (h y)

/-! ## The calculus -/

/-! ## The injectivity laws -/

/-- ⭐**The injectivity laws** (plan §7.2j): `pre` gives `post`, along an arrow `Γ.focus → t` of
    a kind whose flag is on.  `box`: necessary objects with the same value at `t` are `≡`
    (necessity of distinctness). -/
inductive LawInst {σ : Signature} (Γ : Ctx) : WFF σ Γ → WFF σ Γ → Prop
  | box {k : Kind} (hs : ModalSys.inj .box k = true) {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
      {B : Ty} (x y : Term σ Γ.toView (.nu B)) :
      LawInst Γ ((WFF.eqHNu x y).move (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.nu B) x y)
  /-- `dia`: possible objects both present at `t` with `≡` contents there are `≡`.  The premise
      is `νL`'s instance at `t` of `□(both present, ≡)`. -/
  | dia {k : Kind} (hs : ModalSys.inj .dia k = true) {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
      {A : Ty} (x y : Term σ Γ.toView (.dia A)) :
      LawInst Γ ((WFF.goto _ (Γ.arrow_nu Γ.focus Γ.here) (WFF.eqHDiaBoth x y)).move
        (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.dia A) x y)
  /-- `liftB`: necessary objects with the same values at every successor of `t` (one of the
      focus's by the lift pair) are `≡`.  The premise is `≡`'s `ν`-body taken at `t`. -/
  | liftB {k : Kind} (hs : ModalSys.inj .liftB k = true) {t : Pos}
      (hl : Γ.tree.LiftK k Γ.focus t) {B : Ty} (x y : Term σ Γ.toView (.nu B)) :
      LawInst Γ (.nu t hl.has ((WFF.eqHNu x y).move
        (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))) (WFF.eqH (.nu B) x y)
  /-- `liftD`: possible objects with the same presence and contents at every successor of `t`
      are `≡`. -/
  | liftD {k : Kind} (hs : ModalSys.inj .liftD k = true) {t : Pos}
      (hl : Γ.tree.LiftK k Γ.focus t) {A : Ty} (x y : Term σ Γ.toView (.dia A)) :
      LawInst Γ (.nu t hl.has ((WFF.eqHDiaNu x y).move
        (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))) (WFF.eqH (.dia A) x y)
  /-- `onto box` (step 5c), an axiom (premise `⊤`): every object of `B`'s value type at `t` is
      some `ν`-object's value there. -/
  | ontoBox {k : Kind} (hs : ModalSys.onto .box k = true) {t : Pos}
      (ha : Γ.tree.ArrowK k Γ.focus t) {B : Ty} (hT : Γ.toView.WfTy (B.inst 0 t))
      (hB : Γ.toView.WfTy (.nu B)) : LawInst Γ .top (WFF.ontoBox Γ ha.arrow hT hB)
  /-- `onto dia`, an axiom: every object of `A`'s content type at `t` is some possible object's
      content there. -/
  | ontoDia {k : Kind} (hs : ModalSys.onto .dia k = true) {t : Pos}
      (ha : Γ.tree.ArrowK k Γ.focus t) {A : Ty} (hT : Γ.toView.WfTy (.at (.free t) (A.inst 0 t)))
      (hA : Γ.toView.WfTy (.dia A)) : LawInst Γ .top (WFF.ontoDia Γ ha.arrow hT hA)
  /-- Strong D, an axiom: some possible object has a nonempty extent. -/
  | dStrong (hs : ModalSys.DStrongW = true) : LawInst Γ .top (WFF.dStrong Γ)

/-- ⭐**Natural deduction on trees**: the axioms' arrows are the tree's (`Tree.Arrow`), D's
    successors `D_open`'s.  Soundness assumes that the hypotheses lie within the
    conclusion's tree; every rule's premises grow that tree, except `use`, which checks it.  So a
    new branch or a new root is new for the hypotheses too. -/
inductive Proof (σ : Signature) : (Γ : Ctx) → List (Hyp σ) → WFF σ Γ → Type where
  /-- A hypothesis, at any context that includes its own. -/
  | ax {Γ Γ' : Ctx} {H : List (Hyp σ)} {ψ : WFF σ Γ'} (hm : ⟨Γ', ψ⟩ ∈ H) (h : Γ'.Inc Γ) :
      Proof σ Γ H (ψ.wk h)
  /-- ⭐**A proof used in a larger context**, its hypotheses proved there. -/
  | use {Γ Γ' : Ctx} {H H' : List (Hyp σ)} (h : Γ.Inc Γ') (hin : HypsIn H' Γ)
      (S : ∀ (i : ℕ) (x : Hyp σ), H'[i]? = some x → ∀ hx : x.1.In Γ',
        Proof σ (x.1.on Γ' hx) H (x.2.wk (Ctx.inc_on hx))) {φ : WFF σ Γ} :
      Proof σ Γ H' φ → Proof σ Γ' H (φ.wk h)
  | top_intro {Γ : Ctx} {H : List (Hyp σ)} : Proof σ Γ H .top
  /-- ⭐**`⊥` is global**: at one place of the tree it gives anything at any other. -/
  | bot_elim {Γ Γ' : Ctx} {H : List (Hyp σ)} (hL : Γ'.tree = Γ.tree) (φ : WFF σ Γ) :
      Proof σ Γ' H .bot → Proof σ Γ H φ
  | and_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H φ → Proof σ Γ H ψ → Proof σ Γ H (φ.and ψ)
  | and_elim1 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H (φ.and ψ) → Proof σ Γ H φ
  | and_elim2 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H (φ.and ψ) → Proof σ Γ H ψ
  | or_intro1 {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (ψ : WFF σ Γ) :
      Proof σ Γ H φ → Proof σ Γ H (φ.or ψ)
  | or_intro2 {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ) {ψ : WFF σ Γ} :
      Proof σ Γ H ψ → Proof σ Γ H (φ.or ψ)
  | or_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ χ : WFF σ Γ} :
      Proof σ Γ H (φ.or ψ) → Proof σ Γ (⟨Γ, φ⟩ :: H) χ → Proof σ Γ (⟨Γ, ψ⟩ :: H) χ →
      Proof σ Γ H χ
  | imp_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ (⟨Γ, φ⟩ :: H) ψ → Proof σ Γ H (φ.imp ψ)
  | imp_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof σ Γ H (φ.imp ψ) → Proof σ Γ H φ → Proof σ Γ H ψ
  | lem {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ) : Proof σ Γ H (φ.or φ.neg)
  /-- `∀`-introduction: the slot instantiated at a fresh root of the focus. -/
  | all_intro {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} :
      Proof σ (Γ.addEntry T hT) H φ.instFresh → Proof σ Γ H (.all T hT φ)
  /-- `∀`-elimination, at a term of the slot's type at the focus. -/
  | all_elim {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T) :
      Proof σ Γ H (.all T hT φ) → Proof σ Γ H (φ.inst t)
  /-- `∃`-introduction, at a term of the slot's type at the focus. -/
  | ex_intro {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T) :
      Proof σ Γ H (φ.inst t) → Proof σ Γ H (.ex T hT φ)
  /-- `∃`-elimination: a fresh root of the focus. -/
  | ex_elim {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} {χ : WFF σ Γ} :
      Proof σ Γ H (.ex T hT φ) →
      Proof σ (Γ.addEntry T hT) (⟨_, φ.instFresh⟩ :: H) (χ.wk (Γ.inc_addEntry T hT)) →
      Proof σ Γ H χ
  | eq_intro {Γ : Ctx} {H : List (Hyp σ)} (t : Term σ Γ.toView .base) : Proof σ Γ H (.eq t t)
  | eq_elim {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ (Γ.bind .base Tree.WfTy.base)}
      (s t : Term σ Γ.toView .base) :
      Proof σ Γ H (.eq s t) → Proof σ Γ H (φ.inst s) → Proof σ Γ H (φ.inst t)
  /-- ⭐**`ν`-introduction**: up a new branch of `m`. -/
  | nu_intro {Γ : Ctx} {H : List (Hyp σ)} {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} :
      Proof σ (Γ.nu m hm) H φ → Proof σ Γ H (.nu m hm φ)
  /-- ⭐**`ν`-elimination**: the new branch sent to any `l` one move from `m`. -/
  | nu_elim {Γ : Ctx} {H : List (Hyp σ)} {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)}
      {l : Pos} (ha : Γ.tree.Arrow m l) :
      Proof σ Γ H (.nu m hm φ) → Proof σ Γ H (φ.move (Γ.nuE m hm ha))
  | goto_intro {Γ : Ctx} {H : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} : Proof σ (Γ.goto t ha) H φ → Proof σ Γ H (.goto t ha φ)
  | goto_elim {Γ : Ctx} {H : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} : Proof σ Γ H (.goto t ha φ) → Proof σ (Γ.goto t ha) H φ
  /-- `◇⁰`-introduction, the content opened. -/
  | opn_intro {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      (ho : Γ.tree.Opened y) {φ : WFF σ (Γ.openW y hy)} :
      Proof σ (Γ.openW y hy) H φ → Proof σ Γ H (.opn y hy φ)
  /-- ⭐**`◇⁰`-elimination**: the content opened. -/
  | opn_elim {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} {χ : WFF σ Γ} :
      Proof σ Γ H (.opn y hy φ) →
      Proof σ (Γ.openW y hy) (⟨_, φ⟩ :: H) (χ.wk (Γ.inc_openW y hy)) → Proof σ Γ H χ
  /-- ⭐**D: a new branch anywhere** (V13's `D_open`): every world has a successor. -/
  | D_open {Γ : Ctx} {H : List (Hyp σ)} (hD : ModalSys.D = true) {m : Pos} (hm : Γ.tree.Has m)
      {χ : WFF σ Γ} : Proof σ (Γ.nu m hm) H (χ.wk (Γ.inc_nu m hm)) → Proof σ Γ H χ
  /-- ⭐**The strong laws** (plan §7.2j, step 5c): a law's premise gives its conclusion. -/
  | law {Γ : Ctx} {H : List (Hyp σ)} {pre post : WFF σ Γ} (hL : LawInst Γ pre post) :
      Proof σ Γ H pre → Proof σ Γ H post

end V14
