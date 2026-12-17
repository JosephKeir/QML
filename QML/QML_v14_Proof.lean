import QML.QML_v14_EqHDef

/-!
# QML v14 — natural deduction on trees

`docs/v14-plan.md` §2.2.  ⭐`Proof.Raw σ Γ H φ`: the formula `φ` at the context `Γ` (a tree and a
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

/-! ## The lift onto laws' formulas -/

/-- `□A` as the lift rows read it: `ν.@▢0 A`, each value held where it is formed. -/
abbrev Ty.boxT (A : Ty) : Ty := .nu (.at (.bnd 0) A)

/-- A lift pair from the focus, in the two binders' context. -/
theorem Ctx.liftK_bind₂ (Γ : Ctx) {k : Kind} {T U : Ty} {t : Pos}
    (hl : Γ.tree.LiftK k Γ.focus t) (hT : Γ.toView.WfTy T) (hU : Γ.toView.WfTy U) :
    (Γ.bind₂ hT hU).tree.LiftK k (Γ.bind₂ hT hU).focus t :=
  (Γ.le_bind₂ hT hU).sk.liftK hl

/-- The forward lift law's `ν_t`. -/
abbrev Ctx.liftNu (Γ : Ctx) {k : Kind} {T U : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.toView.WfTy T) (hU : Γ.toView.WfTy U) : Ctx :=
  (Γ.bind₂ hT hU).nu t (Γ.liftK_bind₂ hl hT hU).has

/-- ⭐**The forward lift onto law for `□A`** (step 5c, strong 4's lift), at a lift pair
    `(Γ.focus, t)` with `t` one move on: every `□A` object at `t` is the lift of one at the focus,
    `∀n : @t □A. ∃o : □A. ν_t. goto ▢0 ((o.app ▢0).at ▢0 ≡ ((n.at t).app ▢0).at ▢0)`. -/
def WFF.ontoLiftB (Γ : Ctx) {k : Kind} {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) A.boxT)) (hB : Γ.toView.WfTy A.boxT) : WFF σ Γ :=
  have hl₂ := Γ.liftK_bind₂ hl hT hB
  have hu := (Γ.bind₂ hT hB).liftArrow hl₂
  have hX : (Γ.liftNu hl hT hB).tree.WfTy ((Γ.bind₂ hT hB).newAt t)
      (A.inst 0 ((Γ.bind₂ hT hB).newAt t)) :=
    (Tree.WfTy.at_inv ((Tree.WfTy.at_inv (hT.mono (Γ.le_bind₂ hT hB))).2.nu_inv _
      ((Γ.bind₂ hT hB).toView.good.freshB (Nat.le_refl _)) false)).2
  .all _ hT (.ex _ _ (.nu t hl₂.has (.goto _ hu (WFF.eqH (A.inst 0 ((Γ.bind₂ hT hB).newAt t))
    (Term.eta _ (.step (.step (Γ.slotO hT) (.app (.free ((Γ.bind₂ hT hB).newAt t))))
        (.at (.free ((Γ.bind₂ hT hB).newAt t))))
      ⟨rfl, _, (((Γ.bind₂ hT hB).inc_nu t hl₂.has).tree.ref
        ((Γ.bind _ hT).ty_slot A.boxT _).2), hu, rfl⟩ hX)
    (Term.eta _ (.step (.step (.step Γ.slotN (.at (.free t)))
        (.app (.free ((Γ.bind₂ hT hB).newAt t)))) (.at (.free ((Γ.bind₂ hT hB).newAt t))))
      ⟨rfl, _, (((Γ.bind₂ hT hB).inc_nu t hl₂.has).tree.ref (Γ.ty_slotN hT hB).2),
        (Γ.bind₂ hT hB).arrow_nu t hl₂.has, rfl⟩ hX)))))

/-- The forward `◇A` lift law's contents at `ν_t`'s new branch `u`: `o`'s, and `n`'s at `t`. -/
abbrev Ctx.liftDO (Γ : Ctx) {T : Ty} (hT : Γ.toView.WfTy T) (u : Pos) : Addr :=
  .step (Γ.slotO hT) (.dia (.free u))

abbrev Ctx.liftDN (Γ : Ctx) (t u : Pos) : Addr :=
  .step (.step Γ.slotN (.at (.free t))) (.dia (.free u))

/-- ⭐**The forward lift onto law for `◇A`** (step 5c, strong 4's lift), at a lift pair
    `(Γ.focus, t)` with `t` one move on: every `◇A` object at `t` is the lift of one at the
    focus, with the same presence and contents at `t`'s successors,
    `∀n : @t ◇A. ∃o : ◇A. ν_t. goto ▢0 (◇⁰_{o'} ⊤ ∨ ◇⁰_{n'} ⊤ → ◇⁰_{o'} ◇⁰_{n'} (o' ≡ n'))`,
    `o' := o.dia ▢0`, `n' := (n.at t).dia ▢0`. -/
def WFF.ontoLiftD (Γ : Ctx) {k : Kind} {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.toView.WfTy (.at (.free t) (.dia A))) (hA : Γ.toView.WfTy (.dia A)) : WFF σ Γ :=
  have hl₂ := Γ.liftK_bind₂ hl hT hA
  have hu := (Γ.bind₂ hT hA).liftArrow hl₂
  have hin := ((Γ.bind₂ hT hA).inc_nu t hl₂.has).tree
  have hO : ((Γ.liftNu hl hT hA).goto _ hu).tree.Wit (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t))
      (A.inst 0 ((Γ.bind₂ hT hA).newAt t)) :=
    ⟨A, hin.ref ((Γ.bind _ hT).ty_slot (.dia A) _).2, hu, rfl⟩
  have hN : ((Γ.liftNu hl hT hA).goto _ hu).tree.Wit (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t))
      (A.inst 0 ((Γ.bind₂ hT hA).newAt t)) :=
    ⟨A, hin.ref (Γ.ty_slotN hT hA).2, (Γ.bind₂ hT hA).arrow_nu t hl₂.has, rfl⟩
  have hN' := (Tree.le_openW _ (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t))).wit hN
  have hle := (Tree.le_openW _ (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t))).trans
    (Tree.le_openW _ (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t)))
  have hX : (((Γ.liftNu hl hT hA).goto _ hu).tree.openW (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t))
      |>.openW (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t))).WfTy ((Γ.bind₂ hT hA).newAt t)
      (A.inst 0 ((Γ.bind₂ hT hA).newAt t)) :=
    (((Tree.WfTy.at_inv (hT.mono (Γ.le_bind₂ hT hA))).2.dia_inv _
      ((Γ.bind₂ hT hA).toView.good.freshB (Nat.le_refl _)) false)).mono hle
  .all _ hT (.ex _ _ (.nu t hl₂.has (.goto _ hu
    (.imp (.or (.opn _ ⟨_, hO⟩ .top) (.opn _ ⟨_, hN⟩ .top))
      (.opn _ ⟨_, hO⟩ (.opn _ ⟨_, hN'⟩ (WFF.eqH (A.inst 0 ((Γ.bind₂ hT hA).newAt t))
        (Term.eta _ (Γ.liftDO hT ((Γ.bind₂ hT hA).newAt t))
          ⟨rfl, (Tree.le_openW _ (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t))).ref
            (((Tree.le_openW _ _).wit hO).ref hO.opened_openW)⟩ hX)
        (Term.eta _ (Γ.liftDN t ((Γ.bind₂ hT hA).newAt t))
          ⟨rfl, ((Tree.le_openW _ _).wit hN').ref hN'.opened_openW⟩ hX))))))))

/-- A lift pair's first place is held. -/
theorem Tree.LiftK.has₁ {L : Tree} : ∀ {k : Kind} {p q : Pos}, L.LiftK k p q → L.Has p
  | .comp, _, _, h => h.2.has.1
  | .eucl, _, _, h => h.2.has.2

/-- A lift pair into the focus, in the two binders' context. -/
theorem Ctx.liftKE_bind₂ (Γ : Ctx) {k : Kind} {T U : Ty} {s : Pos}
    (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.toView.WfTy T) (hU : Γ.toView.WfTy U) :
    (Γ.bind₂ hT hU).tree.LiftK k s (Γ.bind₂ hT hU).focus :=
  (Γ.le_bind₂ hT hU).sk.liftK hl

/-- ⭐**A lift pair's first place sees the focus's new branch.** -/
theorem Ctx.liftArrowE (Γ : Ctx) {k : Kind} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) :
    (Γ.nu Γ.focus Γ.here).tree.Arrow s (Γ.newAt Γ.focus) :=
  Tree.LiftK.succ ((Γ.nu Γ.focus Γ.here).thawed _
      ((Γ.inc_nu Γ.focus Γ.here).tree.sk.has _ hl.has₁))
    ((Γ.inc_nu Γ.focus Γ.here).tree.sk.liftK hl) (Γ.arrow_nu Γ.focus Γ.here)

/-- ⭐**The backward lift onto law for `□A`** (step 5c, strong 5's lift), at a lift pair
    `(s, Γ.focus)` with `s` one move on: every `□A` object here is the lift of one at `s`,
    `∀n : □A. ∃o : @s □A. ν. goto ▢0 (((o.at s).app ▢0).at ▢0 ≡ (n.app ▢0).at ▢0)`. -/
def WFF.ontoLiftBE (Γ : Ctx) {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus)
    (hT : Γ.toView.WfTy A.boxT) (hU : Γ.toView.WfTy (.at (.free s) A.boxT)) : WFF σ Γ :=
  have hl₂ := Γ.liftKE_bind₂ hl hT hU
  have hu := (Γ.bind₂ hT hU).arrow_nu (Γ.bind₂ hT hU).focus (Γ.bind₂ hT hU).here
  have hin := ((Γ.bind₂ hT hU).inc_nu _ (Γ.bind₂ hT hU).here).tree
  have hX : ((Γ.bind₂ hT hU).nu _ (Γ.bind₂ hT hU).here).tree.WfTy
      ((Γ.bind₂ hT hU).newAt Γ.focus) (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus)) :=
    (Tree.WfTy.at_inv ((hT.mono (Γ.le_bind₂ hT hU)).nu_inv _
      ((Γ.bind₂ hT hU).toView.good.freshB (Nat.le_refl _)) false)).2
  .all _ hT (.ex _ _ (.nu _ (Γ.bind₂ hT hU).here (.goto _ hu
    (WFF.eqH (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus))
    (Term.eta _ (.step (.step (.step (Γ.slotO hT) (.at (.free s)))
        (.app (.free ((Γ.bind₂ hT hU).newAt Γ.focus))))
        (.at (.free ((Γ.bind₂ hT hU).newAt Γ.focus))))
      ⟨rfl, _, hin.ref ((Γ.bind _ hT).ty_slot _ _).2, (Γ.bind₂ hT hU).liftArrowE hl₂, rfl⟩ hX)
    (Term.eta _ (.step (.step Γ.slotN (.app (.free ((Γ.bind₂ hT hU).newAt Γ.focus))))
        (.at (.free ((Γ.bind₂ hT hU).newAt Γ.focus))))
      ⟨rfl, _, hin.ref (Γ.ty_slotN hT hU).2, hu, rfl⟩ hX)))))

/-- The backward `◇A` lift law's contents at the focus's new branch `u`: `o`'s at `s`, and
    `n`'s. -/
abbrev Ctx.liftDOE (Γ : Ctx) {T : Ty} (hT : Γ.toView.WfTy T) (s u : Pos) : Addr :=
  .step (.step (Γ.slotO hT) (.at (.free s))) (.dia (.free u))

abbrev Ctx.liftDNE (Γ : Ctx) (u : Pos) : Addr := .step Γ.slotN (.dia (.free u))

/-- ⭐**The backward lift onto law for `◇A`** (step 5c, strong 5's lift), at a lift pair
    `(s, Γ.focus)` with `s` one move on: every `◇A` object here is the lift of one at `s`,
    `∀n : ◇A. ∃o : @s ◇A. ν. goto ▢0 (◇⁰_{o'} ⊤ ∨ ◇⁰_{n'} ⊤ → ◇⁰_{o'} ◇⁰_{n'} (o' ≡ n'))`,
    `o' := (o.at s).dia ▢0`, `n' := n.dia ▢0`. -/
def WFF.ontoLiftDE (Γ : Ctx) {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus)
    (hT : Γ.toView.WfTy (.dia A)) (hU : Γ.toView.WfTy (.at (.free s) (.dia A))) : WFF σ Γ :=
  have hl₂ := Γ.liftKE_bind₂ hl hT hU
  have hu := (Γ.bind₂ hT hU).arrow_nu (Γ.bind₂ hT hU).focus (Γ.bind₂ hT hU).here
  have hin := ((Γ.bind₂ hT hU).inc_nu _ (Γ.bind₂ hT hU).here).tree
  have hO : (((Γ.bind₂ hT hU).nu _ (Γ.bind₂ hT hU).here).goto _ hu).tree.Wit
      (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus)) (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus)) :=
    ⟨A, hin.ref ((Γ.bind _ hT).ty_slot _ _).2, (Γ.bind₂ hT hU).liftArrowE hl₂, rfl⟩
  have hN : (((Γ.bind₂ hT hU).nu _ (Γ.bind₂ hT hU).here).goto _ hu).tree.Wit
      (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus)) (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus)) :=
    ⟨A, hin.ref (Γ.ty_slotN hT hU).2, hu, rfl⟩
  have hN' := (Tree.le_openW _ (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus))).wit hN
  have hle := (Tree.le_openW _ (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus))).trans
    (Tree.le_openW _ (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus)))
  have hX : ((((Γ.bind₂ hT hU).nu _ (Γ.bind₂ hT hU).here).goto _ hu).tree.openW
      (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus))
      |>.openW (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus))).WfTy
      ((Γ.bind₂ hT hU).newAt Γ.focus) (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus)) :=
    ((hT.mono (Γ.le_bind₂ hT hU)).dia_inv _
      ((Γ.bind₂ hT hU).toView.good.freshB (Nat.le_refl _)) false).mono hle
  .all _ hT (.ex _ _ (.nu _ (Γ.bind₂ hT hU).here (.goto _ hu
    (.imp (.or (.opn _ ⟨_, hO⟩ .top) (.opn _ ⟨_, hN⟩ .top))
      (.opn _ ⟨_, hO⟩ (.opn _ ⟨_, hN'⟩ (WFF.eqH (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus))
        (Term.eta _ (Γ.liftDOE hT s ((Γ.bind₂ hT hU).newAt Γ.focus))
          ⟨rfl, (Tree.le_openW _ (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus))).ref
            (((Tree.le_openW _ _).wit hO).ref hO.opened_openW)⟩ hX)
        (Term.eta _ (Γ.liftDNE ((Γ.bind₂ hT hU).newAt Γ.focus))
          ⟨rfl, ((Tree.le_openW _ _).wit hN').ref hN'.opened_openW⟩ hX))))))))

/-! ## The injectivity laws -/

/-- ⭐**At some successor** (D's pair, plan §8 item 3): `¬ν_s ¬φ` at the focus `s`, with `φ` read
    at `ν`'s new branch.  Weak D is `serD ⊤`. -/
abbrev WFF.serD (Γ : Ctx) (φ : WFF σ (Γ.nu Γ.focus Γ.here)) : WFF σ Γ :=
  (WFF.nu Γ.focus Γ.here φ.neg).neg

/-- ⭐**The strong laws** (plan §7.2j, §7.2m): `pre` gives `post`, at a pair of an axiom whose flag
    is on, gated by the axiom as the weak laws are: value pairs (`ArrowK`) for K, T and B, lift
    pairs (`LiftK`) for 4 and 5.  `box`: necessary objects with the same value at `t` are `≡`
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
  | liftB {k : Kind} (hs : ModalSys.inj .box k = true) {t : Pos}
      (hl : Γ.tree.LiftK k Γ.focus t) {B : Ty} (x y : Term σ Γ.toView (.nu B)) :
      LawInst Γ (.nu t hl.has ((WFF.eqHNu x y).move
        (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))) (WFF.eqH (.nu B) x y)
  /-- `liftD`: possible objects with the same presence and contents at every successor of `t`
      are `≡`. -/
  | liftD {k : Kind} (hs : ModalSys.inj .dia k = true) {t : Pos}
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
  /-- `onto box ser` (strong D for necessary objects), an axiom: at some successor, every object
      of `B`'s value type there is some `ν`-object's value; K's row at `ν`'s new branch, under
      `¬ν¬` (plan §8 item 3). -/
  | ontoBoxD (hD : ModalSys.D = true) (hs : ModalSys.onto .box .ser = true) {B : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy (B.inst 0 (Γ.newAt Γ.focus)))
      (hB : (Γ.nu Γ.focus Γ.here).toView.WfTy (.nu B)) :
      LawInst Γ .top (WFF.serD Γ (WFF.ontoBox _ (Γ.arrow_nu Γ.focus Γ.here) hT hB))
  /-- `onto dia ser` (strong D), an axiom: at some successor, every object of `A`'s content type
      there is some possible object's content.  At `𝟙`, V13's strong D (`WFF.dStrong`), derived
      (`Proof.dStrong`). -/
  | ontoDiaD (hD : ModalSys.D = true) (hs : ModalSys.onto .dia .ser = true) {A : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy
        (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
      (hA : (Γ.nu Γ.focus Γ.here).toView.WfTy (.dia A)) :
      LawInst Γ .top (WFF.serD Γ (WFF.ontoDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))
  /-- `injBoxD`: D's box injectivity row, `¬ν_s ¬ ∀x y : ν.B. x.app t ≡ y.app t → x ≡ y` with
      `t` the new branch: an axiom, its premise `⊤`. -/
  | injBoxD (hD : ModalSys.D = true) (hs : ModalSys.inj .box .ser = true) {B : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy (B.inst 0 (Γ.newAt Γ.focus)))
      (hB : (Γ.nu Γ.focus Γ.here).toView.WfTy (.nu B)) :
      LawInst Γ .top (WFF.serD Γ (WFF.injBox _ (Γ.arrow_nu Γ.focus Γ.here) hT hB))
  /-- `injDiaD`: D's dia injectivity row, `¬ν_s ¬ ∀o o' : ◇A. (at t both present, contents
      ≡) → o ≡ o'` with `t` the new branch: an axiom, its premise `⊤`. -/
  | injDiaD (hD : ModalSys.D = true) (hs : ModalSys.inj .dia .ser = true) {A : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).toView.WfTy
        (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
      (hA : (Γ.nu Γ.focus Γ.here).toView.WfTy (.dia A)) :
      LawInst Γ .top (WFF.serD Γ (WFF.injDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))
  /-- `onto liftB comp`, an axiom: every `□A` object one move on is the lift of one here. -/
  | ontoLiftB (hs : ModalSys.onto .box .comp = true) {t : Pos}
      (hl : Γ.tree.LiftK .comp Γ.focus t) {A : Ty} (hT : Γ.toView.WfTy (.at (.free t) A.boxT))
      (hB : Γ.toView.WfTy A.boxT) : LawInst Γ .top (WFF.ontoLiftB Γ hl hT hB)
  /-- `onto liftD comp`, an axiom: every `◇A` object one move on is the lift of one here. -/
  | ontoLiftD (hs : ModalSys.onto .dia .comp = true) {t : Pos}
      (hl : Γ.tree.LiftK .comp Γ.focus t) {A : Ty} (hT : Γ.toView.WfTy (.at (.free t) (.dia A)))
      (hA : Γ.toView.WfTy (.dia A)) : LawInst Γ .top (WFF.ontoLiftD Γ hl hT hA)
  /-- `onto liftB eucl`, an axiom: every `□A` object here is the lift of one at `s`, one move
      on, of which this place is a successor. -/
  | ontoLiftBE (hs : ModalSys.onto .box .eucl = true) {s : Pos}
      (hl : Γ.tree.LiftK .eucl s Γ.focus) {A : Ty} (hT : Γ.toView.WfTy A.boxT)
      (hU : Γ.toView.WfTy (.at (.free s) A.boxT)) : LawInst Γ .top (WFF.ontoLiftBE Γ hl hT hU)
  /-- `onto liftD eucl`, an axiom: every `◇A` object here is the lift of one at `s`. -/
  | ontoLiftDE (hs : ModalSys.onto .dia .eucl = true) {s : Pos}
      (hl : Γ.tree.LiftK .eucl s Γ.focus) {A : Ty} (hT : Γ.toView.WfTy (.dia A))
      (hU : Γ.toView.WfTy (.at (.free s) (.dia A))) : LawInst Γ .top (WFF.ontoLiftDE Γ hl hT hU)

/-- D's box row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_ontoBox_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {B : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).toView.WfTy (B.inst 0 t)} {hT' : (Γ.nu m' hm').toView.WfTy (B.inst 0 t')}
    {hB : (Γ.nu m hm).toView.WfTy (.nu B)} {hB' : (Γ.nu m' hm').toView.WfTy (.nu B)} :
    WFF.nu m hm (WFF.ontoBox (σ := σ) _ ha hT hB).neg =
      WFF.nu m' hm' (WFF.ontoBox _ ha' hT' hB').neg := by
  subst em et
  rfl

/-- D's dia row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_ontoDia_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {A : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).toView.WfTy (.at (.free t) (A.inst 0 t))}
    {hT' : (Γ.nu m' hm').toView.WfTy (.at (.free t') (A.inst 0 t'))}
    {hA : (Γ.nu m hm).toView.WfTy (.dia A)} {hA' : (Γ.nu m' hm').toView.WfTy (.dia A)} :
    WFF.nu m hm (WFF.ontoDia (σ := σ) _ ha hT hA).neg =
      WFF.nu m' hm' (WFF.ontoDia _ ha' hT' hA').neg := by
  subst em et
  rfl

/-- D's box injectivity row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_injBox_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {B : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).toView.WfTy (B.inst 0 t)} {hT' : (Γ.nu m' hm').toView.WfTy (B.inst 0 t')}
    {hB : (Γ.nu m hm).toView.WfTy (.nu B)} {hB' : (Γ.nu m' hm').toView.WfTy (.nu B)} :
    WFF.nu m hm (WFF.injBox (σ := σ) _ ha hT hB).neg =
      WFF.nu m' hm' (WFF.injBox _ ha' hT' hB').neg := by
  subst em et
  rfl

/-- D's dia injectivity row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_injDia_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {A : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).toView.WfTy (.at (.free t) (A.inst 0 t))}
    {hT' : (Γ.nu m' hm').toView.WfTy (.at (.free t') (A.inst 0 t'))}
    {hA : (Γ.nu m hm).toView.WfTy (.dia A)} {hA' : (Γ.nu m' hm').toView.WfTy (.dia A)} :
    WFF.nu m hm (WFF.injDia (σ := σ) _ ha hT hA).neg =
      WFF.nu m' hm' (WFF.injDia _ ha' hT' hA').neg := by
  subst em et
  rfl

/-- ⭐**Natural deduction on trees, raw**: the rules, over hypotheses each at its own context.
    The axioms' arrows are the tree's (`Tree.Arrow`), D's successors `D_open`'s.  Proofs are
    `Proof` (below): raw ones whose hypotheses are formulas at places of the conclusion's tree.
    Every rule's premises grow that tree, except `use`, which checks that its hypotheses lie
    within it, and every hypothesis a rule adds lies at its premise's context.  So in a proof
    every hypothesis of every subproof lies within the subproof's tree (`HypsIn`), and a new branch
    or a new root is new for the hypotheses too.  A raw term whose hypotheses lie outside the
    conclusion's tree is not a proof: one may name an entry a later `∀`-introduction makes. -/
inductive Proof.Raw (σ : Signature) : (Γ : Ctx) → List (Hyp σ) → WFF σ Γ → Type where
  /-- A hypothesis, at any context that includes its own. -/
  | ax {Γ Γ' : Ctx} {H : List (Hyp σ)} {ψ : WFF σ Γ'} (hm : ⟨Γ', ψ⟩ ∈ H) (h : Γ'.Inc Γ) :
      Proof.Raw σ Γ H (ψ.wk h)
  /-- ⭐**A proof used in a larger context**, its hypotheses proved there. -/
  | use {Γ Γ' : Ctx} {H H' : List (Hyp σ)} (h : Γ.Inc Γ') (hin : HypsIn H' Γ)
      (S : ∀ (i : ℕ) (x : Hyp σ), H'[i]? = some x → ∀ hx : x.1.In Γ',
        Proof.Raw σ (x.1.on Γ' hx) H (x.2.wk (Ctx.inc_on hx))) {φ : WFF σ Γ} :
      Proof.Raw σ Γ H' φ → Proof.Raw σ Γ' H (φ.wk h)
  | top_intro {Γ : Ctx} {H : List (Hyp σ)} : Proof.Raw σ Γ H .top
  /-- ⭐**`⊥` is global**: at one place of the tree it gives anything at any other. -/
  | bot_elim {Γ Γ' : Ctx} {H : List (Hyp σ)} (hL : Γ'.tree = Γ.tree) (φ : WFF σ Γ) :
      Proof.Raw σ Γ' H .bot → Proof.Raw σ Γ H φ
  | and_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof.Raw σ Γ H φ → Proof.Raw σ Γ H ψ → Proof.Raw σ Γ H (φ.and ψ)
  | and_elim1 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof.Raw σ Γ H (φ.and ψ) → Proof.Raw σ Γ H φ
  | and_elim2 {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof.Raw σ Γ H (φ.and ψ) → Proof.Raw σ Γ H ψ
  | or_intro1 {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ} (ψ : WFF σ Γ) :
      Proof.Raw σ Γ H φ → Proof.Raw σ Γ H (φ.or ψ)
  | or_intro2 {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ) {ψ : WFF σ Γ} :
      Proof.Raw σ Γ H ψ → Proof.Raw σ Γ H (φ.or ψ)
  | or_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ χ : WFF σ Γ} :
      Proof.Raw σ Γ H (φ.or ψ) → Proof.Raw σ Γ (⟨Γ, φ⟩ :: H) χ → Proof.Raw σ Γ (⟨Γ, ψ⟩ :: H) χ →
      Proof.Raw σ Γ H χ
  | imp_intro {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof.Raw σ Γ (⟨Γ, φ⟩ :: H) ψ → Proof.Raw σ Γ H (φ.imp ψ)
  | imp_elim {Γ : Ctx} {H : List (Hyp σ)} {φ ψ : WFF σ Γ} :
      Proof.Raw σ Γ H (φ.imp ψ) → Proof.Raw σ Γ H φ → Proof.Raw σ Γ H ψ
  | lem {Γ : Ctx} {H : List (Hyp σ)} (φ : WFF σ Γ) : Proof.Raw σ Γ H (φ.or φ.neg)
  /-- `∀`-introduction: the slot instantiated at a fresh root of the focus. -/
  | all_intro {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} :
      Proof.Raw σ (Γ.addEntry T hT) H φ.instFresh → Proof.Raw σ Γ H (.all T hT φ)
  /-- `∀`-elimination, at a term of the slot's type at the focus. -/
  | all_elim {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T) :
      Proof.Raw σ Γ H (.all T hT φ) → Proof.Raw σ Γ H (φ.inst t)
  /-- `∃`-introduction, at a term of the slot's type at the focus. -/
  | ex_intro {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} (t : Term σ Γ.toView T) :
      Proof.Raw σ Γ H (φ.inst t) → Proof.Raw σ Γ H (.ex T hT φ)
  /-- `∃`-elimination: a fresh root of the focus. -/
  | ex_elim {Γ : Ctx} {H : List (Hyp σ)} {T : Ty} {hT : Γ.toView.WfTy T}
      {φ : WFF σ (Γ.bind T hT)} {χ : WFF σ Γ} :
      Proof.Raw σ Γ H (.ex T hT φ) →
      Proof.Raw σ (Γ.addEntry T hT) (⟨_, φ.instFresh⟩ :: H) (χ.wk (Γ.inc_addEntry T hT)) →
      Proof.Raw σ Γ H χ
  | eq_intro {Γ : Ctx} {H : List (Hyp σ)} (t : Term σ Γ.toView .base) : Proof.Raw σ Γ H (.eq t t)
  | eq_elim {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ (Γ.bind .base Tree.WfTy.base)}
      (s t : Term σ Γ.toView .base) :
      Proof.Raw σ Γ H (.eq s t) → Proof.Raw σ Γ H (φ.inst s) → Proof.Raw σ Γ H (φ.inst t)
  /-- ⭐**`ν`-introduction**: up a new branch of `m`. -/
  | nu_intro {Γ : Ctx} {H : List (Hyp σ)} {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)} :
      Proof.Raw σ (Γ.nu m hm) H φ → Proof.Raw σ Γ H (.nu m hm φ)
  /-- ⭐**`ν`-elimination**: the new branch sent to any `l` one move from `m`. -/
  | nu_elim {Γ : Ctx} {H : List (Hyp σ)} {m : Pos} {hm : Γ.tree.Has m} {φ : WFF σ (Γ.nu m hm)}
      {l : Pos} (ha : Γ.tree.Arrow m l) :
      Proof.Raw σ Γ H (.nu m hm φ) → Proof.Raw σ Γ H (φ.move (Γ.nuE m hm ha))
  | goto_intro {Γ : Ctx} {H : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} : Proof.Raw σ (Γ.goto t ha) H φ → Proof.Raw σ Γ H (.goto t ha φ)
  | goto_elim {Γ : Ctx} {H : List (Hyp σ)} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t}
      {φ : WFF σ (Γ.goto t ha)} : Proof.Raw σ Γ H (.goto t ha φ) → Proof.Raw σ (Γ.goto t ha) H φ
  /-- `◇⁰`-introduction, the content opened. -/
  | opn_intro {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      (ho : Γ.tree.Opened y) {φ : WFF σ (Γ.openW y hy)} :
      Proof.Raw σ (Γ.openW y hy) H φ → Proof.Raw σ Γ H (.opn y hy φ)
  /-- ⭐**`◇⁰`-elimination**: the content opened. -/
  | opn_elim {Γ : Ctx} {H : List (Hyp σ)} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
      {φ : WFF σ (Γ.openW y hy)} {χ : WFF σ Γ} :
      Proof.Raw σ Γ H (.opn y hy φ) →
      Proof.Raw σ (Γ.openW y hy) (⟨_, φ⟩ :: H) (χ.wk (Γ.inc_openW y hy)) → Proof.Raw σ Γ H χ
  /-- ⭐**D: a new branch anywhere** (V13's `D_open`): every world has a successor. -/
  | D_open {Γ : Ctx} {H : List (Hyp σ)} (hD : ModalSys.D = true) {m : Pos} (hm : Γ.tree.Has m)
      {χ : WFF σ Γ} : Proof.Raw σ (Γ.nu m hm) H (χ.wk (Γ.inc_nu m hm)) → Proof.Raw σ Γ H χ
  /-- ⭐**The strong laws** (plan §7.2j, step 5c): a law's premise gives its conclusion. -/
  | law {Γ : Ctx} {H : List (Hyp σ)} {pre post : WFF σ Γ} (hL : LawInst Γ pre post) :
      Proof.Raw σ Γ H pre → Proof.Raw σ Γ H post

/-! ## Proofs: hypotheses at places of the conclusion's tree -/

/-- ⭐**`Γ`'s tree with the focus at `p`.** -/
def Ctx.atPos (Γ : Ctx) (p : Pos) (hp : Γ.tree.Has p) : Ctx where
  toView := ⟨Γ.tree, Γ.bd, p, Γ.good, hp⟩
  thawed := Γ.thawed

theorem Ctx.atPos_in (Γ : Ctx) (p : Pos) (hp : Γ.tree.Has p) : (Γ.atPos p hp).In Γ :=
  ⟨Tree.Le.refl _, rfl⟩

/-- ⭐⭐**A hypothesis of a proof at `Γ`**: a formula at a place of `Γ`'s tree. -/
structure HypAt (σ : Signature) (Γ : Ctx) where
  pos : Pos
  has : Γ.tree.Has pos
  fml : WFF σ (Γ.atPos pos has)

/-- A hypothesis at the focus. -/
abbrev HypAt.here {Γ : Ctx} (φ : WFF σ Γ) : HypAt σ Γ := ⟨Γ.focus, Γ.here, φ⟩

/-- The hypothesis at its own context, for the raw rules. -/
abbrev HypAt.toHyp {Γ : Ctx} (x : HypAt σ Γ) : Hyp σ := ⟨Γ.atPos x.pos x.has, x.fml⟩

theorem HypAt.toHyp_in {Γ : Ctx} (x : HypAt σ Γ) : x.toHyp.1.In Γ := Γ.atPos_in _ _

theorem HypsIn.toHyp {Γ : Ctx} (H : List (HypAt σ Γ)) : HypsIn (H.map HypAt.toHyp) Γ := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact y.toHyp_in

/-- ⭐⭐**Proofs**: raw proofs whose hypotheses are formulas at places of the conclusion's tree.
    Every term of this type is a proof: a hypothesis cannot name what a rule will make. -/
abbrev Proof (σ : Signature) (Γ : Ctx) (H : List (HypAt σ Γ)) (φ : WFF σ Γ) : Type :=
  Proof.Raw σ Γ (H.map HypAt.toHyp) φ

end V14
