import QML.QML_v14_EqHDef

/-!
# QML v14 — natural deduction on trees

`docs/v14-plan.md` §2.2.  ⭐`Pf σ B p hp H φ`: the formula `φ` at the place `p` of the board `B`
(a tree and its branch count) from the hypotheses `H`, each a formula at a place of the same board
(`HypOn`); ⭐`Proof σ Γ H φ` is `Pf` at a context's board and focus.  Hypotheses at contexts of
their own are read onto the tree in `QML_v14_ProofImg` (`Proof.Img`).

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

theorem inc_addEntry (Γ : Ctx) (T : V14.Ty) (hT : Γ.WfTy T) : Γ.Inc (Γ.addEntry T hT) :=
  ⟨Γ.le_addEntry T hT, rfl, (Tree.nextSlot_modify (f := Layer.addE T) (fun _ => rfl) _ _).symm⟩

theorem inc_nu (Δ : Ctx) (m : Pos) (hm : Δ.tree.Has m) : Δ.Inc (Δ.nu m hm) :=
  ⟨Tree.le_add (Δ.not_has_bd m), rfl, rfl⟩

theorem inc_openW (Γ : Ctx) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) : Γ.Inc (Γ.openW y hy) :=
  ⟨Tree.le_openW Γ.tree y, rfl, (Tree.nextSlot_openW _ _).symm⟩

/-- ⭐**`ν`-elimination's move**: `ν_m`'s new branch sent to `l`, one move from `m`. -/
theorem nuE (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) {l : Pos} (ha : Γ.tree.Arrow m l) :
    (Γ.nu m hm).Moves (upd (fun p => p) (Γ.newAt m) l) Γ (fun r => r.name) := by
  refine ⟨⟨?_, (Tree.Moves.of_le (Tree.Le.refl Γ.tree)).graft Γ.good hm ha
   ⟩, rfl⟩
  change Γ.focus = upd (fun p => p) (Γ.newAt m) l Γ.focus
  rw [upd_ne (Γ.ne_newAt Γ.here m)]

/-- ⭐**The lift's move**: `ν_m`'s new branch sent to `ν_t`'s, one move from `m` there. -/
theorem liftE (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) {t : Pos} (ht : Γ.tree.Has t)
    (ha : (Γ.nu t ht).tree.Arrow m (Γ.newAt t)) :
    (Γ.nu m hm).Moves (upd (fun p => p) (Γ.newAt m) (Γ.newAt t)) (Γ.nu t ht)
      (fun r => r.name) := by
  refine ⟨⟨?_, (Tree.Moves.of_le (Γ.inc_nu t ht).tree).graft Γ.good hm ha
   ⟩, rfl⟩
  change Γ.focus = upd (fun p => p) (Γ.newAt m) (Γ.newAt t) Γ.focus
  rw [upd_ne (Γ.ne_newAt Γ.here m)]

/-- ⭐**A lift pair's new branch is one move from the focus.** -/
theorem liftArrow (Γ : Ctx) {k : Kind} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t) :
    (Γ.nu t hl.has).tree.Arrow Γ.focus (Γ.newAt t) :=
  Tree.LiftK.succ ((Γ.inc_nu t hl.has).tree.sk.liftK hl) (Γ.arrow_nu t hl.has)

/-- ⭐**The tree of `Δ` is within that of `Γ`.** -/
structure In (Δ Γ : Ctx) : Prop where
  tree : Δ.tree.Le Γ.tree
  sd : Δ.sd = Γ.sd

theorem In.refl (Γ : Ctx) : Γ.In Γ := ⟨.refl _, rfl⟩

theorem In.trans {Γ Γ' Γ'' : Ctx} (h : Γ.In Γ') (h' : Γ'.In Γ'') : Γ.In Γ'' :=
  ⟨h.tree.trans h'.tree, h.sd.trans h'.sd⟩

theorem Inc.in {Γ Γ' : Ctx} (h : Γ.Inc Γ') : Γ.In Γ' := ⟨h.tree, h.sd⟩

/-- ⭐**The focus of `Δ`, in the tree of `Γ`.** -/
def on (Δ Γ : Ctx) (h : Δ.In Γ) : Ctx :=
  ⟨Γ.tree, Γ.bd, Δ.focus, Γ.good, h.tree.sk.has _ Δ.here⟩

theorem inc_on {Δ Γ : Ctx} (h : Δ.In Γ) : Δ.Inc (Δ.on Γ h) := ⟨h.tree, rfl, h.sd⟩

/-- Contexts with the same focus have the same place on a tree. -/
theorem on_focus {Γ Γ' C : Ctx} (hx : Γ.In C) (hx' : Γ'.In C) (e : Γ.focus = Γ'.focus) :
    Γ.on C hx = Γ'.on C hx' := by
  obtain ⟨L, b, f, g, h⟩ := Γ
  obtain ⟨L', b', f', g', h'⟩ := Γ'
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

/-- A lift pair from the focus, in the two binders' context. -/
theorem Ctx.liftK_bind₂ (Γ : Ctx) {k : Kind} {T U : V14.Ty} {t : Pos}
    (hl : Γ.tree.LiftK k Γ.focus t) (hT : Γ.WfTy T) (hU : Γ.WfTy U) :
    (Γ.bind₂ hT hU).tree.LiftK k (Γ.bind₂ hT hU).focus t :=
  (Γ.le_bind₂ hT hU).sk.liftK hl

/-- The forward lift law's `ν_t`. -/
abbrev Ctx.liftNu (Γ : Ctx) {k : Kind} {T U : V14.Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.WfTy T) (hU : Γ.WfTy U) : Ctx :=
  (Γ.bind₂ hT hU).nu t (Γ.liftK_bind₂ hl hT hU).has

/-- ⭐**The forward lift onto law for `□A`** (step 5c, strong 4's lift), at a lift pair
    `(Γ.focus, t)` with `t` one move on: every `□A` object at `t` is the lift of one at the focus,
    `∀n : @t □A. ∃o : □A. ν_t. goto ▢0 ((o.app ▢0).at ▢0 ≡ ((n.at t).app ▢0).at ▢0)`. -/
def WFF.ontoLiftB (Γ : Ctx) {k : Kind} {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) A.boxT)) (hB : Γ.WfTy A.boxT) : WFF σ Γ :=
  have hl₂ := Γ.liftK_bind₂ hl hT hB
  have hu := (Γ.bind₂ hT hB).liftArrow hl₂
  have hX : (Γ.liftNu hl hT hB).tree.WfTy ((Γ.bind₂ hT hB).newAt t)
      (A.inst 0 ((Γ.bind₂ hT hB).newAt t)) :=
    (Tree.WfTy.at_inv ((Tree.WfTy.at_inv (hT.mono (Γ.le_bind₂ hT hB))).2.nu_inv _
      ((Γ.bind₂ hT hB).good.freshB (Nat.le_refl _)))).2
  .all _ hT (.ex _ _ (.nu t hl₂.has (.goto _ hu (WFF.eqH (A.inst 0 ((Γ.bind₂ hT hB).newAt t))
    (Term.eta _ (.step (.step (Γ.slotO hT) (.app ((Γ.bind₂ hT hB).newAt t)))
        (.at ((Γ.bind₂ hT hB).newAt t)))
      ⟨rfl, _, (((Γ.bind₂ hT hB).inc_nu t hl₂.has).tree.ref
        ((Γ.bind _ hT).ty_slot A.boxT _).2), hu, rfl⟩ hX)
    (Term.eta _ (.step (.step (.step Γ.slotN (.at t))
        (.app ((Γ.bind₂ hT hB).newAt t))) (.at ((Γ.bind₂ hT hB).newAt t)))
      ⟨rfl, _, (((Γ.bind₂ hT hB).inc_nu t hl₂.has).tree.ref (Γ.ty_slotN hT hB).2),
        (Γ.bind₂ hT hB).arrow_nu t hl₂.has, rfl⟩ hX)))))

/-- The forward `◇A` lift law's contents at `ν_t`'s new branch `u`: `o`'s, and `n`'s at `t`. -/
abbrev Ctx.liftDO (Γ : Ctx) {T : V14.Ty} (hT : Γ.WfTy T) (u : Pos) : Addr :=
  .step (Γ.slotO hT) (.dia u)

abbrev Ctx.liftDN (Γ : Ctx) (t u : Pos) : Addr :=
  .step (.step Γ.slotN (.at t)) (.dia u)

/-- ⭐**The forward lift onto law for `◇A`** (step 5c, strong 4's lift), at a lift pair
    `(Γ.focus, t)` with `t` one move on: every `◇A` object at `t` is the lift of one at the
    focus, with the same presence and contents at `t`'s successors,
    `∀n : @t ◇A. ∃o : ◇A. ν_t. goto ▢0 (◇⁰_{o'} ⊤ ∨ ◇⁰_{n'} ⊤ → ◇⁰_{o'} ◇⁰_{n'} (o' ≡ n'))`,
    `o' := o.dia ▢0`, `n' := (n.at t).dia ▢0`. -/
def WFF.ontoLiftD (Γ : Ctx) {k : Kind} {A : Ty} {t : Pos} (hl : Γ.tree.LiftK k Γ.focus t)
    (hT : Γ.WfTy (.at (.free t) (.dia A))) (hA : Γ.WfTy (.dia A)) : WFF σ Γ :=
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
      ((Γ.bind₂ hT hA).good.freshB (Nat.le_refl _)))).mono hle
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
theorem Ctx.liftKE_bind₂ (Γ : Ctx) {k : Kind} {T U : V14.Ty} {s : Pos}
    (hl : Γ.tree.LiftK k s Γ.focus) (hT : Γ.WfTy T) (hU : Γ.WfTy U) :
    (Γ.bind₂ hT hU).tree.LiftK k s (Γ.bind₂ hT hU).focus :=
  (Γ.le_bind₂ hT hU).sk.liftK hl

/-- ⭐**A lift pair's first place sees the focus's new branch.** -/
theorem Ctx.liftArrowE (Γ : Ctx) {k : Kind} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus) :
    (Γ.nu Γ.focus Γ.here).tree.Arrow s (Γ.newAt Γ.focus) :=
  Tree.LiftK.succ ((Γ.inc_nu Γ.focus Γ.here).tree.sk.liftK hl) (Γ.arrow_nu Γ.focus Γ.here)

/-- ⭐**The backward lift onto law for `□A`** (step 5c, strong 5's lift), at a lift pair
    `(s, Γ.focus)` with `s` one move on: every `□A` object here is the lift of one at `s`,
    `∀n : □A. ∃o : @s □A. ν. goto ▢0 (((o.at s).app ▢0).at ▢0 ≡ (n.app ▢0).at ▢0)`. -/
def WFF.ontoLiftBE (Γ : Ctx) {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus)
    (hT : Γ.WfTy A.boxT) (hU : Γ.WfTy (.at (.free s) A.boxT)) : WFF σ Γ :=
  have hl₂ := Γ.liftKE_bind₂ hl hT hU
  have hu := (Γ.bind₂ hT hU).arrow_nu (Γ.bind₂ hT hU).focus (Γ.bind₂ hT hU).here
  have hin := ((Γ.bind₂ hT hU).inc_nu _ (Γ.bind₂ hT hU).here).tree
  have hX : ((Γ.bind₂ hT hU).nu _ (Γ.bind₂ hT hU).here).tree.WfTy
      ((Γ.bind₂ hT hU).newAt Γ.focus) (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus)) :=
    (Tree.WfTy.at_inv ((hT.mono (Γ.le_bind₂ hT hU)).nu_inv _
      ((Γ.bind₂ hT hU).good.freshB (Nat.le_refl _)))).2
  .all _ hT (.ex _ _ (.nu _ (Γ.bind₂ hT hU).here (.goto _ hu
    (WFF.eqH (A.inst 0 ((Γ.bind₂ hT hU).newAt Γ.focus))
    (Term.eta _ (.step (.step (.step (Γ.slotO hT) (.at s))
        (.app ((Γ.bind₂ hT hU).newAt Γ.focus)))
        (.at ((Γ.bind₂ hT hU).newAt Γ.focus)))
      ⟨rfl, _, hin.ref ((Γ.bind _ hT).ty_slot _ _).2, (Γ.bind₂ hT hU).liftArrowE hl₂, rfl⟩ hX)
    (Term.eta _ (.step (.step Γ.slotN (.app ((Γ.bind₂ hT hU).newAt Γ.focus)))
        (.at ((Γ.bind₂ hT hU).newAt Γ.focus)))
      ⟨rfl, _, hin.ref (Γ.ty_slotN hT hU).2, hu, rfl⟩ hX)))))

/-- The backward `◇A` lift law's contents at the focus's new branch `u`: `o`'s at `s`, and
    `n`'s. -/
abbrev Ctx.liftDOE (Γ : Ctx) {T : V14.Ty} (hT : Γ.WfTy T) (s u : Pos) : Addr :=
  .step (.step (Γ.slotO hT) (.at s)) (.dia u)

abbrev Ctx.liftDNE (Γ : Ctx) (u : Pos) : Addr := .step Γ.slotN (.dia u)

/-- ⭐**The backward lift onto law for `◇A`** (step 5c, strong 5's lift), at a lift pair
    `(s, Γ.focus)` with `s` one move on: every `◇A` object here is the lift of one at `s`,
    `∀n : ◇A. ∃o : @s ◇A. ν. goto ▢0 (◇⁰_{o'} ⊤ ∨ ◇⁰_{n'} ⊤ → ◇⁰_{o'} ◇⁰_{n'} (o' ≡ n'))`,
    `o' := (o.at s).dia ▢0`, `n' := n.dia ▢0`. -/
def WFF.ontoLiftDE (Γ : Ctx) {k : Kind} {A : Ty} {s : Pos} (hl : Γ.tree.LiftK k s Γ.focus)
    (hT : Γ.WfTy (.dia A)) (hU : Γ.WfTy (.at (.free s) (.dia A))) : WFF σ Γ :=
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
      ((Γ.bind₂ hT hU).good.freshB (Nat.le_refl _))).mono hle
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
      {B : Ty} (x y : Term σ Γ (.nu B)) :
      LawInst Γ ((WFF.eqHNu x y).move (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.nu B) x y)
  /-- `dia`: possible objects both present at `t` with `≡` contents there are `≡`.  The premise
      is `νL`'s instance at `t` of `□(both present, ≡)`. -/
  | dia {k : Kind} (hs : ModalSys.inj .dia k = true) {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
      {A : Ty} (x y : Term σ Γ (.dia A)) :
      LawInst Γ ((WFF.goto _ (Γ.arrow_nu Γ.focus Γ.here) (WFF.eqHDiaBoth x y)).move
        (Γ.nuE Γ.focus Γ.here ha.arrow)) (WFF.eqH (.dia A) x y)
  /-- `liftB`: necessary objects with the same values at every successor of `t` (one of the
      focus's by the lift pair) are `≡`.  The premise is `≡`'s `ν`-body taken at `t`. -/
  | liftB {k : Kind} (hs : ModalSys.inj .box k = true) {t : Pos}
      (hl : Γ.tree.LiftK k Γ.focus t) {B : Ty} (x y : Term σ Γ (.nu B)) :
      LawInst Γ (.nu t hl.has ((WFF.eqHNu x y).move
        (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))) (WFF.eqH (.nu B) x y)
  /-- `liftD`: possible objects with the same presence and contents at every successor of `t`
      are `≡`. -/
  | liftD {k : Kind} (hs : ModalSys.inj .dia k = true) {t : Pos}
      (hl : Γ.tree.LiftK k Γ.focus t) {A : Ty} (x y : Term σ Γ (.dia A)) :
      LawInst Γ (.nu t hl.has ((WFF.eqHDiaNu x y).move
        (Γ.liftE Γ.focus Γ.here hl.has (Γ.liftArrow hl)))) (WFF.eqH (.dia A) x y)
  /-- `onto box` (step 5c), an axiom (premise `⊤`): every object of `B`'s value type at `t` is
      some `ν`-object's value there. -/
  | ontoBox {k : Kind} (hs : ModalSys.onto .box k = true) {t : Pos}
      (ha : Γ.tree.ArrowK k Γ.focus t) {B : Ty} (hT : Γ.WfTy (B.inst 0 t))
      (hB : Γ.WfTy (.nu B)) : LawInst Γ .top (WFF.ontoBox Γ ha.arrow hT hB)
  /-- `onto dia`, an axiom: every object of `A`'s content type at `t` is some possible object's
      content there. -/
  | ontoDia {k : Kind} (hs : ModalSys.onto .dia k = true) {t : Pos}
      (ha : Γ.tree.ArrowK k Γ.focus t) {A : Ty} (hT : Γ.WfTy (.at (.free t) (A.inst 0 t)))
      (hA : Γ.WfTy (.dia A)) : LawInst Γ .top (WFF.ontoDia Γ ha.arrow hT hA)
  /-- `onto box ser` (strong D for necessary objects), an axiom: at some successor, every object
      of `B`'s value type there is some `ν`-object's value; K's row at `ν`'s new branch, under
      `¬ν¬` (plan §8 item 3). -/
  | ontoBoxD (hD : ModalSys.D = true) (hs : ModalSys.onto .box .ser = true) {B : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).WfTy (B.inst 0 (Γ.newAt Γ.focus)))
      (hB : (Γ.nu Γ.focus Γ.here).WfTy (.nu B)) :
      LawInst Γ .top (WFF.serD Γ (WFF.ontoBox _ (Γ.arrow_nu Γ.focus Γ.here) hT hB))
  /-- `onto dia ser` (strong D), an axiom: at some successor, every object of `A`'s content type
      there is some possible object's content.  At `𝟙`, V13's strong D (`WFF.dStrong`), derived
      (`Proof.dStrong`). -/
  | ontoDiaD (hD : ModalSys.D = true) (hs : ModalSys.onto .dia .ser = true) {A : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).WfTy
        (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
      (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) :
      LawInst Γ .top (WFF.serD Γ (WFF.ontoDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))
  /-- `injBoxD`: D's box injectivity row, `¬ν_s ¬ ∀x y : ν.B. x.app t ≡ y.app t → x ≡ y` with
      `t` the new branch: an axiom, its premise `⊤`. -/
  | injBoxD (hD : ModalSys.D = true) (hs : ModalSys.inj .box .ser = true) {B : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).WfTy (B.inst 0 (Γ.newAt Γ.focus)))
      (hB : (Γ.nu Γ.focus Γ.here).WfTy (.nu B)) :
      LawInst Γ .top (WFF.serD Γ (WFF.injBox _ (Γ.arrow_nu Γ.focus Γ.here) hT hB))
  /-- `injDiaD`: D's dia injectivity row, `¬ν_s ¬ ∀o o' : ◇A. (at t both present, contents
      ≡) → o ≡ o'` with `t` the new branch: an axiom, its premise `⊤`. -/
  | injDiaD (hD : ModalSys.D = true) (hs : ModalSys.inj .dia .ser = true) {A : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).WfTy
        (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
      (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) :
      LawInst Γ .top (WFF.serD Γ (WFF.injDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))
  /-- `onto liftB comp`, an axiom: every `□A` object one move on is the lift of one here. -/
  | ontoLiftB (hs : ModalSys.onto .box .comp = true) {t : Pos}
      (hl : Γ.tree.LiftK .comp Γ.focus t) {A : Ty} (hT : Γ.WfTy (.at (.free t) A.boxT))
      (hB : Γ.WfTy A.boxT) : LawInst Γ .top (WFF.ontoLiftB Γ hl hT hB)
  /-- `onto liftD comp`, an axiom: every `◇A` object one move on is the lift of one here. -/
  | ontoLiftD (hs : ModalSys.onto .dia .comp = true) {t : Pos}
      (hl : Γ.tree.LiftK .comp Γ.focus t) {A : Ty} (hT : Γ.WfTy (.at (.free t) (.dia A)))
      (hA : Γ.WfTy (.dia A)) : LawInst Γ .top (WFF.ontoLiftD Γ hl hT hA)
  /-- `onto liftB eucl`, an axiom: every `□A` object here is the lift of one at `s`, one move
      on, of which this place is a successor. -/
  | ontoLiftBE (hs : ModalSys.onto .box .eucl = true) {s : Pos}
      (hl : Γ.tree.LiftK .eucl s Γ.focus) {A : Ty} (hT : Γ.WfTy A.boxT)
      (hU : Γ.WfTy (.at (.free s) A.boxT)) : LawInst Γ .top (WFF.ontoLiftBE Γ hl hT hU)
  /-- `onto liftD eucl`, an axiom: every `◇A` object here is the lift of one at `s`. -/
  | ontoLiftDE (hs : ModalSys.onto .dia .eucl = true) {s : Pos}
      (hl : Γ.tree.LiftK .eucl s Γ.focus) {A : Ty} (hT : Γ.WfTy (.dia A))
      (hU : Γ.WfTy (.at (.free s) (.dia A))) : LawInst Γ .top (WFF.ontoLiftDE Γ hl hT hU)
  /-- `glue` (plan §7.2u), an axiom: at a value pair, possible objects both present at `t` with
      one content there have a common extension. -/
  | glue {k : Kind} (hs : ModalSys.glue k = true) {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
      {A : Ty} (hT : Γ.WfTy (.at (.free t) (A.inst 0 t))) (hA : Γ.WfTy (.dia A)) :
      LawInst Γ .top (WFF.glueDia Γ ha.arrow hT hA)
  /-- `glue ser`: D's gluing row, K's at some successor, under `¬ν¬`. -/
  | glueD (hD : ModalSys.D = true) (hs : ModalSys.glue .ser = true) {A : Ty}
      (hT : (Γ.nu Γ.focus Γ.here).WfTy
        (.at (.free (Γ.newAt Γ.focus)) (A.inst 0 (Γ.newAt Γ.focus))))
      (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) :
      LawInst Γ .top (WFF.serD Γ (WFF.glueDia _ (Γ.arrow_nu Γ.focus Γ.here) hT hA))
  /-- `glue comp`, `glue eucl`: at a lift pair `(Γ.focus, q)`, K's gluing row at every
      successor of `q` (one of the focus's), under `ν_q`. -/
  | glueL {k : Kind} (hs : ModalSys.glue k = true) {q : Pos} (hl : Γ.tree.LiftK k Γ.focus q)
      {A : Ty} (hT : (Γ.nu q hl.has).WfTy (.at (.free (Γ.newAt q)) (A.inst 0 (Γ.newAt q))))
      (hA : (Γ.nu q hl.has).WfTy (.dia A)) :
      LawInst Γ .top (.nu q hl.has (WFF.glueDia _ (Γ.liftArrow hl) hT hA))
  /-- ⭐`pair k`: at a value pair of `k`, binary and nullary pairing (plan §7.2u). -/
  | pair {k : Kind} (hs : ModalSys.pair k = true) {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
      {A B : Ty} (hA : Γ.WfTy (.dia A)) (hB : Γ.WfTy (.dia B)) :
      LawInst Γ .top (WFF.pairDia Γ ha.arrow hA hB)
  /-- `pair ser`: D's pairing row, K's at some successor, under `¬ν¬`. -/
  | pairD (hD : ModalSys.D = true) (hs : ModalSys.pair .ser = true) {A B : Ty}
      (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) (hB : (Γ.nu Γ.focus Γ.here).WfTy (.dia B)) :
      LawInst Γ .top (WFF.serD Γ (WFF.pairDia _ (Γ.arrow_nu Γ.focus Γ.here) hA hB))
  /-- `pair comp`, `pair eucl`: at a lift pair `(Γ.focus, q)`, K's pairing row at every
      successor of `q`, under `ν_q`. -/
  | pairL {k : Kind} (hs : ModalSys.pair k = true) {q : Pos} (hl : Γ.tree.LiftK k Γ.focus q)
      {A B : Ty} (hA : (Γ.nu q hl.has).WfTy (.dia A)) (hB : (Γ.nu q hl.has).WfTy (.dia B)) :
      LawInst Γ .top (.nu q hl.has (WFF.pairDia _ (Γ.liftArrow hl) hA hB))
  /-- ⭐`ext k`: at a value pair of `k`, extension (plan §7.2u). -/
  | ext {k : Kind} (hs : ModalSys.ext k = true) {t : Pos} (ha : Γ.tree.ArrowK k Γ.focus t)
      {A : Ty} (hA : Γ.WfTy (.dia A)) :
      LawInst Γ .top (WFF.extDia Γ ha.arrow hA)
  /-- `ext ser`: D's extension row, K's at some successor, under `¬ν¬`. -/
  | extD (hD : ModalSys.D = true) (hs : ModalSys.ext .ser = true) {A : Ty}
      (hA : (Γ.nu Γ.focus Γ.here).WfTy (.dia A)) :
      LawInst Γ .top (WFF.serD Γ (WFF.extDia _ (Γ.arrow_nu Γ.focus Γ.here) hA))
  /-- `ext comp`, `ext eucl`: at a lift pair `(Γ.focus, q)`, K's extension row at every
      successor of `q`, under `ν_q`. -/
  | extL {k : Kind} (hs : ModalSys.ext k = true) {q : Pos} (hl : Γ.tree.LiftK k Γ.focus q)
      {A : Ty} (hA : (Γ.nu q hl.has).WfTy (.dia A)) :
      LawInst Γ .top (.nu q hl.has (WFF.extDia _ (Γ.liftArrow hl) hA))

/-- D's box row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_ontoBox_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {B : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).WfTy (B.inst 0 t)} {hT' : (Γ.nu m' hm').WfTy (B.inst 0 t')}
    {hB : (Γ.nu m hm).WfTy (.nu B)} {hB' : (Γ.nu m' hm').WfTy (.nu B)} :
    WFF.nu m hm (WFF.ontoBox (σ := σ) _ ha hT hB).neg =
      WFF.nu m' hm' (WFF.ontoBox _ ha' hT' hB').neg := by
  subst em et
  rfl

/-- D's dia row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_ontoDia_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {A : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).WfTy (.at (.free t) (A.inst 0 t))}
    {hT' : (Γ.nu m' hm').WfTy (.at (.free t') (A.inst 0 t'))}
    {hA : (Γ.nu m hm).WfTy (.dia A)} {hA' : (Γ.nu m' hm').WfTy (.dia A)} :
    WFF.nu m hm (WFF.ontoDia (σ := σ) _ ha hT hA).neg =
      WFF.nu m' hm' (WFF.ontoDia _ ha' hT' hA').neg := by
  subst em et
  rfl

/-- D's box injectivity row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_injBox_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {B : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).WfTy (B.inst 0 t)} {hT' : (Γ.nu m' hm').WfTy (B.inst 0 t')}
    {hB : (Γ.nu m hm).WfTy (.nu B)} {hB' : (Γ.nu m' hm').WfTy (.nu B)} :
    WFF.nu m hm (WFF.injBox (σ := σ) _ ha hT hB).neg =
      WFF.nu m' hm' (WFF.injBox _ ha' hT' hB').neg := by
  subst em et
  rfl

/-- D's dia injectivity row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_injDia_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {A : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).WfTy (.at (.free t) (A.inst 0 t))}
    {hT' : (Γ.nu m' hm').WfTy (.at (.free t') (A.inst 0 t'))}
    {hA : (Γ.nu m hm).WfTy (.dia A)} {hA' : (Γ.nu m' hm').WfTy (.dia A)} :
    WFF.nu m hm (WFF.injDia (σ := σ) _ ha hT hA).neg =
      WFF.nu m' hm' (WFF.injDia _ ha' hT' hA').neg := by
  subst em et
  rfl

/-- D's gluing row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_glueDia_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {A : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hT : (Γ.nu m hm).WfTy (.at (.free t) (A.inst 0 t))}
    {hT' : (Γ.nu m' hm').WfTy (.at (.free t') (A.inst 0 t'))}
    {hA : (Γ.nu m hm).WfTy (.dia A)} {hA' : (Γ.nu m' hm').WfTy (.dia A)} :
    WFF.nu m hm (WFF.glueDia (σ := σ) _ ha hT hA).neg =
      WFF.nu m' hm' (WFF.glueDia _ ha' hT' hA').neg := by
  subst em et
  rfl

/-- The gluing row, congruent in its second world. -/
theorem WFF.glueDia_congr {Γ : Ctx} {t t' : Pos} (et : t = t') {A : Ty}
    {ha : Γ.tree.Arrow Γ.focus t} {ha' : Γ.tree.Arrow Γ.focus t'}
    {hT : Γ.WfTy (.at (.free t) (A.inst 0 t))} {hT' : Γ.WfTy (.at (.free t') (A.inst 0 t'))}
    {hA hA' : Γ.WfTy (.dia A)} :
    WFF.glueDia (σ := σ) Γ ha hT hA = WFF.glueDia Γ ha' hT' hA' := by
  subst et
  rfl

/-- D's pairing row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_pairDia_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {A B : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hA : (Γ.nu m hm).WfTy (.dia A)} {hA' : (Γ.nu m' hm').WfTy (.dia A)}
    {hB : (Γ.nu m hm).WfTy (.dia B)} {hB' : (Γ.nu m' hm').WfTy (.dia B)} :
    WFF.nu m hm (WFF.pairDia (σ := σ) _ ha hA hB).neg =
      WFF.nu m' hm' (WFF.pairDia _ ha' hA' hB').neg := by
  subst em et
  rfl

/-- The pairing law, congruent in its world. -/
theorem WFF.pairDia_congr {Γ : Ctx} {t t' : Pos} (et : t = t') {A B : Ty}
    {ha : Γ.tree.Arrow Γ.focus t} {ha' : Γ.tree.Arrow Γ.focus t'}
    {hA hA' : Γ.WfTy (.dia A)} {hB hB' : Γ.WfTy (.dia B)} :
    WFF.pairDia (σ := σ) Γ ha hA hB = WFF.pairDia Γ ha' hA' hB' := by
  subst et
  rfl

/-- D's extension row, congruent in `ν`'s world and the new branch. -/
theorem WFF.nu_extDia_congr {Γ : Ctx} {m m' t t' : Pos} (em : m = m') (et : t = t') {A : Ty}
    {hm : Γ.tree.Has m} {hm' : Γ.tree.Has m'}
    {ha : (Γ.nu m hm).tree.Arrow (Γ.nu m hm).focus t}
    {ha' : (Γ.nu m' hm').tree.Arrow (Γ.nu m' hm').focus t'}
    {hA : (Γ.nu m hm).WfTy (.dia A)} {hA' : (Γ.nu m' hm').WfTy (.dia A)} :
    WFF.nu m hm (WFF.extDia (σ := σ) _ ha hA).neg = WFF.nu m' hm' (WFF.extDia _ ha' hA').neg := by
  subst em et
  rfl

/-- The extension law, congruent in its world. -/
theorem WFF.extDia_congr {Γ : Ctx} {t t' : Pos} (et : t = t') {A : Ty}
    {ha : Γ.tree.Arrow Γ.focus t} {ha' : Γ.tree.Arrow Γ.focus t'} {hA hA' : Γ.WfTy (.dia A)} :
    WFF.extDia (σ := σ) Γ ha hA = WFF.extDia Γ ha' hA' := by
  subst et
  rfl

/-! ## Boards and hypotheses at places -/

/-- ⭐**A board**: a context without its focus (as HOML's `Board`). -/
structure Board where
  tree : Tree
  bd : ℕ
  good : tree.Good bd

/-- A context's board. -/
abbrev Ctx.board (Γ : Ctx) : Board := ⟨Γ.tree, Γ.bd, Γ.good⟩

/-- ⭐**The board focused at a place.** -/
abbrev Board.at (B : Board) (p : Pos) (hp : B.tree.Has p) : Ctx :=
  ⟨B.tree, B.bd, p, B.good, hp⟩

/-- The same place in a larger context. -/
theorem Ctx.Inc.at {Γ Γ' : Ctx} (h : Γ.Inc Γ') (p : Pos) (hp : Γ.tree.Has p) :
    (Γ.board.at p hp).Inc (Γ'.board.at p (h.tree.sk.has p hp)) :=
  ⟨h.tree, rfl, h.sd⟩

/-- ⭐**A hypothesis on a board**: a formula at one of its places. -/
structure HypOn (σ : Signature) (B : Board) where
  pos : Pos
  has : B.tree.Has pos
  fml : WFF σ (B.at pos has)

/-- ⭐⭐**A hypothesis of a proof at `Γ`**: a formula at a place of `Γ`'s tree. -/
abbrev HypAt (σ : Signature) (Γ : Ctx) : Type := HypOn σ Γ.board

/-- A hypothesis at the focus. -/
abbrev HypAt.here {Γ : Ctx} (φ : WFF σ Γ) : HypAt σ Γ := ⟨Γ.focus, Γ.here, φ⟩

/-- ⭐**A hypothesis carried into a larger context.** -/
def HypOn.wk {Γ Γ' : Ctx} (h : Γ.Inc Γ') (x : HypOn σ Γ.board) : HypOn σ Γ'.board :=
  ⟨x.pos, h.tree.sk.has _ x.has, x.fml.wk (h.at x.pos x.has)⟩

/-- The hypothesis at its own context, as the sequents take it (`Hyp σ`). -/
abbrev HypOn.toHyp {B : Board} (x : HypOn σ B) : Hyp σ := ⟨B.at x.pos x.has, x.fml⟩

/-! ## The calculus -/

/-- ⭐⭐**Natural deduction on trees: proofs on a board, at a place**, with hypotheses at places
    of the board (as HOML's `Pf`).  Indexing by the board and the place, not by a context, keeps
    every conclusion's indices variables: `goto` and `⊥`'s reach change only the place.  Rules
    that grow the tree (`∀`-introduction, `∃`-elimination, `ν`-introduction, `◇⁰`, D's `D_open`)
    carry the hypotheses along the inclusion (`HypOn.wk`), so a new branch or a new root is new
    for the hypotheses too, and every term is a real proof.  The axioms' arrows are the tree's
    (`Tree.Arrow`). -/
inductive Pf (σ : Signature) :
    (B : Board) → (p : Pos) → (hp : B.tree.Has p) → List (HypOn σ B) → WFF σ (B.at p hp) → Type
  where
  /-- A hypothesis, at its place. -/
  | ax {B : Board} {H : List (HypOn σ B)} {x : HypOn σ B} (hm : x ∈ H) :
      Pf σ B x.pos x.has H x.fml
  /-- ⭐**A proof used in a larger context**, its hypotheses proved there. -/
  | use {B : Board} {p : Pos} {hp : B.tree.Has p} {Γ' : Ctx} {H : List (HypOn σ Γ'.board)}
      {H' : List (HypOn σ B)} (h : (B.at p hp).Inc Γ')
      (S : ∀ (i : ℕ) (x : HypOn σ B), H'[i]? = some x →
        Pf σ Γ'.board x.pos (h.tree.sk.has _ x.has) H (x.fml.wk (Ctx.Inc.at h x.pos x.has)))
      {φ : WFF σ (B.at p hp)} :
      Pf σ B p hp H' φ → Pf σ Γ'.board Γ'.focus Γ'.here H (φ.wk h)
  | top_intro {B p hp} {H : List (HypOn σ B)} : Pf σ B p hp H .top
  /-- ⭐**`⊥` is global**: at one place of the tree it gives anything at any other. -/
  | bot_elim {B p hp} {H : List (HypOn σ B)} {q : Pos} (hq : B.tree.Has q)
      (φ : WFF σ (B.at p hp)) : Pf σ B q hq H .bot → Pf σ B p hp H φ
  | and_intro {B p hp} {H : List (HypOn σ B)} {φ ψ : WFF σ (B.at p hp)} :
      Pf σ B p hp H φ → Pf σ B p hp H ψ → Pf σ B p hp H (φ.and ψ)
  | and_elim1 {B p hp} {H : List (HypOn σ B)} {φ ψ : WFF σ (B.at p hp)} :
      Pf σ B p hp H (φ.and ψ) → Pf σ B p hp H φ
  | and_elim2 {B p hp} {H : List (HypOn σ B)} {φ ψ : WFF σ (B.at p hp)} :
      Pf σ B p hp H (φ.and ψ) → Pf σ B p hp H ψ
  | or_intro1 {B p hp} {H : List (HypOn σ B)} {φ : WFF σ (B.at p hp)} (ψ : WFF σ (B.at p hp)) :
      Pf σ B p hp H φ → Pf σ B p hp H (φ.or ψ)
  | or_intro2 {B p hp} {H : List (HypOn σ B)} (φ : WFF σ (B.at p hp)) {ψ : WFF σ (B.at p hp)} :
      Pf σ B p hp H ψ → Pf σ B p hp H (φ.or ψ)
  | or_elim {B p hp} {H : List (HypOn σ B)} {φ ψ χ : WFF σ (B.at p hp)} :
      Pf σ B p hp H (φ.or ψ) → Pf σ B p hp (⟨p, hp, φ⟩ :: H) χ →
      Pf σ B p hp (⟨p, hp, ψ⟩ :: H) χ → Pf σ B p hp H χ
  | imp_intro {B p hp} {H : List (HypOn σ B)} {φ ψ : WFF σ (B.at p hp)} :
      Pf σ B p hp (⟨p, hp, φ⟩ :: H) ψ → Pf σ B p hp H (φ.imp ψ)
  | imp_elim {B p hp} {H : List (HypOn σ B)} {φ ψ : WFF σ (B.at p hp)} :
      Pf σ B p hp H (φ.imp ψ) → Pf σ B p hp H φ → Pf σ B p hp H ψ
  | lem {B p hp} {H : List (HypOn σ B)} (φ : WFF σ (B.at p hp)) :
      Pf σ B p hp H (φ.or φ.neg)
  /-- `∀`-introduction: the slot instantiated at a fresh root of the focus. -/
  | all_intro {B p hp} {H : List (HypOn σ B)} {T : Ty} {hT : (B.at p hp).WfTy T}
      {φ : WFF σ ((B.at p hp).bind T hT)} :
      Pf σ ((B.at p hp).addEntry T hT).board p ((B.at p hp).addEntry T hT).here
        (H.map (HypOn.wk ((B.at p hp).inc_addEntry T hT))) φ.instFresh →
      Pf σ B p hp H (.all T hT φ)
  /-- `∀`-elimination, at a term of the slot's type at the focus. -/
  | all_elim {B p hp} {H : List (HypOn σ B)} {T : Ty} {hT : (B.at p hp).WfTy T}
      {φ : WFF σ ((B.at p hp).bind T hT)} (t : Term σ (B.at p hp) T) :
      Pf σ B p hp H (.all T hT φ) → Pf σ B p hp H (φ.inst t)
  /-- `∃`-introduction, at a term of the slot's type at the focus. -/
  | ex_intro {B p hp} {H : List (HypOn σ B)} {T : Ty} {hT : (B.at p hp).WfTy T}
      {φ : WFF σ ((B.at p hp).bind T hT)} (t : Term σ (B.at p hp) T) :
      Pf σ B p hp H (φ.inst t) → Pf σ B p hp H (.ex T hT φ)
  /-- `∃`-elimination: a fresh root of the focus. -/
  | ex_elim {B p hp} {H : List (HypOn σ B)} {T : Ty} {hT : (B.at p hp).WfTy T}
      {φ : WFF σ ((B.at p hp).bind T hT)} {χ : WFF σ (B.at p hp)} :
      Pf σ B p hp H (.ex T hT φ) →
      Pf σ ((B.at p hp).addEntry T hT).board p ((B.at p hp).addEntry T hT).here
        (⟨p, ((B.at p hp).addEntry T hT).here, φ.instFresh⟩ ::
          H.map (HypOn.wk ((B.at p hp).inc_addEntry T hT)))
        (χ.wk ((B.at p hp).inc_addEntry T hT)) →
      Pf σ B p hp H χ
  | eq_intro {B p hp} {H : List (HypOn σ B)} (t : Term σ (B.at p hp) .base) :
      Pf σ B p hp H (.eq t t)
  | eq_elim {B p hp} {H : List (HypOn σ B)}
      {φ : WFF σ ((B.at p hp).bind .base Tree.WfTy.base)} (s t : Term σ (B.at p hp) .base) :
      Pf σ B p hp H (.eq s t) → Pf σ B p hp H (φ.inst s) → Pf σ B p hp H (φ.inst t)
  /-- ⭐**`ν`-introduction**: up a new branch of `m`. -/
  | nu_intro {B p hp} {H : List (HypOn σ B)} {m : Pos} {hm : B.tree.Has m}
      {φ : WFF σ ((B.at p hp).nu m hm)} :
      Pf σ ((B.at p hp).nu m hm).board p ((B.at p hp).nu m hm).here
        (H.map (HypOn.wk ((B.at p hp).inc_nu m hm))) φ →
      Pf σ B p hp H (.nu m hm φ)
  /-- ⭐**`ν`-elimination**: the new branch sent to any `l` one move from `m`. -/
  | nu_elim {B p hp} {H : List (HypOn σ B)} {m : Pos} {hm : B.tree.Has m}
      {φ : WFF σ ((B.at p hp).nu m hm)} {l : Pos} (ha : B.tree.Arrow m l) :
      Pf σ B p hp H (.nu m hm φ) → Pf σ B p hp H (φ.move ((B.at p hp).nuE m hm ha))
  | goto_intro {B p hp} {H : List (HypOn σ B)} {t : Pos} {ha : B.tree.Arrow p t}
      {φ : WFF σ ((B.at p hp).goto t ha)} :
      Pf σ B t ha.has.2 H φ → Pf σ B p hp H (.goto t ha φ)
  | goto_elim {B p hp} {H : List (HypOn σ B)} {t : Pos} {ha : B.tree.Arrow p t}
      {φ : WFF σ ((B.at p hp).goto t ha)} :
      Pf σ B p hp H (.goto t ha φ) → Pf σ B t ha.has.2 H φ
  /-- `◇⁰`-introduction, the content opened. -/
  | opn_intro {B p hp} {H : List (HypOn σ B)} {y : Addr} {hy : ∃ X, B.tree.Wit y X}
      (ho : B.tree.Opened y) {φ : WFF σ ((B.at p hp).openW y hy)} :
      Pf σ ((B.at p hp).openW y hy).board p ((B.at p hp).openW y hy).here
        (H.map (HypOn.wk ((B.at p hp).inc_openW y hy))) φ →
      Pf σ B p hp H (.opn y hy φ)
  /-- ⭐**`◇⁰`-elimination**: the content opened. -/
  | opn_elim {B p hp} {H : List (HypOn σ B)} {y : Addr} {hy : ∃ X, B.tree.Wit y X}
      {φ : WFF σ ((B.at p hp).openW y hy)} {χ : WFF σ (B.at p hp)} :
      Pf σ B p hp H (.opn y hy φ) →
      Pf σ ((B.at p hp).openW y hy).board p ((B.at p hp).openW y hy).here
        (⟨p, ((B.at p hp).openW y hy).here, φ⟩ ::
          H.map (HypOn.wk ((B.at p hp).inc_openW y hy)))
        (χ.wk ((B.at p hp).inc_openW y hy)) →
      Pf σ B p hp H χ
  /-- ⭐**D: a new branch anywhere** (V13's `D_open`): every world has a successor. -/
  | D_open {B p hp} {H : List (HypOn σ B)} (hD : ModalSys.D = true) {m : Pos}
      (hm : B.tree.Has m) {χ : WFF σ (B.at p hp)} :
      Pf σ ((B.at p hp).nu m hm).board p ((B.at p hp).nu m hm).here
        (H.map (HypOn.wk ((B.at p hp).inc_nu m hm))) (χ.wk ((B.at p hp).inc_nu m hm)) →
      Pf σ B p hp H χ
  /-- ⭐**The strong laws** (plan §7.2j, step 5c): a law's premise gives its conclusion. -/
  | law {B p hp} {H : List (HypOn σ B)} {pre post : WFF σ (B.at p hp)}
      (hL : LawInst (B.at p hp) pre post) : Pf σ B p hp H pre → Pf σ B p hp H post

/-- ⭐⭐**Proofs at a context**: on its board, at its focus. -/
abbrev Proof (σ : Signature) (Γ : Ctx) (H : List (HypAt σ Γ)) (φ : WFF σ Γ) : Type :=
  Pf σ Γ.board Γ.focus Γ.here H φ

/-! ## First consequences -/

/-- Rewriting a proof's hypotheses and conclusion. -/
def Pf.cast {B : Board} {p : Pos} {hp : B.tree.Has p} {H H' : List (HypOn σ B)}
    {φ φ' : WFF σ (B.at p hp)} (eH : H = H') (eφ : φ = φ') (q : Pf σ B p hp H φ) :
    Pf σ B p hp H' φ' :=
  eH ▸ eφ ▸ q

/-- A hypothesis at the focus proves itself. -/
def Proof.hyp {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} (hm : HypAt.here φ ∈ H) :
    Proof σ Γ H φ :=
  .ax hm

/-- ⭐**A proof carried into a larger context**: `use` with the hypotheses themselves. -/
def Proof.wk {Γ Γ' : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ} (h : Γ.Inc Γ')
    (p : Proof σ Γ H φ) : Proof σ Γ' (H.map (.wk h)) (φ.wk h) :=
  .use h (fun _ x hx => .ax (x := x.wk h) (List.mem_map_of_mem (List.mem_of_getElem? hx))) p

theorem List.map_sub {α β : Type} (f : α → β) {l l' : List α} (h : ∀ x ∈ l, x ∈ l') :
    ∀ y ∈ l.map f, y ∈ l'.map f := fun _ hy => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact List.mem_map_of_mem (h x hx)

theorem List.cons_sub {α : Type} (a : α) {l l' : List α} (h : ∀ x ∈ l, x ∈ l') :
    ∀ y ∈ a :: l, y ∈ a :: l' := fun _ hy =>
  (List.mem_cons.mp hy).elim (fun e => e ▸ List.mem_cons_self) fun h' =>
    List.mem_cons_of_mem _ (h _ h')

/-- ⭐**More hypotheses**: a proof from `H` is one from any list containing `H`. -/
def Pf.addHyps : {B : Board} → {p : Pos} → {hp : B.tree.Has p} → {H H' : List (HypOn σ B)} →
    {φ : WFF σ (B.at p hp)} → Pf σ B p hp H φ → (∀ x ∈ H, x ∈ H') → Pf σ B p hp H' φ
  | _, _, _, _, _, _, .ax hm, h => .ax (h _ hm)
  | _, _, _, _, _, _, .use hi S p, h => .use hi (fun i x hx => (S i x hx).addHyps h) p
  | _, _, _, _, _, _, .top_intro, _ => .top_intro
  | _, _, _, _, _, _, .bot_elim hq φ p, h => .bot_elim hq φ (p.addHyps h)
  | _, _, _, _, _, _, .and_intro p q, h => .and_intro (p.addHyps h) (q.addHyps h)
  | _, _, _, _, _, _, .and_elim1 p, h => .and_elim1 (p.addHyps h)
  | _, _, _, _, _, _, .and_elim2 p, h => .and_elim2 (p.addHyps h)
  | _, _, _, _, _, _, .or_intro1 ψ p, h => .or_intro1 ψ (p.addHyps h)
  | _, _, _, _, _, _, .or_intro2 φ p, h => .or_intro2 φ (p.addHyps h)
  | _, _, _, _, _, _, .or_elim p q r, h =>
      .or_elim (p.addHyps h) (q.addHyps (List.cons_sub _ h)) (r.addHyps (List.cons_sub _ h))
  | _, _, _, _, _, _, .imp_intro p, h => .imp_intro (p.addHyps (List.cons_sub _ h))
  | _, _, _, _, _, _, .imp_elim p q, h => .imp_elim (p.addHyps h) (q.addHyps h)
  | _, _, _, _, _, _, .lem φ, _ => .lem φ
  | _, _, _, _, _, _, .all_intro p, h => .all_intro (p.addHyps (List.map_sub _ h))
  | _, _, _, _, _, _, .all_elim t p, h => .all_elim t (p.addHyps h)
  | _, _, _, _, _, _, .ex_intro t p, h => .ex_intro t (p.addHyps h)
  | _, _, _, _, _, _, .ex_elim p q, h =>
      .ex_elim (p.addHyps h) (q.addHyps (List.cons_sub _ (List.map_sub _ h)))
  | _, _, _, _, _, _, .eq_intro t, _ => .eq_intro t
  | _, _, _, _, _, _, .eq_elim s t p q, h => .eq_elim s t (p.addHyps h) (q.addHyps h)
  | _, _, _, _, _, _, .nu_intro p, h => .nu_intro (p.addHyps (List.map_sub _ h))
  | _, _, _, _, _, _, .nu_elim ha p, h => .nu_elim ha (p.addHyps h)
  | _, _, _, _, _, _, .goto_intro p, h => .goto_intro (p.addHyps h)
  | _, _, _, _, _, _, .goto_elim p, h => .goto_elim (p.addHyps h)
  | _, _, _, _, _, _, .opn_intro ho p, h => .opn_intro ho (p.addHyps (List.map_sub _ h))
  | _, _, _, _, _, _, .opn_elim p q, h =>
      .opn_elim (p.addHyps h) (q.addHyps (List.cons_sub _ (List.map_sub _ h)))
  | _, _, _, _, _, _, .D_open hD hm p, h => .D_open hD hm (p.addHyps (List.map_sub _ h))
  | _, _, _, _, _, _, .law hL p, h => .law hL (p.addHyps h)

end V14
