import QML.QML_v14_Subst

/-!
# QML v14 — η-expansion

Every address visible at the focus whose type is well formed there is a term: its η-expansion,
built through the introduction forms, one for each type former (as V13's `QML_v13_Eta`).  Terms
are η-long, so this is how a variable of compound type enters a term, and how the quantifier rules
instantiate at an address.

* A base address is a variable; `𝟙` is `unit`; a pair is the pair of its projections.
* `ν.B`: `nutm` of the expansion of the family applied at the term's own new, frozen branch;
  closing over the branch gives `B` back, since `B` cannot mention a branch that is new.
* `@t A`: `atm` of the expansion at `t`.
* `◇A`: `diatm` built on the address itself, the expansion of its content at the new branch.

This is why `Tree.WfTy` forms its bodies at every fresh branch, frozen or not: a term's own
branch is frozen.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Size of types -/

/-- The size of a type: the measure for η-expansion. -/
def Ty.size : Ty → ℕ
  | .base => 1
  | .unit => 1
  | .prod A B => A.size + B.size + 1
  | .nu B => B.size + 1
  | .at _ A => A.size + 1
  | .dia A => A.size + 1

/-- Opening keeps the size. -/
theorem Ty.size_inst : ∀ (k : ℕ) (p : Pos) (A : Ty), (A.inst k p).size = A.size
  | _, _, .base => rfl
  | _, _, .unit => rfl
  | k, p, .prod A B => by simp only [Ty.inst, Ty.size, Ty.size_inst k p A, Ty.size_inst k p B]
  | k, p, .nu B => by simp only [Ty.inst, Ty.size, Ty.size_inst (k + 1) p B]
  | k, p, .at _ A => by simp only [Ty.inst, Ty.size, Ty.size_inst k p A]
  | k, p, .dia A => by simp only [Ty.inst, Ty.size, Ty.size_inst (k + 1) p A]

/-! ## Inverting well-formedness -/

namespace Tree.WfTy

theorem prod_inv {L : Tree} {p : Pos} {A B : Ty} (h : L.WfTy p (.prod A B)) :
    L.WfTy p A ∧ L.WfTy p B := by
  cases h with | prod h₁ h₂ => exact ⟨h₁, h₂⟩

theorem nu_inv {L : Tree} {p : Pos} {B : Ty} (h : L.WfTy p (.nu B)) :
    ∀ b, L.FreshB b → ∀ f, (L.add (b :: p) f).WfTy p (B.inst 0 (b :: p)) := by
  cases h with | nu h => exact h

theorem at_inv {L : Tree} {p t : Pos} {A : Ty} (h : L.WfTy p (.at (.free t) A)) :
    L.Arrow p t ∧ L.WfTy t A := by
  cases h with | «at» h₁ h₂ => exact ⟨h₁, h₂⟩

theorem not_at_bnd {L : Tree} {p : Pos} {i : ℕ} {A : Ty} (h : L.WfTy p (.at (.bnd i) A)) :
    False := by
  cases h

theorem dia_inv {L : Tree} {p : Pos} {A : Ty} (h : L.WfTy p (.dia A)) :
    ∀ b, L.FreshB b → ∀ f, (L.add (b :: p) f).WfTy (b :: p) (A.inst 0 (b :: p)) := by
  cases h with | dia h => exact h

end Tree.WfTy

/-- ⭐**A possible content is opened once opened.** -/
theorem Tree.Wit.opened_openW {L : Tree} :
    ∀ {y : Addr} {X : Ty}, L.Wit y X → (L.openW y).Opened y
  | .step v (.dia (.free u)), _, ⟨_, _, ha, _⟩ => by
      have hu : L.Has u := by
        cases hp : v.pos with
        | free q => rw [hp] at ha; exact (Tree.Arrow.has ha).2
        | bnd _ => rw [hp] at ha; exact ha.elim
      exact Tree.opened_openW_self hu rfl
  | .step _ (.dia (.bnd _)), _, h => h.elim
  | .root _, _, h => h.elim
  | .step _ .fst, _, h => h.elim
  | .step _ .snd, _, h => h.elim
  | .step _ (.app _), _, h => h.elim
  | .step _ (.at _), _, h => h.elim

/-! ## η-expansion -/

/-- The family applied at the term's own branch is typed in the child. -/
theorem View.ty_app {V : View} {w : Addr} {B : V14.Ty} (h : V.Ty w (.nu B)) :
    V.child.Ty (.step w (.app (.free V.c))) (B.inst 0 V.c) := by
  refine ⟨h.1, B, V.tree_child.ref h.2, ?_, rfl⟩
  change V.child.tree.ArrowW w.pos (.free V.c)
  rw [h.1]
  exact V.arrow_child

/-- A possible object's content is typed in its body. -/
theorem View.ty_contC {V : View} {w : Addr} {A : V14.Ty} (h : V.Ty w (.dia A)) :
    (V.diaBody w ⟨A, h⟩).Ty (V.contC w) (A.inst 0 V.c) :=
  ⟨rfl, ((Tree.le_openW _ _).wit (View.wit_contC h)).ref (View.wit_contC h).opened_openW⟩

/-- ⭐**η-expansion**: an address visible at the focus, of a type well formed there, as a term. -/
def Term.eta {σ : Signature} : (T : Ty) → {V : View} → (w : Addr) → V.Ty w T →
    V.tree.WfTy V.focus T → Term σ V T
  | .base, _, w, h, _ => .var w h
  | .unit, _, _, _, _ => .unit
  | .prod A B, _, w, h, hT =>
      .pair (Term.eta A (.step w .fst) ⟨h.1, B, h.2⟩ hT.prod_inv.1)
        (Term.eta B (.step w .snd) ⟨h.1, A, h.2⟩ hT.prod_inv.2)
  | .nu B, V, w, h, hT =>
      have e : (B.inst 0 V.c).abst 0 V.c = B :=
        Ty.abst_inst (V.not_has_bd V.focus) 0 B (V.good.ref h.2).2
      e ▸ .nutm (Term.eta (B.inst 0 V.c) (V := V.child) (.step w (.app (.free V.c)))
        (View.ty_app h) (hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true))
  | .at (.free t) A, V, w, h, hT =>
      .atm t hT.at_inv.1
        (Term.eta A (V := V.at t hT.at_inv.1.has.2) (.step w (.at (.free t))) ⟨rfl, h.2⟩
          hT.at_inv.2)
  | .at (.bnd _) _, _, _, _, hT => absurd hT Tree.WfTy.not_at_bnd
  | .dia A, V, w, h, hT =>
      have hA := hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true
      have e : (A.inst 0 V.c).abst 0 V.c = A :=
        Ty.abst_inst (V.not_has_bd V.focus) 0 A (V.good.ref h.2).2
      e ▸ .diatm w ⟨A, h⟩ hA
        (Term.eta (A.inst 0 V.c) (V := V.diaBody w ⟨A, h⟩) (V.contC w) (View.ty_contC h)
          (hA.mono (Tree.le_openW V.child.tree (V.contC w))))
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

/-! ## The fresh root of the quantifier rules -/

/-- The fresh root `∀`-introduction and `∃`-elimination add. -/
abbrev Ctx.freshAddr (Δ : Ctx) : Addr := .root ⟨Δ.focus, .free Δ.nextEntry⟩

theorem Ctx.ty_fresh (Δ : Ctx) (T : Ty) (hT : Δ.toView.WfTy T) :
    (Δ.addEntry T hT).toView.Ty Δ.freshAddr T :=
  ⟨rfl, Δ.entry_addEntry T hT⟩

/-- The fresh root, η-expanded. -/
abbrev Term.freshEta {σ : Signature} (Δ : Ctx) (T : Ty) (hT : Δ.toView.WfTy T) :
    Term σ (Δ.addEntry T hT).toView T :=
  Term.eta T Δ.freshAddr (Δ.ty_fresh T hT) (hT.mono (Δ.le_addEntry T hT))

/-- ⭐**A binder's body at the fresh root, η-expanded**: the sequent calculus's `∀R` and `∃L`
    (V13's `instFresh`).  Natural deduction's `WFF.instFresh` renames the slot to the root; the
    two are the same up to Leibniz (`Proof.Raw.instEta_iff`). -/
def WFF.instEta {σ : Signature} {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    (φ : WFF σ (Γ.bind T hT)) : WFF σ (Γ.addEntry T hT) :=
  WFF.subst (Subst.OnC.inst (Γ.le_addEntry T hT) rfl rfl
    ((Term.freshEta (σ := σ) Γ T hT).ent_fits (.refl _))) φ

end V14
