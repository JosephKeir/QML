import QML.QML_v14_Ctx

/-!
# QML v14 — terms

Terms at a view, one introduction form for each type former (`docs/v14-plan.md` §2.3), as V13's
`QML_v13_Terms`.  Terms are η-long and β-normal: eliminations are address steps, so a variable is
an address of base type only (decided 2026-12-10), and a variable of another type is reached through
its components and values.

* `nutm t`: an object of `ν.B`, from a term `t` at a new, frozen branch `c` of the focus
  (`View.child`), the focus staying; its type is `t`'s closed over `c`.  `□A`'s objects are
  `nutm (atm c t)`.  Introductions close, so `c` is gone from the type by construction.
* `atm t u`: an object of `@t A`, from a term `u` formed at `t`, one move from the focus.
* `opm y u`: an object of `◇⁰_y B`, a pair: evidence that `y` is present (opened, or an object of
  `◇⁰_y B'` held: `Tree.Present`) and a term `u` with `y` opened.  So `◇⁰_y B` is empty where `y`
  is absent, as `◇⁰_y φ` is false there, and every `opm` has a value.
* `diatm x u`: a possible object built on the held possible object `x` (visible at the focus), from
  a term `u` at the new frozen branch, with `x`'s content there opened (`View.diaBody`); its
  content type is `u`'s closed over the branch, and must be well formed at the branch without the
  opening, as `◇A` forms it: the opening serves the term, not its type, which can mention `x`'s
  content only under `◇⁰`, as a formula can.  It is
  present where `x` is: a term redescribes contents, and never makes a new extent (D18).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace View

/-! ## A term's own branch -/

/-- ⭐**A term's own `ν`**: a new, frozen branch at the focus, the focus staying. -/
abbrev child (V : View) : View := V.addChild V.focus V.here true

/-- The branch a term's own `ν` opens. -/
abbrev c (V : View) : Pos := V.newAt V.focus

/-- The tree of a view grows into its child's. -/
theorem tree_child (V : View) : V.tree.Le V.child.tree := Tree.le_add (V.not_has_bd _) true

/-- The new branch is in the child's tree. -/
theorem child_has_c (V : View) : V.child.tree.Has V.c := ⟨Layer.new true, if_pos rfl⟩

/-- ⭐**Going up the new branch is a move.** -/
theorem arrow_child (V : View) : V.child.tree.Arrow V.focus V.c :=
  .up V.child.here V.child_has_c

/-- The content of a possible object visible at the focus, read at the new branch. -/
abbrev contC (V : View) (x : Addr) : Addr := .step x (.dia (.free V.c))

/-- ⭐**A possible object's content at the new branch is a possible content there.** -/
theorem wit_contC {V : View} {x : Addr} {X : V14.Ty} (hx : V.Ty x (.dia X)) :
    V.child.tree.Wit (V.contC x) (X.inst 0 V.c) := by
  refine ⟨X, V.tree_child.ref hx.2, ?_, rfl⟩
  change Tree.ArrowW _ x.pos (.free V.c)
  rw [hx.1]
  exact V.arrow_child

/-- ⭐**A possible object's body**: at the new frozen branch, with `x`'s content there opened. -/
def diaBody (V : View) (x : Addr) (hx : ∃ X, V.Ty x (.dia X)) : View :=
  (V.child.at V.c V.child_has_c).openW (V.contC x) (hx.elim fun _ h => ⟨_, wit_contC h⟩)

end View

mutual
  /-- Function symbols applied to some of their arguments. -/
  inductive Func (σ : Signature) : View → ℕ → Type where
    | F {V : View} {n : ℕ} (f : {f : σ.FuncSyms // σ.funcArity f = n}) : Func σ V n
    | eval {V : View} {n : ℕ} : Func σ V (n + 1) → Term σ V .base → Func σ V n

  /-- ⭐**Terms**, typed: one introduction form for each type former. -/
  inductive Term (σ : Signature) : View → Ty → Type where
    /-- A variable: an address of base type visible at the focus. -/
    | var {V : View} (v : Addr) (h : V.Ty v .base) : Term σ V .base
    | func {V : View} : Func σ V 0 → Term σ V .base
    | unit {V : View} : Term σ V .unit
    | pair {V : View} {A B : Ty} : Term σ V A → Term σ V B → Term σ V (.prod A B)
    /-- `ν.B`'s objects: a term at a new, frozen branch, the focus staying. -/
    | nutm {V : View} {B : Ty} : Term σ V.child B → Term σ V (.nu (B.abst 0 V.c))
    /-- `@t A`'s objects: a term formed at `t`, one move away. -/
    | atm {V : View} {A : Ty} (t : Pos) (ha : V.tree.Arrow V.focus t) :
        Term σ (V.at t ha.has.2) A → Term σ V (.at (.free t) A)
    /-- `◇⁰_y B`'s objects: evidence that `y` is present, and a term with `y` opened. -/
    | opm {V : View} {B : Ty} (y : Addr) (hy : ∃ X, V.tree.Wit y X) (hp : V.tree.Present y) :
        Term σ (V.openW y hy) B → Term σ V (.opn y B)
    /-- `◇A`'s objects: built on a held possible object `x`, from a term at the new branch with
        `x`'s content opened (D18). -/
    | diatm {V : View} {A : Ty} (x : Addr) (hx : ∃ X, V.Ty x (.dia X))
        (hA : V.child.tree.WfTy V.c A) :
        Term σ (V.diaBody x hx) A → Term σ V (.dia (A.abst 0 V.c))
end

/-! ## Opening what was shifted -/

theorem WRef.inst_shift (k : ℕ) (p : Pos) : ∀ w : WRef, (w.shift k).inst k p = w
  | .free _ => rfl
  | .bnd i => by
      by_cases h : k ≤ i
      · have h₁ : i + 1 ≠ k := Nat.ne_of_gt (Nat.lt_succ_of_le h)
        have h₂ : k < i + 1 := Nat.lt_succ_of_le h
        change (if k ≤ i then bnd (i + 1) else bnd i).inst k p = bnd i
        rw [if_pos h]
        change (if i + 1 = k then free p
          else if k < i + 1 then bnd (i + 1 - 1) else bnd (i + 1)) = _
        rw [if_neg h₁, if_pos h₂, Nat.add_sub_cancel]
      · have h₁ : i ≠ k := fun e => h (Nat.le_of_eq e.symm)
        have h₂ : ¬ k < i := fun hk => h (Nat.le_of_lt hk)
        change (if k ≤ i then bnd (i + 1) else bnd i).inst k p = bnd i
        rw [if_neg h]
        change (if i = k then free p else if k < i then bnd (i - 1) else bnd i) = _
        rw [if_neg h₁, if_neg h₂]

theorem Step.inst_shift (k : ℕ) (p : Pos) : ∀ s : Step, (s.shift k).inst k p = s
  | .fst => rfl
  | .snd => rfl
  | .app w => congrArg Step.app (w.inst_shift k p)
  | .at w => congrArg Step.at (w.inst_shift k p)
  | .dia w => congrArg Step.dia (w.inst_shift k p)
  | .opn => rfl

theorem Addr.inst_shift (k : ℕ) (p : Pos) : ∀ v : Addr, (v.shift k).inst k p = v
  | .root _ => rfl
  | .step v s => by
      simp only [Addr.shift, Addr.inst, Addr.inst_shift k p v, Step.inst_shift k p s]

/-- ⭐**Opening a shifted type gives it back.** -/
theorem Ty.inst_shift : ∀ (k : ℕ) (p : Pos) (A : Ty), (A.shift k).inst k p = A
  | _, _, .base => rfl
  | _, _, .unit => rfl
  | k, p, .prod A B => by simp only [Ty.shift, Ty.inst, Ty.inst_shift k p A, Ty.inst_shift k p B]
  | k, p, .nu B => by simp only [Ty.shift, Ty.inst, Ty.inst_shift (k + 1) p B]
  | k, p, .at w A => by simp only [Ty.shift, Ty.inst, WRef.inst_shift, Ty.inst_shift k p A]
  | k, p, .opn y B => by simp only [Ty.shift, Ty.inst, Addr.inst_shift, Ty.inst_shift k p B]
  | k, p, .dia A => by simp only [Ty.shift, Ty.inst, Ty.inst_shift (k + 1) p A]

/-- `@c A` closed over `c`: `@▢0`, with `A` closed over `c`. -/
theorem Ty.abst_at_self (A : Ty) (c : Pos) :
    (Ty.at (.free c) A).abst 0 c = .at (.bnd 0) (A.abst 0 c) := by
  simp only [Ty.abst, WRef.abst, if_true]

/-- ⭐**A necessary object** from a term of `A` at the new branch: `nutm (atm c t)`, of type
    `ν. @▢0 A`, with `A` closed over the branch (so `A` may say what holds there). -/
def Term.boxtm {σ : Signature} {V : View} {A : Ty}
    (t : Term σ (V.child.at V.c V.child_has_c) A) :
    Term σ V (.nu (.at (.bnd 0) (A.abst 0 V.c))) :=
  Ty.abst_at_self A V.c ▸ .nutm (Term.atm V.c V.arrow_child t)

/-! ## Support of terms' types -/

/-- A type closed over a fresh branch is supported by the tree without it. -/
theorem Tree.suppTy_abst_add {L : Tree} {c : Pos} {f : Bool} {B : Ty}
    (hB : (L.add c f).SuppTy B) : (B.abst 0 c).Supp L.Has L.HasRoot 1 :=
  Ty.Supp.mono (fun _ ⟨hq, h'⟩ => (Tree.has_add h').resolve_left hq)
    (fun _ => Tree.hasRoot_add) (Nat.le_refl _) (Ty.Supp.abst (Nat.le_refl 0) hB)

/-- ⭐**A term's type is supported by its view's tree.** -/
theorem Term.suppTy : ∀ {V : View} {T : Ty}, Term σ V T → V.tree.SuppTy T
  | _, _, .var _ _ => trivial
  | _, _, .func _ => trivial
  | _, _, .unit => trivial
  | _, _, .pair s t => ⟨Term.suppTy s, Term.suppTy t⟩
  | V, _, .nutm t => Tree.suppTy_abst_add (Term.suppTy t)
  | V, _, .atm _ ha u => by
      have hu := Term.suppTy u
      exact ⟨(Tree.Arrow.has ha).2, hu⟩
  | V, _, .opm y hy _ u => by
      have hu := Term.suppTy u
      exact ⟨hy.elim fun _ hX => (V.good.wit' hX).1, Tree.openW_le _ y hu⟩
  | V, _, .diatm x hx _ u => by
      have hu := Term.suppTy u
      exact Tree.suppTy_abst_add (Tree.openW_le _ (V.contC x) hu)

end V14
