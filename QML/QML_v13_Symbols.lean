import Mathlib.Tactic

/-!
# QML v13 — symbols: modal systems, signatures, types, names, addresses

V13 is the stacked core (`docs/stacked-core-spec.md`): the extended language, with possible
objects (`◇⁰`) and `⇑` in every system, and a stacked natural deduction as its calculus.  This
file holds what every other file uses.

* `ModalSys`: the axioms in force, every flag off being K.  The `Opt` flag of v12m is gone:
  possible objects are always there (spec D6).
* `Signature`, `VarType`: as in v12m.  Annotations are gone (spec D14): with `≡` a
  definition, nothing reads a term's witnesses off its type.
* **Names** (spec §1.3, §5.2): a root records the **layer** it was added at, counted from the
  bottom, and a name within it: `free n` (positional in the layer's list of entries) or `bnd d`
  (a bound slot, locally nameless, `d` the binder depth).
* **Addresses** (`VarSymb`): a root and steps.  `fst` and `snd` stay at the layer.  `box d` reads a
  necessary object, and `dia d` a possible one, `d` layers up (spec §5.13, D16).  An address's layer
  is its root's plus its steps' (`VarSymb.layer`), so no step goes down.
* **Arrows** (`ModalSys.arr`): which `d` type, i.e. along which a necessary object has a value: `1`
  always, `0` under T, `2` and more under 4.  B and 5 will compute arrows from marks on layers
  (spec §5.14).
-/

namespace V13

/-! ## Modal systems -/

/-- ⭐**The modal principles in force.**  K has every flag off (`ModalSys.K`).  The weak flags add
    a kind of arrow; the strong ones say that the item map along it is onto, for necessary objects
    (`…Strong`) or possible ones (`…StrongW`) (spec D12). -/
class ModalSys where
  /-- T: a reflexive arrow at each world. -/
  T : Bool := false
  /-- D: every world has a successor. -/
  D : Bool := false
  /-- B: a way back for each arrow. -/
  B : Bool := false
  /-- 4: composite arrows. -/
  Four : Bool := false
  /-- 5: side arrows between successors of one world. -/
  Five : Bool := false
  /-- Strong T: every object is the value here of a necessary object. -/
  TStrong : Bool := false
  /-- Strong T, witnessed: every object is a possible object's content here. -/
  TStrongW : Bool := false
  /-- Strong D: some possible object has a nonempty extent. -/
  DStrongW : Bool := false
  /-- Strong B: along a way back, every object at its target is the value of a necessary object
      at its source (per arrow, spec §3.11). -/
  BStrong : Bool := false
  /-- Strong B, witnessed: the same for possible objects' contents. -/
  BStrongW : Bool := false
  /-- Strong 4: along an arrow, every necessary object at its target is the `keep` of one at its
      source. -/
  FourStrong : Bool := false
  /-- Strong 4, witnessed: the same for possible objects. -/
  FourStrongW : Bool := false
  /-- Strong 5: along a side arrow, every necessary object at its target is the side item of one
      two layers down. -/
  FiveStrong : Bool := false

/-- The system K. -/
def ModalSys.K : ModalSys := {}

/-! ## Signatures and types -/

/-- A first-order signature: function and relation symbols with arities. -/
structure Signature where
  FuncSyms : Type
  RelSyms : Type
  funcArity : FuncSyms → ℕ
  relArity : RelSyms → ℕ
  [decEqF : DecidableEq FuncSyms]
  [decEqR : DecidableEq RelSyms]

attribute [instance] Signature.decEqF Signature.decEqR

/-- The types of variables: base objects, the unit, products, necessary objects (`□A`) and
    possible objects (`◇A`). -/
inductive VarType where
  | Var
  | VTypeOne
  | VTypeProd (A B : VarType)
  | VTypeBox (A : VarType)
  | VTypeDia (A : VarType)
deriving DecidableEq

/-! ## Names and addresses -/

/-- A name within a layer: a free root, positional in the layer's entries, or a bound slot at
    binder depth `d`. -/
inductive Name where
  | free (n : ℕ)
  | bnd (d : ℕ)
deriving DecidableEq

/-- ⭐**A root**: the layer it was added at (counted from the bottom) and its name there. -/
structure Root where
  layer : ℕ
  name : Name
deriving DecidableEq

/-- The steps of an address. -/
inductive Step where
  /-- A product's first component. -/
  | fst
  /-- A product's second component. -/
  | snd
  /-- A necessary object's value `d` layers up. -/
  | box (d : ℕ)
  /-- A possible object's content `d` layers up (present or absent). -/
  | dia (d : ℕ)
deriving DecidableEq

/-- How many layers a step moves the address up (none goes down). -/
def Step.levels : Step → ℕ
  | .fst => 0
  | .snd => 0
  | .box d => d
  | .dia d => d

/-- ⭐**An address**: a root and steps, innermost last. -/
inductive VarSymb where
  | root (r : Root)
  | step (v : VarSymb) (s : Step)
deriving DecidableEq

namespace VarSymb

/-- The root of an address. -/
def rt : VarSymb → Root
  | root r => r
  | step v _ => v.rt

/-- The steps of an address, root first. -/
def path : VarSymb → List Step
  | root _ => []
  | step v s => v.path ++ [s]

/-- ⭐**The layer an address lives at**: its root's, moved by its steps. -/
def layer : VarSymb → ℕ
  | root r => r.layer
  | step v s => v.layer + s.levels

/-- The layer an address steps from, at its last step: for a possible content, its possible
    object's. -/
def base : VarSymb → ℕ
  | root r => r.layer
  | step v _ => v.layer

/-- Extend an address by a path of steps. -/
def ext : VarSymb → List Step → VarSymb
  | v, [] => v
  | v, s :: p => ext (.step v s) p

theorem ext_rt : ∀ (v : VarSymb) (p : List Step), (v.ext p).rt = v.rt
  | _, [] => rfl
  | v, _ :: p => ext_rt (.step v _) p

theorem ext_append : ∀ (v : VarSymb) (p q : List Step), v.ext (p ++ q) = (v.ext p).ext q
  | _, [], _ => rfl
  | v, s :: p, q => ext_append (.step v s) p q

theorem ext_step (v : VarSymb) (p : List Step) (s : Step) :
    v.ext (p ++ [s]) = .step (v.ext p) s := ext_append v p [s]

theorem rt_step (v : VarSymb) (s : Step) : (VarSymb.step v s).rt = v.rt := rfl

theorem layer_step (v : VarSymb) (s : Step) :
    (VarSymb.step v s).layer = v.layer + s.levels := rfl

end VarSymb

/-! ## Typing steps -/

variable [ModalSys]

/-- ⭐**Arrows**: is the world `d` layers up accessible?  The next one always, the same one under T,
    the later ones under 4. -/
def ModalSys.arr (d : ℕ) : Bool := d == 1 || (ModalSys.T && d == 0) || (ModalSys.Four && 2 ≤ d)

theorem ModalSys.arr_one : ModalSys.arr 1 = true := rfl

theorem ModalSys.arr_zero (hT : ModalSys.T = true) : ModalSys.arr 0 = true := by
  unfold ModalSys.arr
  rw [hT]
  rfl

theorem ModalSys.arr_two (h4 : ModalSys.Four = true) {d : ℕ} (hd : 2 ≤ d) :
    ModalSys.arr d = true := by
  unfold ModalSys.arr
  rw [h4, decide_eq_true hd]
  exact Bool.or_true _

theorem ModalSys.arr_iff {d : ℕ} : ModalSys.arr d = true ↔
    d = 1 ∨ (ModalSys.T = true ∧ d = 0) ∨ (ModalSys.Four = true ∧ 2 ≤ d) := by
  simp only [ModalSys.arr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc]

/-- Under 4 arrows compose. -/
theorem ModalSys.arr_add (h4 : ModalSys.Four = true) {a b : ℕ} (ha : ModalSys.arr a = true)
    (hb : ModalSys.arr b = true) : ModalSys.arr (a + b) = true := by
  cases a with
  | zero => rw [Nat.zero_add]; exact hb
  | succ a =>
      cases b with
      | zero => exact ha
      | succ b => exact ModalSys.arr_iff.mpr (Or.inr (Or.inr ⟨h4, by omega⟩))

/-- ⭐**What a step does to a type**: a product's components, and along an arrow a necessary object's
    value and a possible object's content.  Contents are typed at their content type; whether they
    are present is the context's business (witnesses and openings). -/
def VarType.step : VarType → Step → Option VarType
  | .VTypeProd A _, .fst => some A
  | .VTypeProd _ B, .snd => some B
  | .VTypeBox A, .box d => if ModalSys.arr d then some A else none
  | .VTypeDia A, .dia d => if ModalSys.arr d then some A else none
  | _, _ => none

theorem VarType.step_box_one (A : VarType) : (VarType.VTypeBox A).step (.box 1) = some A := rfl

theorem VarType.step_dia_one (A : VarType) : (VarType.VTypeDia A).step (.dia 1) = some A := rfl

/-- ⭐**The steps that type**: components, and a necessary object's value or a possible object's
    content along an arrow. -/
theorem VarType.step_cases {U T : VarType} {s : Step} (h : U.step s = some T) :
    (s = .fst ∧ ∃ B, U = .VTypeProd T B) ∨ (s = .snd ∧ ∃ A, U = .VTypeProd A T) ∨
      (∃ d, s = .box d ∧ ModalSys.arr d = true ∧ U = .VTypeBox T) ∨
      (∃ d, s = .dia d ∧ ModalSys.arr d = true ∧ U = .VTypeDia T) := by
  cases s with
  | fst =>
      cases U <;> simp only [VarType.step, reduceCtorEq] at h
      cases h
      exact Or.inl ⟨rfl, _, rfl⟩
  | snd =>
      cases U <;> simp only [VarType.step, reduceCtorEq] at h
      cases h
      exact Or.inr (Or.inl ⟨rfl, _, rfl⟩)
  | box d =>
      cases U <;> simp only [VarType.step, reduceCtorEq] at h
      split_ifs at h with hd
      cases h
      exact Or.inr (Or.inr (Or.inl ⟨d, rfl, hd, rfl⟩))
  | dia d =>
      cases U <;> simp only [VarType.step, reduceCtorEq] at h
      split_ifs at h with hd
      cases h
      exact Or.inr (Or.inr (Or.inr ⟨d, rfl, hd, rfl⟩))

theorem VarType.step_box {d : ℕ} (hd : ModalSys.arr d = true) (A : VarType) :
    (VarType.VTypeBox A).step (.box d) = some A := if_pos hd

theorem VarType.step_dia {d : ℕ} (hd : ModalSys.arr d = true) (A : VarType) :
    (VarType.VTypeDia A).step (.dia d) = some A := if_pos hd

/-- The system T. -/
def ModalSys.KT : ModalSys := { T := true }

/-- The system K4. -/
def ModalSys.K4 : ModalSys := { Four := true }

/-- The system S4. -/
def ModalSys.S4 : ModalSys := { T := true, Four := true }

/-- S4 with every strong law of T, D and 4. -/
def ModalSys.S4Strong : ModalSys :=
  { T := true, D := true, Four := true, TStrong := true, TStrongW := true, DStrongW := true,
    FourStrong := true, FourStrongW := true }

/-- ⭐**Only arrows up the stack**: B and 5 off.  A temporary scope of completeness
    (`docs/v12-cleanup.md`); B and 5 need marks on layers (spec §5.14). -/
class ModalSys.UpArrows : Prop where
  b_off : ModalSys.B = false
  five_off : ModalSys.Five = false

instance : @ModalSys.UpArrows .K := @ModalSys.UpArrows.mk .K rfl rfl
instance : @ModalSys.UpArrows .KT := @ModalSys.UpArrows.mk .KT rfl rfl
instance : @ModalSys.UpArrows .K4 := @ModalSys.UpArrows.mk .K4 rfl rfl
instance : @ModalSys.UpArrows .S4 := @ModalSys.UpArrows.mk .S4 rfl rfl
instance : @ModalSys.UpArrows .S4Strong := @ModalSys.UpArrows.mk .S4Strong rfl rfl

end V13
