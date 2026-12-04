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
* **Positions** (spec §5.17): a context has a tree of layers.  A layer has no name: it is where it
  is, the branches taken from the root (`Pos`, nearest first).  `□`, in a formula or in a proof,
  opens a branch numbered by how many the context has opened already.
* **Names**: a root records the position it was added at, and a name within that layer: `free n`
  (positional in the layer's list of entries) or `bnd d` (a bound slot, locally nameless, `d` the
  binder depth).
* **Addresses** (`VarSymb`): a root and steps.  `fst` and `snd` stay at the layer.  `box l` reads a
  necessary object, and `dia l` a possible one, at the position `l`: one move away, where the axioms
  allow it (`Tree.Arrow`, in `QML_v13_Tree`).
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
  /-- Strong 5: along an arrow `w → v`, every necessary object at `w` is the side item of one at
      `v` (`necSide` is onto: extension, spec D19). -/
  FiveStrong : Bool := false
  /-- Strong 5, witnessed: the same for possible objects (`posSide` is onto). -/
  FiveStrongW : Bool := false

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

/-! ## Positions, names and addresses -/

/-- ⭐**A position in the tree**: the branches taken from the root, the nearest first.  A branch is
    numbered by how many branches the context had opened before it, so its number is always new. -/
abbrev Pos := List ℕ

/-- A name within a layer: a free root, positional in the layer's entries, or a bound slot at
    binder depth `d`. -/
inductive Name where
  | free (n : ℕ)
  | bnd (d : ℕ)
deriving DecidableEq

/-- ⭐**A root**: where it was added, and its name there. -/
structure Root where
  pos : Pos
  name : Name
deriving DecidableEq

/-- The steps of an address. -/
inductive Step where
  /-- A product's first component. -/
  | fst
  /-- A product's second component. -/
  | snd
  /-- A necessary object's value at another position. -/
  | box (l : Pos)
  /-- A possible object's content at another position (present or absent). -/
  | dia (l : Pos)
deriving DecidableEq

/-- Where a step from `p` leads. -/
def Step.to (p : Pos) : Step → Pos
  | .fst => p
  | .snd => p
  | .box l => l
  | .dia l => l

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

/-- ⭐**Where an address lives.** -/
def pos : VarSymb → Pos
  | root r => r.pos
  | step v s => s.to v.pos

/-- Where an address steps from, at its last step: for a possible content, where its possible object
    is held. -/
def base : VarSymb → Pos
  | root r => r.pos
  | step v _ => v.pos

/-- Every position an address passes through. -/
def All (P : Pos → Prop) : VarSymb → Prop
  | root r => P r.pos
  | step v s => v.All P ∧ P (s.to v.pos)

theorem All.pos {P : Pos → Prop} : ∀ {v : VarSymb}, v.All P → P v.pos
  | root _, h => h
  | step _ _, h => h.2

theorem All.imp {P Q : Pos → Prop} (f : ∀ p, P p → Q p) : ∀ {v : VarSymb}, v.All P → v.All Q
  | root _, h => f _ h
  | step _ _, h => ⟨h.1.imp f, f _ h.2⟩

end VarSymb

/-! ## Systems -/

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

end V13
