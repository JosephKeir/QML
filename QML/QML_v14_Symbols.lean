import Mathlib.Tactic

/-!
# QML v14 — symbols: modal systems, signatures, positions, addresses, types

V14 (`docs/v14-plan.md`): contexts are a tree and a focus, with no walk.  The formula formers are
`ν` (every successor, the focus staying), `goto` (a move along an arrow) and `◇⁰` (a possible
object's content opened at a held world); `□`, `◇`, `◇_x` are derived.  The types mirror the
operators: `ν.B`, `@t A`, products, and `◇A` (possible objects, what `◇⁰` opens the contents of);
`□A := ν. @▢0 A`.  Presence belongs to formulas: no type mentions an object, and there are no
witness types (`docs/v14-presence-proofs.md` §11).

This file holds what every other file uses.

* **Positions** (`Pos`), as in V13: the branches taken from the root, nearest first.
* **World references** (`WRef`), locally nameless: a free position, or a bound index counting the
  `ν`s between the reference and its binder (the boxed numerals of the paper).  Types are stored in
  the tree, so a `ν` inside a type cannot bind a concrete position: it binds an index.
* **Addresses** (`Addr`): a root and steps.  `fst`/`snd` stay; `app w` applies a `ν`-family at the
  successor `w` (the object stays where it is held); `at w` unwraps `@w A`, and `dia w` reads a
  possible object's content, both landing at `w`.  So where an address lives is syntactic
  (`Addr.pos`).
* **Types** (`Ty`): raw syntax, well formed relative to a tree and a position (later files).
-/

namespace V14

/-! ## Modal systems -/

/-- ⭐**The axioms' arrow operations** (write-up §1), which index the strong laws: an arrow (`edge`,
    K), the loop (`loop`, T), the converse (`conv`, B), some successor (`ser`, D), composition
    (`comp`, 4) and the Euclidean side step (`eucl`, 5).  A strong law of `T`, `B`, `D`, `4` or
    `5` needs that axiom on.  D's pair is existential (`docs/v14-plan.md` §8 item 3): its laws are
    K's at a successor that `¬ν¬` provides, so no pair of the tree or the frame is of kind `ser`. -/
inductive Kind where
  | edge
  | loop
  | conv
  | ser
  | comp
  | eucl
deriving DecidableEq

/-- The two halves of an axiom's map: `box` for necessary objects, `dia` for possible ones.  For
    K, T and B the map is a value (`box`) or a content (`dia`) at the pair's second world; for 4
    and 5 it is the lift of a `□A` or `◇A` object to the second world. -/
inductive Map where
  | box
  | dia
deriving DecidableEq

/-- ⭐**The modal principles in force.**  K has every flag off.  The weak flags close the arrows;
    the strong laws are indexed by axiom and half: `onto m k`, axiom `k`'s `m`-half map is onto
    (`docs/v14-plan.md` §2.4, §7.2m), and `inj m k`, it loses nothing (§7.2j).  Strong D, the
    existence of a possible object, is `onto dia ser` at `𝟙` (§8 item 3). -/
class ModalSys where
  /-- T: a loop at each world. -/
  T : Bool := false
  /-- D: every world has a successor. -/
  D : Bool := false
  /-- B: a converse for each arrow. -/
  B : Bool := false
  /-- 4: composite arrows. -/
  Four : Bool := false
  /-- 5: Euclidean arrows. -/
  Five : Bool := false
  /-- The strong laws: axiom `k`'s `m`-half map is onto. -/
  onto : Map → Kind → Bool := fun _ _ => false
  /-- Injectivity: axiom `k`'s `m`-half map loses nothing (plan §7.2j). -/
  inj : Map → Kind → Bool := fun _ _ => false

/-- The system K. -/
def ModalSys.K : ModalSys := {}

/-! ## Signatures -/

/-- A first-order signature: function and relation symbols with arities. -/
structure Signature where
  FuncSyms : Type
  RelSyms : Type
  funcArity : FuncSyms → ℕ
  relArity : RelSyms → ℕ
  [decEqF : DecidableEq FuncSyms]
  [decEqR : DecidableEq RelSyms]

attribute [instance] Signature.decEqF Signature.decEqR

/-! ## Positions and world references -/

/-- ⭐**A position in the tree**: the branches taken from the root, nearest first. -/
abbrev Pos := List ℕ

/-- ⭐**A world reference**: a free position, or a bound index (`▢i`: the `i`th enclosing `ν`). -/
inductive WRef where
  | free (p : Pos)
  | bnd (i : ℕ)
deriving DecidableEq

namespace WRef

/-- Raise the bound indices from `c` on by one (going under one more `ν`). -/
def shift (c : ℕ) : WRef → WRef
  | free p => free p
  | bnd i => if c ≤ i then bnd (i + 1) else bnd i

/-- ⭐**Open**: the index `k` becomes the position `p`; those above it drop by one. -/
def inst (k : ℕ) (p : Pos) : WRef → WRef
  | free q => free q
  | bnd i => if i = k then free p else if k < i then bnd (i - 1) else bnd i

/-- ⭐**Close**: the position `p` becomes the index `k`; indices from `k` on rise by one. -/
def abst (k : ℕ) (p : Pos) : WRef → WRef
  | free q => if q = p then bnd k else free q
  | bnd i => if k ≤ i then bnd (i + 1) else bnd i

/-- Bound by fewer than `n` binders: closed when `n = 0`. -/
def Lc (n : ℕ) : WRef → Prop
  | free _ => True
  | bnd i => i < n

end WRef

/-! ## Names and roots -/

/-- A name within a layer: a free root, positional in the layer's entries, or a bound slot at
    binder depth `d`. -/
inductive Name where
  | free (n : ℕ)
  | bnd (d : ℕ)
deriving DecidableEq

/-- ⭐**A root**: where it was declared, and its name there.  Variables are declared only at
    positions of the context, never at a bound world, so a root's position is free. -/
structure Root where
  pos : Pos
  name : Name
deriving DecidableEq

/-! ## Addresses -/

/-- The steps of an address. -/
inductive Step where
  /-- A product's first component. -/
  | fst
  /-- A product's second component. -/
  | snd
  /-- A `ν`-family applied at the successor `w`; the object stays where the family is held. -/
  | app (w : WRef)
  /-- An object of `@w A`, read at `w`. -/
  | at (w : WRef)
  /-- A possible object's content at `w` (a value where it is opened). -/
  | dia (w : WRef)
deriving DecidableEq

/-- ⭐**An address**: a root and steps, innermost last. -/
inductive Addr where
  | root (r : Root)
  | step (v : Addr) (s : Step)
deriving DecidableEq

/-- Where a step from `w` leads. -/
def Step.to (w : WRef) : Step → WRef
  | .fst => w
  | .snd => w
  | .app _ => w
  | .at u => u
  | .dia u => u

namespace Step

/-- A step, under one more binder. -/
def shift (c : ℕ) : Step → Step
  | .app w => .app (w.shift c)
  | .at w => .at (w.shift c)
  | .dia w => .dia (w.shift c)
  | s => s

/-- A step, opened. -/
def inst (k : ℕ) (p : Pos) : Step → Step
  | .app w => .app (w.inst k p)
  | .at w => .at (w.inst k p)
  | .dia w => .dia (w.inst k p)
  | s => s

/-- A step, closed. -/
def abst (k : ℕ) (p : Pos) : Step → Step
  | .app w => .app (w.abst k p)
  | .at w => .at (w.abst k p)
  | .dia w => .dia (w.abst k p)
  | s => s

end Step

namespace Addr

/-- The root of an address. -/
def rt : Addr → Root
  | root r => r
  | step v _ => v.rt

/-- ⭐**Where an address lives.** -/
def pos : Addr → WRef
  | root r => .free r.pos
  | step v s => s.to v.pos

/-- An address, under one more binder. -/
def shift (c : ℕ) : Addr → Addr
  | root r => root r
  | step v s => step (v.shift c) (s.shift c)

/-- An address, opened. -/
def inst (k : ℕ) (p : Pos) : Addr → Addr
  | root r => root r
  | step v s => step (v.inst k p) (s.inst k p)

/-- An address, closed. -/
def abst (k : ℕ) (p : Pos) : Addr → Addr
  | root r => root r
  | step v s => step (v.abst k p) (s.abst k p)

end Addr

/-! ## Types -/

/-- ⭐**The types**, raw.  Each primitive operator, and pairing, has its type former:
    `∧`/`×`, `⊤`/`𝟙`, `ν`/`ν.B` (`B` under one more bound world), `goto`/`@w A`, `◇⁰`/`◇A`
    (the possible objects whose contents `◇⁰` opens).  Like `ν.B`, `◇A` binds a world: its
    content type is read at the extent world (`▢0`), so it may say what holds there (`@▢0` with
    T).  No type mentions an object: presence belongs to formulas. -/
inductive Ty where
  | base
  | unit
  | prod (A B : Ty)
  | nu (B : Ty)
  | at (w : WRef) (A : Ty)
  | dia (A : Ty)
deriving DecidableEq

namespace Ty

/-- A type, under one more binder. -/
def shift (c : ℕ) : Ty → Ty
  | base => base
  | unit => unit
  | prod A B => prod (A.shift c) (B.shift c)
  | nu B => nu (B.shift (c + 1))
  | .at w A => .at (w.shift c) (A.shift c)
  | dia A => dia (A.shift (c + 1))

/-- ⭐**Open** a type: the index `k` becomes the position `p`. -/
def inst (k : ℕ) (p : Pos) : Ty → Ty
  | base => base
  | unit => unit
  | prod A B => prod (A.inst k p) (B.inst k p)
  | nu B => nu (B.inst (k + 1) p)
  | .at w A => .at (w.inst k p) (A.inst k p)
  | dia A => dia (A.inst (k + 1) p)

/-- ⭐**Close** a type: the position `p` becomes the index `k`. -/
def abst (k : ℕ) (p : Pos) : Ty → Ty
  | base => base
  | unit => unit
  | prod A B => prod (A.abst k p) (B.abst k p)
  | nu B => nu (B.abst (k + 1) p)
  | .at w A => .at (w.abst k p) (A.abst k p)
  | dia A => dia (A.abst (k + 1) p)

/-- ⭐**Necessary objects**: `□A := ν. @▢0 A`, with `A` read under the new binder. -/
def box (A : Ty) : Ty := nu (.at (.bnd 0) (A.shift 0))

end Ty

end V14
