import Mathlib.Tactic

/-!
# QML v13 — symbols: modal systems, signatures, types, names, addresses, annotations

V13 is the stacked core (`docs/stacked-core-spec.md`): the extended language, with possible
objects (`◇⁰`) and `⇑` in every system, and a stacked natural deduction as its calculus.  This
file holds what every other file uses.

* `ModalSys`: the axioms in force, every flag off being K.  The `Opt` flag of v12m is gone:
  possible objects are always there (spec D6).
* `Signature`, `VarType`, `Ann`: as in v12m.
* **Names** (spec §1.3, §5.2): a root records the **layer** it was added at, counted from the
  bottom, and a name within it: `free n` (positional in the layer's list of entries) or `bnd d`
  (a bound slot, locally nameless, `d` the binder depth).
* **Addresses** (`VarSymb`): a root and steps.  Projections (`fst`, `snd`, and under T `here`, `at`)
  stay at the layer; `box` and `dia` (and `keep` under 4) go up one layer, `back` (under B) down
  one, `side` (under 5) up two.  An address's layer is its root's plus its steps' (`VarSymb.layer`).
  Every step exists from the start; the flags gate which ones type (`VarType.step`).
-/

namespace V13

/-! ## Modal systems -/

/-- ⭐**The modal principles in force.**  K has every flag off (`ModalSys.K`).  The weak flags add
    a kind of arrow; the strong ones say that the item map along it is onto, for necessary objects
    (`…Strong`) or possible ones (`…StrongW`) (spec D12). -/
class ModalSys where
  /-- T: a reflexive arrow at each world (`here`, `at`). -/
  T : Bool := false
  /-- D: every world has a successor. -/
  D : Bool := false
  /-- B: a way back for each arrow (`back`). -/
  B : Bool := false
  /-- 4: composite arrows (`keep`). -/
  Four : Bool := false
  /-- 5: side arrows between successors of one world (`side`). -/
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

/-- `◇`-free types: annotations at them are unique (`Ann.eq_of_diaFree`). -/
def VarType.diaFree : VarType → Bool
  | .Var => true
  | .VTypeOne => true
  | .VTypeProd A B => A.diaFree && B.diaFree
  | .VTypeBox A => A.diaFree
  | .VTypeDia _ => false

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

/-- The steps of an address.  Every step exists from the start; `VarType.step` gates the ones an
    axiom adds. -/
inductive Step where
  /-- A product's first component. -/
  | fst
  /-- A product's second component. -/
  | snd
  /-- A necessary object's value one layer up. -/
  | box
  /-- A possible object's content one layer up (present or absent). -/
  | dia
  /-- T: a necessary object's value here, along the reflexive arrow. -/
  | here
  /-- T: a possible object's content here, along the reflexive arrow (present or absent). -/
  | at
  /-- 4: a necessary or possible object kept one layer up (restricted along the arrow). -/
  | keep
  /-- B: a necessary object's value one layer down, along the way back; a possible object's
      content there. -/
  | back
  /-- 5: a lower object read at a side layer, two layers up, along the side arrow. -/
  | side
deriving DecidableEq

/-- How many layers a step moves the address up (negative: down). -/
def Step.levels : Step → ℤ
  | .fst => 0
  | .snd => 0
  | .box => 1
  | .dia => 1
  | .here => 0
  | .at => 0
  | .keep => 1
  | .back => -1
  | .side => 2

/-- Projections: steps that stay at the layer and are read off the parent's type, with no
    declaration of their own. -/
def Step.isProj : Step → Bool
  | .fst => true
  | .snd => true
  | .here => true
  | _ => false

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
def layer : VarSymb → ℤ
  | root r => r.layer
  | step v s => v.layer + s.levels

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

/-- ⭐**What a step does to a type**, gated by the axioms (spec §5.2): projections, a necessary
    object's value (`box`, and under T `here`, under B `back`, under 5 `side`), a possible
    object's content (`dia`, and under T `at`, under B `back`, under 5 `side`), and under 4 an
    object kept (`keep`).  Possible contents are typed at their content type; whether they are
    present is the context's business (witnesses and openings). -/
def VarType.step : VarType → Step → Option VarType
  | .VTypeProd A _, .fst => some A
  | .VTypeProd _ B, .snd => some B
  | .VTypeBox A, .box => some A
  | .VTypeDia A, .dia => some A
  | .VTypeBox A, .here => if ModalSys.T then some A else none
  | .VTypeDia A, .at => if ModalSys.T then some A else none
  | .VTypeBox A, .keep => if ModalSys.Four then some (.VTypeBox A) else none
  | .VTypeDia A, .keep => if ModalSys.Four then some (.VTypeDia A) else none
  | .VTypeBox A, .back => if ModalSys.B then some A else none
  | .VTypeDia A, .back => if ModalSys.B then some A else none
  | .VTypeBox A, .side => if ModalSys.Five then some A else none
  | .VTypeDia A, .side => if ModalSys.Five then some A else none
  | _, _ => none

/-! ## Annotations -/

/-- ⭐**Annotations**: which witness each possible-object component of a term is built from (as in
    v12m: substitution moves them, and `≡` compares terms over possibly different witnesses). -/
inductive Ann : VarType → Type where
  | var : Ann .Var
  | one : Ann .VTypeOne
  | prod {A B : VarType} (a : Ann A) (b : Ann B) : Ann (.VTypeProd A B)
  | box {A : VarType} (a : Ann A) : Ann (.VTypeBox A)
  | dia {A : VarType} (i : VarSymb) (a : Ann A) : Ann (.VTypeDia A)
deriving DecidableEq

omit [ModalSys] in
/-- At a `◇`-free type the annotation is unique. -/
theorem Ann.eq_of_diaFree : {T : VarType} → T.diaFree = true → ∀ a a' : Ann T, a = a'
  | .Var, _, .var, .var => rfl
  | .VTypeOne, _, .one, .one => rfl
  | .VTypeProd _ _, h, .prod a b, .prod a' b' => by
      simp only [VarType.diaFree, Bool.and_eq_true] at h
      rw [Ann.eq_of_diaFree h.1 a a', Ann.eq_of_diaFree h.2 b b']
  | .VTypeBox A, h, .box a, .box a' => congrArg Ann.box (Ann.eq_of_diaFree (T := A) h a a')
  | .VTypeDia _, h, _, _ => absurd h (by simp [VarType.diaFree])

end V13
