import QML.QML_v13_Symbols

/-!
# QML v13 — contexts: layers, a focus, and the computed lookup

Spec §1.2, §5.3, P1–P2.  A **stack** is a list of layers, bottom first.  A layer stores only what
is new there: its entries (free roots at their types, and witness roots), its bound slots, and the
witnesses opened at it.  Everything else is computed: an address's type is read off the stack by
following its steps from the root (`Stack.ref`), so the items of lower layers' objects need no
declaration.

**Witnesses** (spec §3.5).  A *witness* is an address naming a possible content at its layer:
* a witness root (`Entry.wit X`), or
* `u.dia` for a possible object `u : ◇A` one layer down (and, with the axioms, `u.at`, `u.back`,
  `u.side`).

A witness is a **term** exactly where it is opened (`Layer.opened`, by `◇⁰`); elsewhere it is only
a witness (`Stack.wit`).  So the witness and its content have one address, and opening it changes
the address from "possibly absent" to "present".

A **context** (`Ctx`) is a stack with a focus.  The visible addresses are those of the focus's
layer (`Ctx.ty`, `Ctx.wit`).  The formers' contexts: `□` pushes a fresh layer on the stack
truncated at the focus (`Ctx.push`), `⇑` moves the focus down (`Ctx.down`), a binder adds a slot
(`Ctx.bind`), `◇⁰` opens a witness (`Ctx.openW`).
-/

namespace V13

variable [ModalSys]

/-! ## Layers -/

/-- An entry of a layer: a free root at a type, or a witness root with its content type.  Entries
    are named by position (`Name.free n` is the `n`th). -/
inductive Entry where
  | decl (T : VarType)
  | wit (X : VarType)
deriving DecidableEq

/-- ⭐**A layer**: what is new at it. -/
structure Layer where
  /-- Its entries, oldest first. -/
  entries : List Entry := []
  /-- Its bound slots in scope: binder depth and type. -/
  slots : List (ℕ × VarType) := []
  /-- The witnesses opened at it. -/
  opened : List VarSymb := []
deriving DecidableEq

/-- The empty layer. -/
def Layer.empty : Layer := {}

/-- ⭐**A stack**: its layers, bottom first. -/
abbrev Stack := List Layer

/-- Change the layer at position `i` (no change if there is none). -/
def Stack.modifyAt (f : Layer → Layer) : Stack → ℕ → Stack
  | [], _ => []
  | ℓ :: L, 0 => f ℓ :: L
  | ℓ :: L, i + 1 => ℓ :: Stack.modifyAt f L i

/-- The layer at an integer position, if it exists. -/
def Stack.layerAt (L : Stack) (k : ℤ) : Option Layer :=
  if 0 ≤ k then L[k.toNat]? else none

/-- Is the witness `y` opened at layer `k`? -/
def Stack.isOpened (L : Stack) (k : ℤ) (y : VarSymb) : Bool :=
  match L.layerAt k with
  | some ℓ => decide (y ∈ ℓ.opened)
  | none => false

/-- Steps that read a possible object's **content** (a witness, not yet a value). -/
def Step.isContent : Step → Bool
  | .dia => true
  | .at => true
  | .back => true
  | .side => true
  | _ => false

/-! ## The computed lookup -/

/-- ⭐**The type of an address in a stack**, where it denotes a value: its root's declaration,
    followed step by step (`VarType.step`).  A content step from a possible object gives a value
    only where the witness is opened.  The address's layer must exist. -/
def Stack.ref (L : Stack) : VarSymb → Option VarType
  | .root ⟨j, .free n⟩ =>
      match L[j]? with
      | some ℓ =>
          match ℓ.entries[n]? with
          | some (.decl T) => some T
          | some (.wit X) =>
              if (VarSymb.root ⟨j, .free n⟩) ∈ ℓ.opened then some X else none
          | none => none
      | none => none
  | .root ⟨j, .bnd d⟩ => (L[j]?).bind fun ℓ => ℓ.slots.lookup d
  | .step v s =>
      match Stack.ref L v with
      | none => none
      | some U =>
          if (L.layerAt (v.layer + s.levels)).isSome then
            match U with
            | .VTypeDia _ =>
                if s.isContent then
                  (if L.isOpened (v.layer + s.levels) (.step v s) then U.step s else none)
                else U.step s
            | _ => U.step s
          else none

/-- ⭐**The witnesses of a stack**, with their content types: witness roots, and the content steps
    of possible objects (opened or not). -/
def Stack.wit (L : Stack) : VarSymb → Option VarType
  | .root ⟨j, .free n⟩ =>
      match L[j]? with
      | some ℓ =>
          match ℓ.entries[n]? with
          | some (.wit X) => some X
          | _ => none
      | none => none
  | .root ⟨_, .bnd _⟩ => none
  | .step v s =>
      if s.isContent ∧ (L.layerAt (v.layer + s.levels)).isSome then
        match Stack.ref L v with
        | some (.VTypeDia A) => (VarType.VTypeDia A).step s
        | _ => none
      else none

/-! ## Contexts -/

/-- ⭐**A context**: a stack and a focus (spec P1). -/
structure Ctx where
  layers : Stack
  focus : ℕ

namespace Ctx

/-- The addresses visible at the focus, with their types. -/
def ty (Γ : Ctx) (v : VarSymb) : Option VarType :=
  if v.layer = Γ.focus then Γ.layers.ref v else none

/-- The witnesses at the focus. -/
def wit (Γ : Ctx) (y : VarSymb) : Option VarType :=
  if y.layer = Γ.focus then Γ.layers.wit y else none

/-- ⭐**`□`'s body**: the stack truncated at the focus, with a fresh layer on top. -/
def push (Γ : Ctx) : Ctx := ⟨Γ.layers.take (Γ.focus + 1) ++ [Layer.empty], Γ.focus + 1⟩

/-- ⭐**`⇑`'s body**: the focus one layer down, the stack unchanged. -/
def down (Γ : Ctx) : Ctx := ⟨Γ.layers, Γ.focus - 1⟩

/-- A binder's body: a slot at depth `d` at the focus. -/
def bind (Γ : Ctx) (d : ℕ) (T : VarType) : Ctx :=
  ⟨Γ.layers.modifyAt (fun ℓ => { ℓ with slots := ℓ.slots ++ [(d, T)] }) Γ.focus, Γ.focus⟩

/-- `◇⁰_y`'s body: `y` opened at the focus. -/
def openW (Γ : Ctx) (y : VarSymb) : Ctx :=
  ⟨Γ.layers.modifyAt (fun ℓ => { ℓ with opened := ℓ.opened ++ [y] }) Γ.focus, Γ.focus⟩

/-- A new entry at the focus (a fresh free root or witness root, named by its position). -/
def addEntry (Γ : Ctx) (e : Entry) : Ctx :=
  ⟨Γ.layers.modifyAt (fun ℓ => { ℓ with entries := ℓ.entries ++ [e] }) Γ.focus, Γ.focus⟩

/-- The name the next entry at the focus gets. -/
def nextName (Γ : Ctx) : ℕ :=
  match Γ.layers[Γ.focus]? with
  | some ℓ => ℓ.entries.length
  | none => 0

/-- ⭐**Inclusion**: the same focus, and every value and witness of the stack kept at its type.
    Whole-stack, since a layer's computed addresses read the layers below (and, with B, above). -/
structure Le (Γ Γ' : Ctx) : Prop where
  focus : Γ.focus = Γ'.focus
  ref : ∀ v T, Γ.layers.ref v = some T → Γ'.layers.ref v = some T
  wit : ∀ y X, Γ.layers.wit y = some X → Γ'.layers.wit y = some X

theorem Le.refl (Γ : Ctx) : Γ.Le Γ := ⟨rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem Le.trans {Γ Γ' Γ'' : Ctx} (h : Γ.Le Γ') (h' : Γ'.Le Γ'') : Γ.Le Γ'' :=
  ⟨h.focus.trans h'.focus, fun v T hv => h'.ref v T (h.ref v T hv),
    fun y X hy => h'.wit y X (h.wit y X hy)⟩

theorem Le.ty {Γ Γ' : Ctx} (h : Γ.Le Γ') {v : VarSymb} {T : VarType} (hv : Γ.ty v = some T) :
    Γ'.ty v = some T := by
  unfold Ctx.ty at hv ⊢
  rw [← h.focus]
  split_ifs at hv ⊢
  exact h.ref v T hv

theorem Le.witF {Γ Γ' : Ctx} (h : Γ.Le Γ') {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) :
    Γ'.wit y = some X := by
  unfold Ctx.wit at hy ⊢
  rw [← h.focus]
  split_ifs at hy ⊢
  exact h.wit y X hy

end Ctx

/-- A context with one layer at the focus: a world's language (spec §4.1's root judgments). -/
def Ctx.root (ℓ : Layer) : Ctx := ⟨[ℓ], 0⟩

end V13
