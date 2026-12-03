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

set_option linter.unusedSectionVars false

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

/-- The layer at a position, if it exists. -/
def Stack.layerAt (L : Stack) (k : ℕ) : Option Layer :=
  L[k]?

/-- Is the witness `y` opened at layer `k`? -/
def Stack.isOpened (L : Stack) (k : ℕ) (y : VarSymb) : Bool :=
  match L.layerAt k with
  | some ℓ => decide (y ∈ ℓ.opened)
  | none => false

/-- Steps that read a possible object's **content** (a witness, not yet a value). -/
def Step.isContent : Step → Bool
  | .dia _ => true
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

/-! ## Inclusion of layers and stacks -/

/-- ⭐**A layer included in another**: entries extended at the end (names keep their positions),
    slots and openings kept. -/
structure Layer.Le (ℓ ℓ' : Layer) : Prop where
  entries : ℓ.entries <+: ℓ'.entries
  slots : ∀ d T, ℓ.slots.lookup d = some T → ℓ'.slots.lookup d = some T
  opened : ∀ y, y ∈ ℓ.opened → y ∈ ℓ'.opened

theorem Layer.Le.refl (ℓ : Layer) : ℓ.Le ℓ :=
  ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => h⟩

theorem Layer.Le.trans {ℓ ℓ' ℓ'' : Layer} (h : ℓ.Le ℓ') (h' : ℓ'.Le ℓ'') : ℓ.Le ℓ'' :=
  ⟨h.entries.trans h'.entries, fun d T hd => h'.slots d T (h.slots d T hd),
    fun y hy => h'.opened y (h.opened y hy)⟩

/-- ⭐**A stack included in another**: layer by layer, with possibly more layers on top. -/
structure Stack.Le (L L' : Stack) : Prop where
  length : L.length ≤ L'.length
  layer : ∀ (i : ℕ) (hi : i < L.length), Layer.Le (L[i]'hi) (L'[i]'(lt_of_lt_of_le hi length))

theorem Stack.Le.refl (L : Stack) : L.Le L := ⟨le_rfl, fun _ _ => Layer.Le.refl _⟩

theorem Stack.Le.trans {L L' L'' : Stack} (h : L.Le L') (h' : L'.Le L'') : L.Le L'' :=
  ⟨h.length.trans h'.length, fun i hi =>
    (h.layer i hi).trans (h'.layer i (lt_of_lt_of_le hi h.length))⟩

theorem Stack.Le.getElem? {L L' : Stack} (h : L.Le L') {i : ℕ} {ℓ : Layer} (hi : L[i]? = some ℓ) :
    ∃ ℓ', L'[i]? = some ℓ' ∧ ℓ.Le ℓ' := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  exact ⟨_, List.getElem?_eq_getElem (lt_of_lt_of_le hlt h.length), h.layer i hlt⟩

theorem Stack.Le.layerAt {L L' : Stack} (h : L.Le L') {k : ℕ} (hk : (L.layerAt k).isSome) :
    (L'.layerAt k).isSome := by
  unfold Stack.layerAt at hk ⊢
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨ℓ', hℓ', -⟩ := h.getElem? hℓ
  rw [hℓ']
  rfl

theorem Stack.Le.isOpened {L L' : Stack} (h : L.Le L') {k : ℕ} {y : VarSymb}
    (hy : L.isOpened k y = true) : L'.isOpened k y = true := by
  unfold Stack.isOpened Stack.layerAt at hy ⊢
  cases hℓ : L[k]? with
  | none => rw [hℓ] at hy; cases hy
  | some ℓ =>
      rw [hℓ] at hy
      obtain ⟨ℓ', hℓ', hle⟩ := h.getElem? hℓ
      rw [hℓ']
      exact decide_eq_true (hle.opened y (of_decide_eq_true hy))

theorem lookup_mono {l l' : List (ℕ × VarType)}
    (h : ∀ d T, l.lookup d = some T → l'.lookup d = some T) {d : ℕ} {T : VarType}
    (hd : l.lookup d = some T) : l'.lookup d = some T := h d T hd

/-- ⭐**The lookup is monotone** in the stack. -/
theorem Stack.Le.ref {L L' : Stack} (h : L.Le L') :
    ∀ (v : VarSymb) {T : VarType}, L.ref v = some T → L'.ref v = some T
  | .root ⟨j, .free n⟩, T, hv => by
      unfold Stack.ref at hv ⊢
      cases hℓ : L[j]? with
      | none => rw [hℓ] at hv; cases hv
      | some ℓ =>
          rw [hℓ] at hv
          obtain ⟨ℓ', hℓ', hle⟩ := h.getElem? hℓ
          rw [hℓ']
          dsimp only at hv ⊢
          cases he : ℓ.entries[n]? with
          | none => rw [he] at hv; cases hv
          | some e =>
              rw [he] at hv
              obtain ⟨t, ht⟩ := hle.entries
              have hlt : n < ℓ.entries.length := (List.getElem?_eq_some_iff.mp he).1
              have he' : ℓ'.entries[n]? = some e := by
                rw [← ht, List.getElem?_append_left hlt, he]
              rw [he']
              cases e with
              | decl T' => exact hv
              | wit X =>
                  dsimp only at hv ⊢
                  split_ifs at hv with hm
                  rw [if_pos (hle.opened _ hm)]
                  exact hv
  | .root ⟨j, .bnd d⟩, T, hv => by
      unfold Stack.ref at hv ⊢
      cases hℓ : L[j]? with
      | none => rw [hℓ] at hv; cases hv
      | some ℓ =>
          rw [hℓ] at hv
          obtain ⟨ℓ', hℓ', hle⟩ := h.getElem? hℓ
          rw [hℓ']
          exact hle.slots d T hv
  | .step v s, T, hv => by
      unfold Stack.ref at hv ⊢
      cases hU : L.ref v with
      | none => rw [hU] at hv; cases hv
      | some U =>
          rw [hU] at hv
          rw [h.ref v hU]
          dsimp only at hv ⊢
          by_cases hk : (L.layerAt (v.layer + s.levels)).isSome = true
          · rw [if_pos hk] at hv
            rw [if_pos (h.layerAt hk)]
            cases U with
            | VTypeDia A =>
                dsimp only at hv ⊢
                by_cases hc : s.isContent = true
                · rw [if_pos hc] at hv ⊢
                  by_cases ho : L.isOpened (v.layer + s.levels) (v.step s) = true
                  · rw [if_pos ho] at hv
                    rw [if_pos (h.isOpened ho)]
                    exact hv
                  · rw [if_neg ho] at hv
                    cases hv
                · rw [if_neg hc] at hv ⊢
                  exact hv
            | _ => exact hv
          · rw [if_neg hk] at hv
            cases hv

/-- ⭐**Witnesses are monotone** in the stack. -/
theorem Stack.Le.wit {L L' : Stack} (h : L.Le L') :
    ∀ (y : VarSymb) {X : VarType}, L.wit y = some X → L'.wit y = some X
  | .root ⟨j, .free n⟩, X, hy => by
      simp only [Stack.wit] at hy ⊢
      cases hℓ : L[j]? with
      | none => rw [hℓ] at hy; cases hy
      | some ℓ =>
          rw [hℓ] at hy
          obtain ⟨ℓ', hℓ', hle⟩ := h.getElem? hℓ
          rw [hℓ']
          dsimp only at hy ⊢
          cases he : ℓ.entries[n]? with
          | none => rw [he] at hy; cases hy
          | some e =>
              rw [he] at hy
              obtain ⟨t, ht⟩ := hle.entries
              have hlt : n < ℓ.entries.length := (List.getElem?_eq_some_iff.mp he).1
              have he' : ℓ'.entries[n]? = some e := by
                rw [← ht, List.getElem?_append_left hlt, he]
              rw [he']
              exact hy
  | .root ⟨_, .bnd _⟩, _, hy => by
      simp only [Stack.wit] at hy
      cases hy
  | .step v s, X, hy => by
      simp only [Stack.wit] at hy ⊢
      by_cases hc : s.isContent = true ∧ (L.layerAt (v.layer + s.levels)).isSome = true
      · rw [if_pos hc] at hy
        rw [if_pos ⟨hc.1, h.layerAt hc.2⟩]
        cases hU : L.ref v with
        | none => rw [hU] at hy; cases hy
        | some U =>
            rw [hU] at hy
            rw [h.ref v hU]
            exact hy
      · rw [if_neg hc] at hy
        cases hy

/-! ## Changing one layer -/

theorem Stack.length_modifyAt (f : Layer → Layer) :
    ∀ (L : Stack) (i : ℕ), (Stack.modifyAt f L i).length = L.length
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: L, i + 1 => congrArg (· + 1) (Stack.length_modifyAt f L i)

theorem Stack.getElem?_modifyAt (f : Layer → Layer) :
    ∀ (L : Stack) (i j : ℕ), (Stack.modifyAt f L i)[j]? = if j = i then L[j]?.map f else L[j]?
  | [], _, _ => by simp [Stack.modifyAt]
  | _ :: _, 0, 0 => rfl
  | _ :: _, 0, _ + 1 => rfl
  | _ :: _, _ + 1, 0 => rfl
  | _ :: L, i + 1, j + 1 => by
      change (Stack.modifyAt f L i)[j]? = _
      rw [Stack.getElem?_modifyAt f L i j]
      simp only [Nat.add_right_cancel_iff]
      rfl

/-- A stack inclusion from its entries. -/
theorem Stack.Le.of_getElem? {L L' : Stack} (hlen : L.length ≤ L'.length)
    (h : ∀ (i : ℕ) (ℓ : Layer), L[i]? = some ℓ → ∃ ℓ' : Layer, L'[i]? = some ℓ' ∧ ℓ.Le ℓ') :
    L.Le L' := by
  refine ⟨hlen, fun i hi => ?_⟩
  obtain ⟨ℓ', hℓ', hle⟩ := h i (L[i]'hi) (List.getElem?_eq_getElem hi)
  rw [List.getElem?_eq_getElem (lt_of_lt_of_le hi hlen)] at hℓ'
  cases hℓ'
  exact hle

/-- Changing one layer monotonically keeps an inclusion. -/
theorem Stack.Le.modifyAt {L L' : Stack} (h : L.Le L') {f : Layer → Layer}
    (hf : ∀ ℓ ℓ' : Layer, ℓ.Le ℓ' → (f ℓ).Le (f ℓ')) (i : ℕ) :
    (Stack.modifyAt f L i).Le (Stack.modifyAt f L' i) := by
  refine Stack.Le.of_getElem?
    (by rw [Stack.length_modifyAt, Stack.length_modifyAt]; exact h.length) fun j ℓ hj => ?_
  rw [Stack.getElem?_modifyAt] at hj ⊢
  cases hℓ : L[j]? with
  | none => rw [hℓ] at hj; split_ifs at hj; cases hj
  | some ℓ₀ =>
      obtain ⟨ℓ₁, hℓ₁, hle⟩ := h.getElem? hℓ
      rw [hℓ] at hj
      rw [hℓ₁]
      split_ifs at hj ⊢
      · cases hj
        exact ⟨_, rfl, hf _ _ hle⟩
      · cases hj
        exact ⟨_, rfl, hle⟩

/-- A stack is included in itself with one layer grown. -/
theorem Stack.le_modifyAt {f : Layer → Layer} (hf : ∀ ℓ : Layer, ℓ.Le (f ℓ)) (L : Stack)
    (i : ℕ) :
    L.Le (Stack.modifyAt f L i) := by
  refine Stack.Le.of_getElem? (by rw [Stack.length_modifyAt]) fun j ℓ hj => ?_
  rw [Stack.getElem?_modifyAt, hj]
  split_ifs
  · exact ⟨_, rfl, hf ℓ⟩
  · exact ⟨_, rfl, Layer.Le.refl ℓ⟩

/-! ## Contexts -/

/-- ⭐**A context**: a stack and a focus within it (spec P1). -/
structure Ctx where
  layers : Stack
  focus : ℕ
  wf : focus < layers.length

namespace Ctx

/-- The addresses visible at the focus, with their types. -/
def ty (Γ : Ctx) (v : VarSymb) : Option VarType :=
  if v.layer = Γ.focus then Γ.layers.ref v else none

/-- The witnesses at the focus. -/
def wit (Γ : Ctx) (y : VarSymb) : Option VarType :=
  if y.layer = Γ.focus then Γ.layers.wit y else none

theorem length_push_aux (Γ : Ctx) :
    (Γ.layers.take (Γ.focus + 1) ++ [Layer.empty]).length = Γ.focus + 2 := by
  have := Γ.wf
  simp only [List.length_append, List.length_take, List.length_singleton]
  omega

/-- ⭐**`□`'s body**: the stack truncated at the focus, with a fresh layer on top. -/
def push (Γ : Ctx) : Ctx :=
  ⟨Γ.layers.take (Γ.focus + 1) ++ [Layer.empty], Γ.focus + 1, by rw [length_push_aux]; omega⟩

/-- ⭐**`⇑`'s body**: the focus one layer down, the stack unchanged. -/
def down (Γ : Ctx) : Ctx := ⟨Γ.layers, Γ.focus - 1, by have := Γ.wf; omega⟩

/-- Change the focus's layer. -/
def modifyFocus (Γ : Ctx) (f : Layer → Layer) : Ctx :=
  ⟨Stack.modifyAt f Γ.layers Γ.focus, Γ.focus, by rw [Stack.length_modifyAt]; exact Γ.wf⟩

/-- A binder's body: a slot at depth `d` at the focus, newest first (it shadows). -/
def bind (Γ : Ctx) (d : ℕ) (T : VarType) : Ctx :=
  Γ.modifyFocus fun ℓ => { ℓ with slots := (d, T) :: ℓ.slots }

/-- `◇⁰_y`'s body: `y` opened at the focus. -/
def openW (Γ : Ctx) (y : VarSymb) : Ctx :=
  Γ.modifyFocus fun ℓ => { ℓ with opened := ℓ.opened ++ [y] }

/-- A new entry at the focus (a fresh free root or witness root, named by its position). -/
def addEntry (Γ : Ctx) (e : Entry) : Ctx :=
  Γ.modifyFocus fun ℓ => { ℓ with entries := ℓ.entries ++ [e] }

/-- The name the next entry at the focus gets. -/
def nextName (Γ : Ctx) : ℕ := (Γ.layers[Γ.focus]'Γ.wf).entries.length

/-- ⭐**Inclusion**: the same focus, and the stacks included layer by layer. -/
structure Le (Γ Γ' : Ctx) : Prop where
  focus : Γ.focus = Γ'.focus
  layers : Γ.layers.Le Γ'.layers

theorem Le.refl (Γ : Ctx) : Γ.Le Γ := ⟨rfl, Stack.Le.refl _⟩

theorem Le.trans {Γ Γ' Γ'' : Ctx} (h : Γ.Le Γ') (h' : Γ'.Le Γ'') : Γ.Le Γ'' :=
  ⟨h.focus.trans h'.focus, h.layers.trans h'.layers⟩

theorem Le.ty {Γ Γ' : Ctx} (h : Γ.Le Γ') {v : VarSymb} {T : VarType} (hv : Γ.ty v = some T) :
    Γ'.ty v = some T := by
  unfold Ctx.ty at hv ⊢
  rw [← h.focus]
  split_ifs at hv ⊢
  exact h.layers.ref v hv

theorem Le.witF {Γ Γ' : Ctx} (h : Γ.Le Γ') {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) :
    Γ'.wit y = some X := by
  unfold Ctx.wit at hy ⊢
  rw [← h.focus]
  split_ifs at hy ⊢
  exact h.layers.wit y hy

/-- ⭐**Inclusion passes into `□`.** -/
theorem Le.push {Γ Γ' : Ctx} (h : Γ.Le Γ') : Γ.push.Le Γ'.push := by
  have hf := h.focus
  have h1 := Γ.wf
  have h2 := h.layers.length
  refine ⟨by simp only [Ctx.push, hf], Stack.Le.of_getElem? ?_ fun i ℓ hi => ?_⟩
  · change (Γ.layers.take (Γ.focus + 1) ++ [Layer.empty]).length ≤
      (Γ'.layers.take (Γ'.focus + 1) ++ [Layer.empty]).length
    rw [length_push_aux, length_push_aux, hf]
  · change (Γ.layers.take (Γ.focus + 1) ++ [Layer.empty])[i]? = some ℓ at hi
    change ∃ ℓ', (Γ'.layers.take (Γ'.focus + 1) ++ [Layer.empty])[i]? = some ℓ' ∧ ℓ.Le ℓ'
    rw [← hf]
    by_cases hlt : i < Γ.focus + 1
    · have hl1 : i < (Γ.layers.take (Γ.focus + 1)).length := by
        rw [List.length_take]; omega
      have hl2 : i < (Γ'.layers.take (Γ.focus + 1)).length := by
        rw [List.length_take]; omega
      rw [List.getElem?_append_left hl1, List.getElem?_take_of_lt hlt] at hi
      rw [List.getElem?_append_left hl2, List.getElem?_take_of_lt hlt]
      exact h.layers.getElem? hi
    · have hl1 : (Γ.layers.take (Γ.focus + 1)).length = Γ.focus + 1 := by
        rw [List.length_take]; omega
      have hl2 : (Γ'.layers.take (Γ.focus + 1)).length = Γ.focus + 1 := by
        rw [List.length_take]; omega
      rw [List.getElem?_append_right (by omega), hl1] at hi
      rw [List.getElem?_append_right (by omega), hl2, hi]
      exact ⟨ℓ, rfl, Layer.Le.refl ℓ⟩

/-- ⭐**The content, one layer up, of a possible object held here** (of the focus or below): what a
    possible object may be built on (spec D18). -/
def Poss (Γ : Ctx) (y : VarSymb) (X : VarType) : Prop := Γ.push.wit y = some X ∧ y.base ≤ Γ.focus

theorem Le.poss {Γ Γ' : Ctx} (h : Γ.Le Γ') {y : VarSymb} {X : VarType} (hy : Γ.Poss y X) :
    Γ'.Poss y X := ⟨h.push.witF hy.1, h.focus ▸ hy.2⟩

/-- Inclusion passes into `⇑`. -/
theorem Le.down {Γ Γ' : Ctx} (h : Γ.Le Γ') : Γ.down.Le Γ'.down :=
  ⟨by simp only [Ctx.down, h.focus], h.layers⟩

/-- Inclusion passes into a change of the focus's layer, when the change is monotone. -/
theorem Le.modifyFocus {Γ Γ' : Ctx} (h : Γ.Le Γ') {f : Layer → Layer}
    (hf : ∀ ℓ ℓ' : Layer, ℓ.Le ℓ' → (f ℓ).Le (f ℓ')) :
    (Γ.modifyFocus f).Le (Γ'.modifyFocus f) := by
  refine ⟨h.focus, ?_⟩
  change (Stack.modifyAt f Γ.layers Γ.focus).Le (Stack.modifyAt f Γ'.layers Γ'.focus)
  rw [← h.focus]
  exact h.layers.modifyAt hf _

/-- Inclusion passes under a binder. -/
theorem Le.bind {Γ Γ' : Ctx} (h : Γ.Le Γ') (d : ℕ) (T : VarType) :
    (Γ.bind d T).Le (Γ'.bind d T) :=
  h.modifyFocus fun _ _ hle => ⟨hle.entries, fun d' T' hd => by
    simp only [List.lookup_cons] at hd ⊢
    split at hd
    · exact hd
    · exact hle.slots d' T' hd, hle.opened⟩

/-- Inclusion passes into `◇⁰`. -/
theorem Le.openW {Γ Γ' : Ctx} (h : Γ.Le Γ') (y : VarSymb) : (Γ.openW y).Le (Γ'.openW y) :=
  h.modifyFocus fun _ _ hle => ⟨hle.entries, hle.slots, fun z hz => by
    simp only [List.mem_append, List.mem_singleton] at hz ⊢
    exact hz.imp_left (hle.opened z)⟩

/-- A context is included in itself with a new entry at the focus. -/
theorem le_addEntry (Γ : Ctx) (e : Entry) : Γ.Le (Γ.addEntry e) :=
  ⟨rfl, Stack.le_modifyAt (f := fun ℓ => { ℓ with entries := ℓ.entries ++ [e] })
    (fun _ => ⟨List.prefix_append _ _, fun _ _ h => h, fun _ h => h⟩) _ _⟩

end Ctx

/-! ## Stack facts for substitution

Truncation (`take`), one-layer edits (`openAt`, `bindAt`), the declared roots (`Stack.decl`) and
the binder-depth invariant (`BndBelow`). -/

theorem Layer.empty_le (ℓ : Layer) : Layer.empty.Le ℓ :=
  ⟨List.nil_prefix, fun _ _ h => by simp [Layer.empty] at h, fun _ h => by simp [Layer.empty] at h⟩

theorem Stack.Le.of_prefix {L L' : Stack} (h : L <+: L') : L.Le L' := by
  obtain ⟨t, rfl⟩ := h
  refine Stack.Le.of_getElem? (by rw [List.length_append]; omega) fun i ℓ hi =>
    ⟨ℓ, ?_, Layer.Le.refl ℓ⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1, hi]

theorem Stack.take_le (L : Stack) (k : ℕ) : Stack.Le (L.take k) L :=
  Stack.Le.of_prefix (List.take_prefix k L)

theorem Stack.take_le_take (L : Stack) {a b : ℕ} (h : a ≤ b) :
    Stack.Le (L.take a) (L.take b) := by
  have e : L.take a = (L.take b).take a := by rw [List.take_take, Nat.min_eq_left h]
  rw [e]
  exact Stack.take_le _ _

theorem Stack.Le.take {L L' : Stack} (h : L.Le L') (k : ℕ) : Stack.Le (L.take k) (L'.take k) := by
  refine Stack.Le.of_getElem? ?_ fun i ℓ hi => ?_
  · simp only [List.length_take]; have := h.length; omega
  · have hik : i < k := by
      have := (List.getElem?_eq_some_iff.mp hi).1; simp only [List.length_take] at this; omega
    rw [List.getElem?_take_of_lt hik] at hi ⊢
    exact h.getElem? hi

/-- A stack included in a longer one leaves room for an empty layer on top. -/
theorem Stack.Le.append_empty {L₀ L : Stack} (h : L₀.Le L) (hl : L₀.length < L.length) :
    Stack.Le (L₀ ++ [Layer.empty]) L := by
  refine Stack.Le.of_getElem? (by simp only [List.length_append, List.length_singleton]; omega)
    fun i ℓ hi => ?_
  have hi' := (List.getElem?_eq_some_iff.mp hi).1
  simp only [List.length_append, List.length_singleton] at hi'
  by_cases hlt : i < L₀.length
  · rw [List.getElem?_append_left hlt] at hi
    exact h.getElem? hi
  · obtain rfl : i = L₀.length := by omega
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hi
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi
    exact ⟨_, List.getElem?_eq_getElem hl, Layer.empty_le _⟩

theorem Stack.layerAt_isSome {L : Stack} {m : ℕ} (h : (L.layerAt m).isSome) :
    m < L.length := by
  obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp h
  exact (List.getElem?_eq_some_iff.mp hℓ).1

theorem Stack.layerAt_take {L : Stack} {k : ℕ} {m : ℕ} (hm : m ≤ k) :
    Stack.layerAt (L.take (k + 1)) m = L.layerAt m := by
  exact List.getElem?_take_of_lt (by omega)

theorem Stack.isOpened_take {L : Stack} {k : ℕ} {m : ℕ} (hm : m ≤ k) (y : VarSymb) :
    Stack.isOpened (L.take (k + 1)) m y = L.isOpened m y := by
  unfold Stack.isOpened
  rw [Stack.layerAt_take hm]

theorem Stack.layerAt_eq (L : Stack) (j : ℕ) : L.layerAt j = L[j]? := rfl

/-! ### The lookup, step by step -/

/-- ⭐**What a step needs**: its parent's type steps, its layer exists, and a possible object's
    content is opened. -/
theorem Stack.ref_step_iff {L : Stack} {v : VarSymb} {s : Step} {T : VarType} :
    L.ref (.step v s) = some T ↔ ∃ U, L.ref v = some U ∧ U.step s = some T ∧
      (L.layerAt (v.layer + s.levels)).isSome ∧
      ∀ A, U = .VTypeDia A → s.isContent = true → L.isOpened (v.layer + s.levels) (.step v s) := by
  constructor
  · intro h
    unfold Stack.ref at h
    cases hU : L.ref v with
    | none => rw [hU] at h; cases h
    | some U =>
        rw [hU] at h
        dsimp only at h
        by_cases hk : (L.layerAt (v.layer + s.levels)).isSome = true
        · rw [if_pos hk] at h
          cases U with
          | VTypeDia A =>
              dsimp only at h
              by_cases hc : s.isContent = true
              · rw [if_pos hc] at h
                by_cases ho : L.isOpened (v.layer + s.levels) (v.step s) = true
                · rw [if_pos ho] at h
                  exact ⟨_, rfl, h, hk, fun _ _ _ => ho⟩
                · rw [if_neg ho] at h; cases h
              · rw [if_neg hc] at h
                exact ⟨_, rfl, h, hk, fun _ _ hc' => absurd hc' hc⟩
          | _ => exact ⟨_, rfl, h, hk, fun _ hA => by cases hA⟩
        · rw [if_neg hk] at h; cases h
  · rintro ⟨U, hU, hs, hk, ho⟩
    unfold Stack.ref
    rw [hU]
    dsimp only
    rw [if_pos hk]
    cases U with
    | VTypeDia A =>
        dsimp only
        by_cases hc : s.isContent = true
        · rw [if_pos hc, if_pos (ho A rfl hc)]; exact hs
        · rw [if_neg hc]; exact hs
    | _ => exact hs

/-- A witness at a step: a content step of a possible object, at an existing layer. -/
theorem Stack.wit_step_iff {L : Stack} {v : VarSymb} {s : Step} {X : VarType} :
    L.wit (.step v s) = some X ↔ s.isContent = true ∧ (L.layerAt (v.layer + s.levels)).isSome ∧
      ∃ A, L.ref v = some (.VTypeDia A) ∧ (VarType.VTypeDia A).step s = some X := by
  simp only [Stack.wit]
  constructor
  · intro h
    split_ifs at h with hc
    refine ⟨hc.1, hc.2, ?_⟩
    cases hU : L.ref v with
    | none => rw [hU] at h; cases h
    | some U =>
        rw [hU] at h
        cases U with
        | VTypeDia A => exact ⟨A, rfl, h⟩
        | _ => cases h
  · rintro ⟨hc, hk, A, hA, hs⟩
    rw [if_pos ⟨hc, hk⟩, hA]
    exact hs

/-- An address with a type sits at an existing layer. -/
theorem Stack.ref_layerAt {L : Stack} : ∀ {v : VarSymb} {T : VarType}, L.ref v = some T →
    (L.layerAt v.layer).isSome
  | .root ⟨j, .free n⟩, _, h => by
      unfold Stack.ref at h
      rw [VarSymb.layer, Stack.layerAt_eq]
      cases hℓ : L[j]? with
      | none => rw [hℓ] at h; cases h
      | some _ => rfl
  | .root ⟨j, .bnd d⟩, _, h => by
      unfold Stack.ref at h
      rw [VarSymb.layer, Stack.layerAt_eq]
      cases hℓ : L[j]? with
      | none => rw [hℓ] at h; cases h
      | some _ => rfl
  | .step _ _, _, h => by
      obtain ⟨_, _, _, hl, _⟩ := Stack.ref_step_iff.mp h
      exact hl

theorem Stack.wit_layerAt {L : Stack} : ∀ {y : VarSymb} {X : VarType}, L.wit y = some X →
    (L.layerAt y.layer).isSome
  | .root ⟨j, .free n⟩, _, h => by
      simp only [Stack.wit] at h
      rw [VarSymb.layer, Stack.layerAt_eq]
      cases hℓ : L[j]? with
      | none => rw [hℓ] at h; cases h
      | some _ => rfl
  | .root ⟨_, .bnd _⟩, _, h => by simp [Stack.wit] at h
  | .step _ _, _, h => (Stack.wit_step_iff.mp h).2.1

/-- ⭐**An opened witness is a value.** -/
theorem Stack.ref_of_wit {L : Stack} : ∀ {y : VarSymb} {X : VarType}, L.wit y = some X →
    L.isOpened y.layer y = true → L.ref y = some X
  | .root ⟨j, .free n⟩, X, hw, ho => by
      simp only [Stack.wit] at hw
      unfold Stack.ref
      rw [VarSymb.layer, Stack.isOpened, Stack.layerAt_eq] at ho
      cases hℓ : L[j]? with
      | none => rw [hℓ] at hw; cases hw
      | some ℓ =>
          rw [hℓ] at hw ho
          dsimp only at hw ho ⊢
          cases he : ℓ.entries[n]? with
          | none => rw [he] at hw; cases hw
          | some e =>
              rw [he] at hw
              cases e with
              | decl _ => cases hw
              | wit X' =>
                  dsimp only
                  rw [if_pos (of_decide_eq_true ho)]
                  exact hw
  | .root ⟨_, .bnd _⟩, _, hw, _ => by simp [Stack.wit] at hw
  | .step v s, X, hw, ho => by
      obtain ⟨hc, hk, A, hA, hs⟩ := Stack.wit_step_iff.mp hw
      exact Stack.ref_step_iff.mpr ⟨_, hA, hs, hk, fun _ _ _ => ho⟩

/-! ### Truncation -/

/-- ⭐**An address at layer `≤ k` is read off the layers up to `k`**: no step goes down. -/
theorem Stack.ref_take {L : Stack} {k : ℕ} :
    ∀ {v : VarSymb} {T : VarType}, L.ref v = some T → v.layer ≤ k →
      Stack.ref (L.take (k + 1)) v = some T
  | .root ⟨j, .free n⟩, _, h, hk => by
      have hj : j < k + 1 := by simp only [VarSymb.layer] at hk; omega
      unfold Stack.ref at h ⊢
      rw [List.getElem?_take_of_lt hj]
      exact h
  | .root ⟨j, .bnd d⟩, _, h, hk => by
      have hj : j < k + 1 := by simp only [VarSymb.layer] at hk; omega
      unfold Stack.ref at h ⊢
      rw [List.getElem?_take_of_lt hj]
      exact h
  | .step v s, _, h, hk => by
      obtain ⟨U, hU, hs, hl, ho⟩ := Stack.ref_step_iff.mp h
      rw [VarSymb.layer_step] at hk
      refine Stack.ref_step_iff.mpr ⟨U, Stack.ref_take hU (by omega), hs, ?_, fun A hA hc => ?_⟩
      · rw [Stack.layerAt_take hk]; exact hl
      · rw [Stack.isOpened_take hk]; exact ho A hA hc

theorem Stack.wit_take {L : Stack} {k : ℕ} :
    ∀ {y : VarSymb} {X : VarType}, L.wit y = some X → y.layer ≤ k →
      Stack.wit (L.take (k + 1)) y = some X
  | .root ⟨j, .free n⟩, _, h, hk => by
      have hj : j < k + 1 := by simp only [VarSymb.layer] at hk; omega
      simp only [Stack.wit] at h ⊢
      rw [List.getElem?_take_of_lt hj]
      exact h
  | .root ⟨_, .bnd _⟩, _, h, _ => by simp [Stack.wit] at h
  | .step v s, _, h, hk => by
      obtain ⟨hc, hl, A, hA, hs⟩ := Stack.wit_step_iff.mp h
      rw [VarSymb.layer_step] at hk
      exact Stack.wit_step_iff.mpr ⟨hc, by rw [Stack.layerAt_take hk]; exact hl, A,
        Stack.ref_take hA (by omega), hs⟩

/-! ### Openings -/

/-- Open a witness in a layer. -/
def Layer.openF (y : VarSymb) (ℓ : Layer) : Layer := { ℓ with opened := ℓ.opened ++ [y] }

/-- Open a witness at layer `j`. -/
def Stack.openAt (L : Stack) (j : ℕ) (y : VarSymb) : Stack := Stack.modifyAt (Layer.openF y) L j

theorem Layer.le_openF (y : VarSymb) (ℓ : Layer) : ℓ.Le (ℓ.openF y) :=
  ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => List.mem_append_left _ h⟩

theorem Layer.Le.openF {ℓ ℓ' : Layer} (h : ℓ.Le ℓ') (y : VarSymb) : (ℓ.openF y).Le (ℓ'.openF y) :=
  ⟨h.entries, h.slots, fun z hz => by
    simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz ⊢
    exact hz.imp_left (h.opened z)⟩

theorem Stack.le_openAt (L : Stack) (j : ℕ) (y : VarSymb) : L.Le (L.openAt j y) :=
  Stack.le_modifyAt (Layer.le_openF y) L j

theorem Stack.Le.openAt {L L' : Stack} (h : L.Le L') (j : ℕ) (y : VarSymb) :
    (L.openAt j y).Le (L'.openAt j y) :=
  h.modifyAt (fun _ _ hle => hle.openF y) j

theorem Stack.length_openAt (L : Stack) (j : ℕ) (y : VarSymb) :
    (L.openAt j y).length = L.length := Stack.length_modifyAt _ L j

theorem Stack.take_modifyAt (f : Layer → Layer) :
    ∀ (L : Stack) {i k : ℕ}, i < k → (Stack.modifyAt f L i).take k = Stack.modifyAt f (L.take k) i
  | [], _, _, _ => by simp [Stack.modifyAt]
  | _ :: _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ + 1, _ => rfl
  | ℓ :: L, i + 1, k + 1, h => by
      change ℓ :: (Stack.modifyAt f L i).take k = ℓ :: Stack.modifyAt f (L.take k) i
      rw [Stack.take_modifyAt f L (by omega)]

theorem Stack.take_openAt (L : Stack) {j k : ℕ} (h : j < k) (y : VarSymb) :
    (L.openAt j y).take k = Stack.openAt (L.take k) j y := Stack.take_modifyAt _ L h

theorem Stack.isOpened_openAt_self {L : Stack} {j : ℕ} (hj : j < L.length) (y : VarSymb) :
    (L.openAt j y).isOpened j y = true := by
  unfold Stack.isOpened
  rw [Stack.layerAt_eq, Stack.openAt, Stack.getElem?_modifyAt, if_pos rfl,
    List.getElem?_eq_getElem hj]
  simp [Layer.openF]

theorem Stack.isOpened_openAt {L : Stack} {j : ℕ} {y : VarSymb} {k : ℕ} {y' : VarSymb}
    (h : (L.openAt j y).isOpened k y' = true) : (k = j ∧ y' = y) ∨ L.isOpened k y' = true := by
  unfold Stack.isOpened Stack.layerAt at h ⊢
  rw [Stack.openAt, Stack.getElem?_modifyAt] at h
  split_ifs at h with hk
  · cases hℓ : L[k]? with
    | none => rw [hℓ] at h; cases h
    | some ℓ =>
        rw [hℓ] at h
        simp only [Option.map_some, Layer.openF, decide_eq_true_eq, List.mem_append,
          List.mem_singleton] at h ⊢
        rcases h with h | h
        · exact Or.inr h
        · exact Or.inl ⟨hk, h⟩
  · exact Or.inr h

theorem Stack.isOpened_le_openAt {L : Stack} {j : ℕ} {y : VarSymb} {k : ℕ} {y' : VarSymb}
    (h : L.isOpened k y' = true) : (L.openAt j y).isOpened k y' = true :=
  (Stack.le_openAt L j y).isOpened h

/-! ### Declared roots -/

/-- ⭐**The declared type of a root**: its entry's type for a free root, its slot's for a bound one.
    Witness roots have none (they are values only where opened). -/
def Stack.decl (L : Stack) : Root → Option VarType
  | ⟨j, .free n⟩ =>
      match L[j]? with
      | some ℓ =>
          match ℓ.entries[n]? with
          | some (.decl T) => some T
          | _ => none
      | none => none
  | ⟨j, .bnd d⟩ => (L[j]?).bind fun ℓ => ℓ.slots.lookup d

/-- A root with a type is declared, or an opened witness root. -/
theorem Stack.ref_root {L : Stack} {r : Root} {T : VarType} (h : L.ref (.root r) = some T) :
    L.decl r = some T ∨ (L.wit (.root r) = some T ∧ L.isOpened r.layer (.root r) = true) := by
  obtain ⟨j, n | d⟩ := r
  · unfold Stack.ref at h
    simp only [Stack.decl, Stack.wit, Stack.isOpened, Stack.layerAt_eq]
    cases hℓ : L[j]? with
    | none => rw [hℓ] at h; cases h
    | some ℓ =>
        rw [hℓ] at h
        dsimp only at h ⊢
        cases he : ℓ.entries[n]? with
        | none => rw [he] at h; cases h
        | some e =>
            rw [he] at h
            cases e with
            | decl T' => exact Or.inl h
            | wit X =>
                dsimp only at h ⊢
                split_ifs at h with hm
                exact Or.inr ⟨h, decide_eq_true hm⟩
  · exact Or.inl h

theorem Stack.ref_of_decl {L : Stack} {r : Root} {T : VarType} (h : L.decl r = some T) :
    L.ref (.root r) = some T := by
  obtain ⟨j, n | d⟩ := r
  · unfold Stack.ref
    simp only [Stack.decl] at h
    cases hℓ : L[j]? with
    | none => rw [hℓ] at h; cases h
    | some ℓ =>
        rw [hℓ] at h
        dsimp only at h ⊢
        cases he : ℓ.entries[n]? with
        | none => rw [he] at h; cases h
        | some e =>
            rw [he] at h
            cases e with
            | decl _ => exact h
            | wit _ => cases h
  · exact h

theorem Stack.decl_take {L : Stack} {k : ℕ} {r : Root} (hr : r.layer < k) :
    Stack.decl (L.take k) r = L.decl r := by
  obtain ⟨j, n | d⟩ := r <;> simp only [Stack.decl, List.getElem?_take_of_lt hr]

theorem Stack.decl_openAt (L : Stack) (j : ℕ) (y : VarSymb) (r : Root) :
    (L.openAt j y).decl r = L.decl r := by
  obtain ⟨i, n | d⟩ := r <;>
    simp only [Stack.decl, Stack.openAt, Stack.getElem?_modifyAt] <;> split_ifs <;>
    cases L[i]? <;> rfl

theorem Stack.wit_root_openAt (L : Stack) (j : ℕ) (y : VarSymb) (r : Root) :
    (L.openAt j y).wit (.root r) = L.wit (.root r) := by
  obtain ⟨i, n | d⟩ := r
  · simp only [Stack.wit, Stack.openAt, Stack.getElem?_modifyAt]
    split_ifs <;> cases L[i]? <;> rfl
  · rfl

theorem Stack.Le.decl {L L' : Stack} (h : L.Le L') {r : Root} {T : VarType}
    (hr : L.decl r = some T) : L'.decl r = some T := by
  rcases Stack.ref_root (h.ref _ (Stack.ref_of_decl hr)) with h' | ⟨hw, -⟩
  · exact h'
  · obtain ⟨j, n | d⟩ := r
    · simp only [Stack.decl] at hr
      simp only [Stack.wit] at hw
      cases hℓ : L[j]? with
      | none => rw [hℓ] at hr; cases hr
      | some ℓ =>
          rw [hℓ] at hr
          obtain ⟨ℓ', hℓ', hle⟩ := h.getElem? hℓ
          rw [hℓ'] at hw
          dsimp only at hr hw
          cases he : ℓ.entries[n]? with
          | none => rw [he] at hr; cases hr
          | some e =>
              rw [he] at hr
              obtain ⟨t, ht⟩ := hle.entries
              have he' : ℓ'.entries[n]? = some e := by
                rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1, he]
              rw [he'] at hw
              cases e with
              | decl _ => cases hw
              | wit _ => cases hr
    · simp [Stack.wit] at hw

/-! ### Binders -/

/-- A slot at depth `d` in a layer. -/
def Layer.bindF (d : ℕ) (T : VarType) (ℓ : Layer) : Layer := { ℓ with slots := (d, T) :: ℓ.slots }

/-- A slot at layer `j`. -/
def Stack.bindAt (L : Stack) (j d : ℕ) (T : VarType) : Stack := Stack.modifyAt (Layer.bindF d T) L j

/-- ⭐**Every slot of the stack is below depth `d`**: what makes a binder at depth `d` fresh. -/
def Stack.BndBelow (L : Stack) (d : ℕ) : Prop := ∀ ℓ ∈ L, ∀ p ∈ ℓ.slots, p.1 < d

theorem lookup_some_mem {e : ℕ} {U : VarType} :
    ∀ {l : List (ℕ × VarType)}, l.lookup e = some U → ∃ p ∈ l, p.1 = e
  | [], h => by simp at h
  | (k, b) :: l, h => by
      simp only [List.lookup_cons] at h
      split at h
      · rename_i hb
        simp only [beq_iff_eq] at hb
        exact ⟨(k, b), List.mem_cons_self, hb.symm⟩
      · obtain ⟨p, hp, he⟩ := lookup_some_mem h
        exact ⟨p, List.mem_cons_of_mem _ hp, he⟩

theorem Stack.mem_modifyAt {f : Layer → Layer} :
    ∀ {L : Stack} {i : ℕ} {ℓ : Layer}, ℓ ∈ Stack.modifyAt f L i → ℓ ∈ L ∨ ∃ ℓ₀ ∈ L, ℓ = f ℓ₀
  | [], _, _, h => by simp [Stack.modifyAt] at h
  | ℓ₀ :: L, 0, ℓ, h => by
      change ℓ ∈ f ℓ₀ :: L at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr ⟨ℓ₀, List.mem_cons_self, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
  | ℓ₀ :: L, i + 1, ℓ, h => by
      change ℓ ∈ ℓ₀ :: Stack.modifyAt f L i at h
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl List.mem_cons_self
      · rcases Stack.mem_modifyAt h with h | ⟨ℓ₁, h₁, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr ⟨ℓ₁, List.mem_cons_of_mem _ h₁, rfl⟩

theorem Stack.BndBelow.mono {L : Stack} {d d' : ℕ} (h : L.BndBelow d) (hd : d ≤ d') :
    L.BndBelow d' := fun ℓ hℓ p hp => lt_of_lt_of_le (h ℓ hℓ p hp) hd

theorem Stack.BndBelow.bindAt {L : Stack} {d : ℕ} (h : L.BndBelow d) (j : ℕ) (T : VarType) :
    (L.bindAt j d T).BndBelow (d + 1) := by
  intro ℓ hℓ p hp
  rcases Stack.mem_modifyAt hℓ with hℓ | ⟨ℓ₀, hℓ₀, rfl⟩
  · exact Nat.lt_succ_of_lt (h ℓ hℓ p hp)
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.lt_succ_self d
    · exact Nat.lt_succ_of_lt (h ℓ₀ hℓ₀ p hp)

theorem Stack.BndBelow.openAt {L : Stack} {d : ℕ} (h : L.BndBelow d) (j : ℕ) (y : VarSymb) :
    (L.openAt j y).BndBelow d := by
  intro ℓ hℓ p hp
  rcases Stack.mem_modifyAt hℓ with hℓ | ⟨ℓ₀, hℓ₀, rfl⟩
  · exact h ℓ hℓ p hp
  · exact h ℓ₀ hℓ₀ p hp

theorem Stack.BndBelow.push {L : Stack} {d : ℕ} (h : L.BndBelow d) (k : ℕ) :
    Stack.BndBelow (L.take k ++ [Layer.empty]) d := by
  intro ℓ hℓ p hp
  rcases List.mem_append.mp hℓ with hℓ | hℓ
  · exact h ℓ (List.mem_of_mem_take hℓ) p hp
  · rw [List.mem_singleton] at hℓ
    subst hℓ
    simp [Layer.empty] at hp

/-- Every slot's depth is looked up. -/
theorem lookup_of_mem : ∀ {l : List (ℕ × VarType)} {p : ℕ × VarType}, p ∈ l →
    ∃ U, l.lookup p.1 = some U
  | [], _, h => by cases h
  | (k, b) :: l, p, h => by
      simp only [List.lookup_cons]
      split
      · exact ⟨b, rfl⟩
      · rename_i hb
        rcases List.mem_cons.mp h with rfl | h
        · exact Bool.noConfusion ((decide_eq_true (Eq.refl k)).symm.trans hb)
        · exact lookup_of_mem h

theorem Stack.BndBelow.anti {L L' : Stack} {d : ℕ} (h : L'.BndBelow d) (hle : L.Le L') :
    L.BndBelow d := fun ℓ hℓ p hp => by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hℓ
  obtain ⟨ℓ', hℓ', hl⟩ := hle.getElem? hi
  obtain ⟨U, hU⟩ := lookup_of_mem hp
  obtain ⟨q, hq, e⟩ := lookup_some_mem (hl.slots _ _ hU)
  exact e ▸ h ℓ' (List.mem_of_getElem? hℓ') q hq

theorem Stack.BndBelow.take {L : Stack} {d : ℕ} (h : L.BndBelow d) {k : ℕ} :
    Stack.BndBelow (L.take k) d := fun ℓ hℓ => h ℓ (List.mem_of_mem_take hℓ)

theorem Stack.length_bindAt (L : Stack) (j d : ℕ) (T : VarType) :
    (L.bindAt j d T).length = L.length := Stack.length_modifyAt _ L j

/-- ⭐**A fresh binder adds to the stack.** -/
theorem Stack.le_bindAt {L : Stack} {d : ℕ} (h : L.BndBelow d) (j : ℕ) (T : VarType) :
    L.Le (L.bindAt j d T) := by
  refine Stack.Le.of_getElem? (by rw [Stack.length_bindAt]) fun i ℓ hi => ?_
  rw [Stack.bindAt, Stack.getElem?_modifyAt, hi]
  split_ifs
  · refine ⟨_, rfl, List.prefix_refl _, fun e U he => ?_, fun _ hz => hz⟩
    simp only [Layer.bindF, List.lookup_cons]
    split
    · rename_i hb
      obtain ⟨p, hp, rfl⟩ := lookup_some_mem he
      have := h ℓ (List.mem_of_getElem? hi) p hp
      simp only [beq_iff_eq] at hb
      omega
    · exact he
  · exact ⟨_, rfl, Layer.Le.refl ℓ⟩

theorem Stack.decl_bindAt_self {L : Stack} {j : ℕ} (hj : j < L.length) (d : ℕ) (T : VarType) :
    (L.bindAt j d T).decl ⟨j, .bnd d⟩ = some T := by
  change ((Stack.modifyAt (Layer.bindF d T) L j)[j]?).bind (fun ℓ => ℓ.slots.lookup d) = some T
  rw [Stack.getElem?_modifyAt, if_pos rfl, List.getElem?_eq_getElem hj]
  change List.lookup d ((d, T) :: L[j].slots) = some T
  simp only [List.lookup, BEq.beq]
  rfl

theorem Stack.decl_bindAt_ne {L : Stack} {j d : ℕ} {T : VarType} {r : Root}
    (hr : r ≠ ⟨j, .bnd d⟩) : (L.bindAt j d T).decl r = L.decl r := by
  obtain ⟨i, n | e⟩ := r
  · simp only [Stack.decl, Stack.bindAt, Stack.getElem?_modifyAt]
    split_ifs <;> cases L[i]? <;> rfl
  · simp only [Stack.decl, Stack.bindAt, Stack.getElem?_modifyAt]
    split_ifs with hi
    · cases L[i]? with
      | none => rfl
      | some ℓ =>
          simp only [Option.map_some, Option.bind_some, Layer.bindF, List.lookup_cons]
          split
          · rename_i hb
            simp only [beq_iff_eq] at hb
            exact absurd (by rw [hi, hb]) hr
          · rfl
    · rfl

theorem Stack.wit_root_bindAt (L : Stack) (j d : ℕ) (T : VarType) (r : Root) :
    (L.bindAt j d T).wit (.root r) = L.wit (.root r) := by
  obtain ⟨i, n | e⟩ := r
  · simp only [Stack.wit, Stack.bindAt, Stack.getElem?_modifyAt]
    split_ifs <;> cases L[i]? <;> rfl
  · rfl

theorem Stack.isOpened_bindAt (L : Stack) (j d : ℕ) (T : VarType) (k : ℕ) (y : VarSymb) :
    (L.bindAt j d T).isOpened k y = L.isOpened k y := by
  unfold Stack.isOpened Stack.layerAt
  simp only [Stack.bindAt, Stack.getElem?_modifyAt]
  split_ifs <;> cases L[k]? <;> rfl

/-- The bound root of a typed address is a slot of the stack. -/
theorem Stack.ref_bnd {L : Stack} : ∀ {v : VarSymb} {T : VarType} {k e : ℕ}, L.ref v = some T →
    v.rt = ⟨k, .bnd e⟩ → ∃ ℓ ∈ L, ∃ U, ℓ.slots.lookup e = some U
  | .root ⟨j, .free _⟩, _, _, _, _, hr => by cases hr
  | .root ⟨j, .bnd d⟩, _, _, _, h, hr => by
      cases hr
      unfold Stack.ref at h
      cases hℓ : L[j]? with
      | none => rw [hℓ] at h; cases h
      | some ℓ =>
          rw [hℓ] at h
          exact ⟨ℓ, List.mem_of_getElem? hℓ, _, h⟩
  | .step v _, _, _, _, h, hr => by
      obtain ⟨U, hU, -⟩ := Stack.ref_step_iff.mp h
      exact Stack.ref_bnd hU hr

theorem Stack.wit_bnd {L : Stack} {y : VarSymb} {X : VarType} {k e : ℕ} (h : L.wit y = some X)
    (hr : y.rt = ⟨k, .bnd e⟩) : ∃ ℓ ∈ L, ∃ U, ℓ.slots.lookup e = some U := by
  cases y with
  | root r =>
      obtain ⟨j, n | d⟩ := r
      · cases hr
      · simp [Stack.wit] at h
  | step v s =>
      obtain ⟨-, -, A, hA, -⟩ := Stack.wit_step_iff.mp h
      exact Stack.ref_bnd hA hr

/-- ⭐**A typed address's bound root is below the depth.** -/
theorem Stack.BndBelow.lt_of_ref {L : Stack} {d : ℕ} (h : L.BndBelow d) {v : VarSymb}
    {T : VarType} {k e : ℕ} (hv : L.ref v = some T) (hr : v.rt = ⟨k, .bnd e⟩) : e < d := by
  obtain ⟨ℓ, hℓ, U, hU⟩ := Stack.ref_bnd hv hr
  obtain ⟨p, hp, rfl⟩ := lookup_some_mem hU
  exact h ℓ hℓ p hp

theorem Stack.BndBelow.lt_of_wit {L : Stack} {d : ℕ} (h : L.BndBelow d) {y : VarSymb}
    {X : VarType} {k e : ℕ} (hy : L.wit y = some X) (hr : y.rt = ⟨k, .bnd e⟩) : e < d := by
  obtain ⟨ℓ, hℓ, U, hU⟩ := Stack.wit_bnd hy hr
  obtain ⟨p, hp, rfl⟩ := lookup_some_mem hU
  exact h ℓ hℓ p hp

/-- The root of a typed address is declared or a witness root. -/
theorem Stack.ref_rt {L : Stack} : ∀ {v : VarSymb} {T : VarType}, L.ref v = some T →
    ∃ U, L.decl v.rt = some U ∨ L.wit (.root v.rt) = some U
  | .root r, _, h => by
      rcases Stack.ref_root h with hd | ⟨hw, -⟩
      · exact ⟨_, Or.inl hd⟩
      · exact ⟨_, Or.inr hw⟩
  | .step u _, _, h => by
      obtain ⟨U, hU, -⟩ := Stack.ref_step_iff.mp h
      exact Stack.ref_rt (v := u) hU

theorem Stack.wit_rt {L : Stack} {y : VarSymb} {X : VarType} (h : L.wit y = some X) :
    ∃ U, L.decl y.rt = some U ∨ L.wit (.root y.rt) = some U := by
  cases y with
  | root r => exact ⟨_, Or.inr h⟩
  | step u s =>
      obtain ⟨-, -, A, hA, -⟩ := Stack.wit_step_iff.mp h
      exact Stack.ref_rt (v := u) hA

/-- A typed root of a stack with slots below `d` is not the slot `d`. -/
theorem Stack.BndBelow.ne_slot {L : Stack} {d : ℕ} (hs : L.BndBelow d) {r : Root}
    (hr : ∃ T, L.decl r = some T ∨ L.wit (.root r) = some T) (k : ℕ) : r ≠ ⟨k, .bnd d⟩ := by
  rintro rfl
  obtain ⟨T, hT | hT⟩ := hr
  · exact lt_irrefl d (hs.lt_of_ref (Stack.ref_of_decl hT) rfl)
  · simp [Stack.wit] at hT

/-! ### The formers' stacks -/

theorem Ctx.push_layers (Γ : Ctx) :
    Γ.push.layers = Γ.layers.take (Γ.focus + 1) ++ [Layer.empty] := rfl

theorem Ctx.openW_layers (Γ : Ctx) (y : VarSymb) :
    (Γ.openW y).layers = Γ.layers.openAt Γ.focus y := rfl

theorem Ctx.bind_layers (Γ : Ctx) (d : ℕ) (T : VarType) :
    (Γ.bind d T).layers = Γ.layers.bindAt Γ.focus d T := rfl

theorem Ctx.ty_iff {Γ : Ctx} {v : VarSymb} {T : VarType} :
    Γ.ty v = some T ↔ v.layer = Γ.focus ∧ Γ.layers.ref v = some T := by
  unfold Ctx.ty
  split_ifs with h
  · exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd h'.1 h⟩

theorem Ctx.wit_iff {Γ : Ctx} {y : VarSymb} {X : VarType} :
    Γ.wit y = some X ↔ y.layer = Γ.focus ∧ Γ.layers.wit y = some X := by
  unfold Ctx.wit
  split_ifs with h
  · exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · exact ⟨fun h' => (by cases h'), fun h' => absurd h'.1 h⟩

/-- A context with one layer at the focus: a world's language (spec §4.1's root judgments). -/
def Ctx.root (ℓ : Layer) : Ctx := ⟨[ℓ], 0, by simp⟩

end V13
