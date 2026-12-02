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

theorem Stack.Le.layerAt {L L' : Stack} (h : L.Le L') {k : ℤ} (hk : (L.layerAt k).isSome) :
    (L'.layerAt k).isSome := by
  unfold Stack.layerAt at hk ⊢
  by_cases h0 : 0 ≤ k
  · rw [if_pos h0] at hk ⊢
    obtain ⟨ℓ, hℓ⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨ℓ', hℓ', -⟩ := h.getElem? hℓ
    rw [hℓ']
    rfl
  · rw [if_neg h0] at hk
    cases hk

theorem Stack.Le.isOpened {L L' : Stack} (h : L.Le L') {k : ℤ} {y : VarSymb}
    (hy : L.isOpened k y = true) : L'.isOpened k y = true := by
  unfold Stack.isOpened Stack.layerAt at hy ⊢
  split_ifs at hy ⊢ with h0
  · cases hℓ : L[k.toNat]? with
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

/-- A context with one layer at the focus: a world's language (spec §4.1's root judgments). -/
def Ctx.root (ℓ : Layer) : Ctx := ⟨[ℓ], 0, by simp⟩

end V13
