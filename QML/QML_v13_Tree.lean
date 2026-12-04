import QML.QML_v13_Symbols

/-!
# QML v13 — trees of layers, moves, and the computed lookup

Spec §5.17.  A **layer** stores what is new at it: its entries (free roots at their types, and
witness roots), its bound slots, and the witnesses opened at it.  A **tree** gives a layer to
finitely many positions.  Everything else is computed.

⭐**Moves** (`Tree.Arrow`): which positions are one move apart.  Up a branch always; the axioms close
this: T stays, B goes back, 4 composes, and 5 connects what one position moves to.  A layer may be
**frozen**: nothing moves out of it to older layers.  The layer of a term's own `□` is, so that a
term builds no object that the axioms' frame conditions alone would not give (spec §5.17).

**Addresses** are typed by following their steps from the root (`Tree.Ref`), so other layers'
objects need no declaration here.  A **witness** (`Tree.Wit`) names a possible content: a witness
root, or
`u.dia l` for a possible object `u`.  It is a value exactly where it is opened (`Tree.Opened`, by
`◇⁰`).
-/

namespace V13

set_option linter.unusedSectionVars false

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
  /-- Opened by a term's own `□`. -/
  frozen : Bool := false
deriving DecidableEq

/-- A new layer. -/
def Layer.new (f : Bool) : Layer := { frozen := f }

/-- ⭐**A layer included in another**: entries extended at the end (names keep their positions),
    slots and openings kept.  A frozen layer may be included in one that is not. -/
structure Layer.Le (ℓ ℓ' : Layer) : Prop where
  entries : ℓ.entries <+: ℓ'.entries
  slots : ∀ d T, ℓ.slots.lookup d = some T → ℓ'.slots.lookup d = some T
  opened : ∀ y, y ∈ ℓ.opened → y ∈ ℓ'.opened
  frozen : ℓ.frozen = false → ℓ'.frozen = false

theorem Layer.Le.refl (ℓ : Layer) : ℓ.Le ℓ :=
  ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => h, fun h => h⟩

theorem Layer.Le.trans {ℓ ℓ' ℓ'' : Layer} (h : ℓ.Le ℓ') (h' : ℓ'.Le ℓ'') : ℓ.Le ℓ'' :=
  ⟨h.entries.trans h'.entries, fun d T hd => h'.slots d T (h.slots d T hd),
    fun y hy => h'.opened y (h.opened y hy), fun hf => h'.frozen (h.frozen hf)⟩

/-- A new entry. -/
def Layer.addE (e : Entry) (ℓ : Layer) : Layer := { ℓ with entries := ℓ.entries ++ [e] }

/-- A slot, newest first (it shadows). -/
def Layer.bindF (d : ℕ) (T : VarType) (ℓ : Layer) : Layer := { ℓ with slots := (d, T) :: ℓ.slots }

/-- An opened witness. -/
def Layer.openF (y : VarSymb) (ℓ : Layer) : Layer := { ℓ with opened := ℓ.opened ++ [y] }

theorem Layer.le_addE (e : Entry) (ℓ : Layer) : ℓ.Le (ℓ.addE e) :=
  ⟨List.prefix_append _ _, fun _ _ h => h, fun _ h => h, fun h => h⟩

theorem Layer.le_openF (y : VarSymb) (ℓ : Layer) : ℓ.Le (ℓ.openF y) :=
  ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => List.mem_append_left _ h, fun h => h⟩

theorem Layer.Le.openF {ℓ ℓ' : Layer} (h : ℓ.Le ℓ') (y : VarSymb) : (ℓ.openF y).Le (ℓ'.openF y) :=
  ⟨h.entries, h.slots, fun z hz => by
    simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz ⊢
    exact hz.imp_left (h.opened z), h.frozen⟩

theorem Layer.Le.bindF {ℓ ℓ' : Layer} (h : ℓ.Le ℓ') (d : ℕ) (T : VarType) :
    (ℓ.bindF d T).Le (ℓ'.bindF d T) :=
  ⟨h.entries, fun d' T' hd => by
    simp only [Layer.bindF, List.lookup_cons] at hd ⊢
    split at hd
    · exact hd
    · exact h.slots d' T' hd, h.opened, h.frozen⟩

theorem lookup_some_mem {e : ℕ} {U : VarType} :
    ∀ {l : List (ℕ × VarType)}, l.lookup e = some U → ∃ p ∈ l, p.1 = e
  | [], h => by cases h
  | (k, b) :: l, h => by
      simp only [List.lookup_cons] at h
      split at h
      · rename_i hb
        exact ⟨(k, b), List.mem_cons_self, (of_decide_eq_true hb).symm⟩
      · obtain ⟨p, hp, he⟩ := lookup_some_mem h
        exact ⟨p, List.mem_cons_of_mem _ hp, he⟩

/-- ⭐**A fresh slot adds to a layer.** -/
theorem Layer.le_bindF {d : ℕ} {ℓ : Layer} (h : ∀ s ∈ ℓ.slots, s.1 < d) (T : VarType) :
    ℓ.Le (ℓ.bindF d T) := by
  refine ⟨List.prefix_refl _, fun e U he => ?_, fun _ h => h, fun h => h⟩
  simp only [Layer.bindF, List.lookup_cons]
  split
  · rename_i hb
    obtain ⟨p, hp, rfl⟩ := lookup_some_mem he
    exact absurd (of_decide_eq_true hb) (Nat.ne_of_lt (h p hp))
  · exact he

/-! ## Trees -/

/-- ⭐**A tree**: a layer at each of finitely many positions. -/
abbrev Tree := List (Pos × Layer)

namespace Tree

/-- The layer at a position, if there is one. -/
def «at» : Tree → Pos → Option Layer
  | [], _ => none
  | (q, ℓ) :: L, p => if p = q then some ℓ else Tree.at L p

/-- Change the layer at a position (nothing if there is none). -/
def modify (f : Layer → Layer) : Tree → Pos → Tree
  | [], _ => []
  | (q, ℓ) :: L, p => if p = q then (q, f ℓ) :: L else (q, ℓ) :: modify f L p

theorem at_modify (f : Layer → Layer) : ∀ (L : Tree) (p q : Pos),
    (L.modify f p).at q = if q = p then (L.at p).map f else L.at q
  | [], p, q => by simp only [modify, «at»]; split_ifs <;> rfl
  | (r, ℓ) :: L, p, q => by
      simp only [modify]
      by_cases hp : p = r
      · rw [if_pos hp]
        subst hp
        simp only [«at», if_true]
        split_ifs <;> rfl
      · rw [if_neg hp]
        simp only [«at», if_neg hp]
        rw [at_modify f L p q]
        by_cases hq : q = r
        · rw [if_pos hq, if_neg (fun h => hp (h.symm.trans hq)), if_pos hq]
        · rw [if_neg hq, if_neg hq]

/-- There is a layer at the position. -/
def Has (L : Tree) (p : Pos) : Prop := ∃ ℓ, L.at p = some ℓ

/-- There is one that is not frozen. -/
def Free (L : Tree) (p : Pos) : Prop := ∃ ℓ, L.at p = some ℓ ∧ ℓ.frozen = false

/-- ⭐**A tree included in another**, position by position. -/
def Le (L L' : Tree) : Prop :=
  ∀ (p : Pos) (ℓ : Layer), L.at p = some ℓ → ∃ ℓ', L'.at p = some ℓ' ∧ ℓ.Le ℓ'

theorem Le.refl (L : Tree) : L.Le L := fun _ ℓ h => ⟨ℓ, h, .refl ℓ⟩

theorem Le.trans {L L' L'' : Tree} (h : L.Le L') (h' : L'.Le L'') : L.Le L'' := fun p ℓ hp =>
  (h p ℓ hp).elim fun ℓ' hℓ' => (h' p ℓ' hℓ'.1).imp fun _ hℓ'' => ⟨hℓ''.1, hℓ'.2.trans hℓ''.2⟩

/-- A tree is included in itself with one layer grown. -/
theorem le_modify {f : Layer → Layer} {L : Tree} {p : Pos} (hf : ∀ ℓ, L.at p = some ℓ → ℓ.Le (f
    ℓ)) :
    L.Le (L.modify f p) := fun q ℓ hq => by
  rw [at_modify]
  by_cases h : q = p
  · subst h
    rw [if_pos rfl, hq]
    exact ⟨_, rfl, hf ℓ hq⟩
  · rw [if_neg h]
    exact ⟨ℓ, hq, .refl ℓ⟩

/-- Changing one layer monotonically keeps an inclusion. -/
theorem Le.modify {L L' : Tree} (h : L.Le L') {f : Layer → Layer}
    (hf : ∀ ℓ ℓ' : Layer, ℓ.Le ℓ' → (f ℓ).Le (f ℓ')) (p : Pos) :
    (L.modify f p).Le (L'.modify f p) := fun q ℓ hq => by
  rw [at_modify] at hq ⊢
  by_cases e : q = p
  · subst e
    rw [if_pos rfl] at hq ⊢
    cases hℓ : L.at q with
    | none => rw [hℓ] at hq; cases hq
    | some ℓ₀ =>
        rw [hℓ] at hq
        cases hq
        obtain ⟨ℓ', hℓ', hle⟩ := h q ℓ₀ hℓ
        rw [hℓ']
        exact ⟨_, rfl, hf _ _ hle⟩
  · rw [if_neg e] at hq ⊢
    exact h q ℓ hq

/-- ⭐**The same positions**, unfrozen ones to unfrozen ones: all that moves depend on. -/
structure Sk (L L' : Tree) : Prop where
  has : ∀ p, L.Has p → L'.Has p
  free : ∀ p, L.Free p → L'.Free p

theorem Le.sk {L L' : Tree} (h : L.Le L') : L.Sk L' :=
  ⟨fun p ⟨ℓ, hℓ⟩ => (h p ℓ hℓ).imp fun _ h => h.1,
    fun p ⟨ℓ, hℓ, hf⟩ => (h p ℓ hℓ).imp fun _ h => ⟨h.1, h.2.frozen hf⟩⟩

theorem Sk.refl (L : Tree) : L.Sk L := ⟨fun _ h => h, fun _ h => h⟩

theorem Sk.trans {L L' L'' : Tree} (h : L.Sk L') (h' : L'.Sk L'') : L.Sk L'' :=
  ⟨fun p hp => h'.has p (h.has p hp), fun p hp => h'.free p (h.free p hp)⟩

/-- A change of a layer that keeps its frost changes no position. -/
theorem sk_modify (f : Layer → Layer) (hf : ∀ ℓ, (f ℓ).frozen = ℓ.frozen) (L : Tree) (p : Pos) :
    L.Sk (L.modify f p) ∧ (L.modify f p).Sk L := by
  have key : ∀ q, (∀ ℓ, L.at q = some ℓ → ∃ ℓ', (L.modify f p).at q = some ℓ' ∧
      ℓ'.frozen = ℓ.frozen) ∧ (∀ ℓ', (L.modify f p).at q = some ℓ' → ∃ ℓ, L.at q = some ℓ ∧
      ℓ'.frozen = ℓ.frozen) := fun q => by
    rw [at_modify]
    by_cases e : q = p
    · subst e
      rw [if_pos rfl]
      cases hℓ : L.at q with
      | none => exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
      | some ℓ₀ =>
          exact ⟨fun ℓ h => (by cases h; exact ⟨_, rfl, hf _⟩),
            fun ℓ h => (by cases h; exact ⟨_, rfl, hf _⟩)⟩
    · rw [if_neg e]
      exact ⟨fun ℓ h => ⟨ℓ, h, rfl⟩, fun ℓ h => ⟨ℓ, h, rfl⟩⟩
  exact ⟨⟨fun q ⟨ℓ, h⟩ => ((key q).1 ℓ h).imp fun _ h => h.1,
      fun q ⟨ℓ, h, hℓ⟩ => ((key q).1 ℓ h).imp fun _ h => ⟨h.1, h.2.trans hℓ⟩⟩,
    ⟨fun q ⟨ℓ, h⟩ => ((key q).2 ℓ h).imp fun _ h => h.1,
      fun q ⟨ℓ, h, hℓ⟩ => ((key q).2 ℓ h).imp fun _ h => ⟨h.1, h.2.symm.trans hℓ⟩⟩⟩

variable [ModalSys]

/-! ## Moves -/

/-- ⭐**One move apart**: up a branch, closed under the axioms in force.  A frozen layer is moved
    into, and not out of to older ones. -/
inductive Arrow (L : Tree) : Pos → Pos → Prop
  | up {p : Pos} {b : ℕ} : L.Has p → L.Has (b :: p) → Arrow L p (b :: p)
  | refl (hT : ModalSys.T = true) {p : Pos} : L.Has p → Arrow L p p
  | symm (hB : ModalSys.B = true) {p q : Pos} : L.Free q → Arrow L p q → Arrow L q p
  | trans (h4 : ModalSys.Four = true) {p q r : Pos} : Arrow L p q → Arrow L q r → Arrow L p r
  | eucl (h5 : ModalSys.Five = true) {p q r : Pos} : L.Free q → Arrow L p q → Arrow L p r →
      Arrow L q r

theorem Free.has {L : Tree} {p : Pos} (h : L.Free p) : L.Has p := h.imp fun _ h => h.1

/-- Moves are between positions of the tree. -/
theorem Arrow.has {L : Tree} {p q : Pos} (h : L.Arrow p q) : L.Has p ∧ L.Has q := by
  induction h with
  | up h h' => exact ⟨h, h'⟩
  | refl _ h => exact ⟨h, h⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ i₁ i₂ => exact ⟨i₁.1, i₂.2⟩
  | eucl _ _ _ _ i₁ i₂ => exact ⟨i₁.2, i₂.2⟩

/-- ⭐**A map of positions sends moves to moves** when it sends going up a branch to a move. -/
theorem Arrow.map {L L' : Tree} {ρ : Pos → Pos} (hh : ∀ p, L.Has p → L'.Has (ρ p))
    (hf : ∀ p, L.Free p → L'.Free (ρ p))
    (hu : ∀ (p : Pos) (b : ℕ), L.Has p → L.Has (b :: p) → L'.Arrow (ρ p) (ρ (b :: p))) {p q : Pos}
    (h : L.Arrow p q) : L'.Arrow (ρ p) (ρ q) := by
  induction h with
  | up h h' => exact hu _ _ h h'
  | refl hT h => exact .refl hT (hh _ h)
  | symm hB h _ ih => exact .symm hB (hf _ h) ih
  | trans h4 _ _ i₁ i₂ => exact .trans h4 i₁ i₂
  | eucl h5 h _ _ i₁ i₂ => exact .eucl h5 (hf _ h) i₁ i₂

theorem Sk.arrow {L L' : Tree} (h : L.Sk L') {p q : Pos} (ha : L.Arrow p q) : L'.Arrow p q :=
  ha.map (ρ := fun p => p) h.has h.free fun _ _ h₁ h₂ => .up (h.has _ h₁) (h.has _ h₂)

/-! ## The computed lookup -/

/-- ⭐**What a root is**: its entry, for a free one, and for a bound one a declaration at its slot's
    type. -/
def entry (L : Tree) : Root → Option Entry
  | ⟨p, .free n⟩ => (L.at p).bind fun ℓ => ℓ.entries[n]?
  | ⟨p, .bnd d⟩ => (L.at p).bind fun ℓ => (ℓ.slots.lookup d).map .decl

/-- The witness is opened, where it lives. -/
def Opened (L : Tree) (y : VarSymb) : Prop := ∃ ℓ, L.at y.pos = some ℓ ∧ y ∈ ℓ.opened

/-- ⭐**The type of an address**, where it denotes a value: a declared root, an opened witness root,
    a component, a necessary object's value one move away, and a possible object's content there if
    it is opened. -/
def Ref (L : Tree) : VarSymb → VarType → Prop
  | .root r, T => L.entry r = some (.decl T) ∨ (L.entry r = some (.wit T) ∧ L.Opened (.root r))
  | .step v .fst, T => ∃ B, Ref L v (.VTypeProd T B)
  | .step v .snd, T => ∃ A, Ref L v (.VTypeProd A T)
  | .step v (.box l), T => Ref L v (.VTypeBox T) ∧ L.Arrow v.pos l
  | .step v (.dia l), T => Ref L v (.VTypeDia T) ∧ L.Arrow v.pos l ∧ L.Opened (.step v (.dia l))

/-- ⭐**The witnesses**, with their content types: witness roots, and possible objects' contents one
    move away (opened or not). -/
def Wit (L : Tree) : VarSymb → VarType → Prop
  | .root r, X => L.entry r = some (.wit X)
  | .step v (.dia l), X => L.Ref v (.VTypeDia X) ∧ L.Arrow v.pos l
  | .step _ _, _ => False

/-- ⭐**An opened witness is a value.** -/
theorem Wit.ref {L : Tree} : ∀ {y : VarSymb} {X : VarType}, L.Wit y X → L.Opened y → L.Ref y X
  | .root _, _, h, ho => Or.inr ⟨h, ho⟩
  | .step _ (.dia _), _, h, ho => ⟨h.1, h.2, ho⟩

/-- Every position of a typed address is in the tree. -/
theorem Ref.all {L : Tree} : ∀ {v : VarSymb} {T : VarType}, L.Ref v T → v.All L.Has
  | .root ⟨p, .free n⟩, T, h => by
      have : (L.at p).bind (fun ℓ => ℓ.entries[n]?) ≠ none := fun e => by
        rcases h with h | ⟨h, -⟩ <;> cases e.symm.trans h
      cases hℓ : L.at p with
      | none => rw [hℓ] at this; exact absurd rfl this
      | some ℓ => exact ⟨ℓ, hℓ⟩
  | .root ⟨p, .bnd d⟩, T, h => by
      have : (L.at p).bind (fun ℓ => (ℓ.slots.lookup d).map Entry.decl) ≠ none := fun e => by
        rcases h with h | ⟨h, -⟩ <;> cases e.symm.trans h
      cases hℓ : L.at p with
      | none => rw [hℓ] at this; exact absurd rfl this
      | some ℓ => exact ⟨ℓ, hℓ⟩
  | .step v .fst, _, ⟨_, h⟩ => ⟨Ref.all h, (Ref.all h).pos⟩
  | .step v .snd, _, ⟨_, h⟩ => ⟨Ref.all h, (Ref.all h).pos⟩
  | .step v (.box _), _, h => ⟨Ref.all h.1, h.2.has.2⟩
  | .step v (.dia _), _, h => ⟨Ref.all h.1, h.2.1.has.2⟩

theorem Wit.all {L : Tree} : ∀ {y : VarSymb} {X : VarType}, L.Wit y X → y.All L.Has
  | .root ⟨p, .free n⟩, _, h => by
      cases hℓ : L.at p with
      | none =>
          have h : (L.at p).bind (fun ℓ => ℓ.entries[n]?) = _ := h
          rw [hℓ] at h; cases h
      | some ℓ => exact ⟨ℓ, hℓ⟩
  | .root ⟨p, .bnd d⟩, _, h => by
      cases hℓ : L.at p with
      | none =>
          have h : (L.at p).bind (fun ℓ => (ℓ.slots.lookup d).map Entry.decl) = _ := h
          rw [hℓ] at h; cases h
      | some ℓ => exact ⟨ℓ, hℓ⟩
  | .step _ (.dia _), _, h => ⟨h.1.all, h.2.has.2⟩

/-- ⭐**An address has one type.** -/
theorem Ref.unique {L : Tree} : ∀ {v : VarSymb} {T T' : VarType}, L.Ref v T → L.Ref v T' → T = T'
  | .root _, _, _, h, h' => by
      rcases h with h | ⟨h, -⟩ <;> rcases h' with h' | ⟨h', -⟩ <;> cases h.symm.trans h' <;> rfl
  | .step v .fst, _, _, ⟨_, h⟩, ⟨_, h'⟩ => by cases Ref.unique h h'; rfl
  | .step v .snd, _, _, ⟨_, h⟩, ⟨_, h'⟩ => by cases Ref.unique h h'; rfl
  | .step v (.box _), _, _, h, h' => by cases Ref.unique h.1 h'.1; rfl
  | .step v (.dia _), _, _, h, h' => by cases Ref.unique h.1 h'.1; rfl

theorem Wit.unique {L : Tree} : ∀ {y : VarSymb} {X X' : VarType}, L.Wit y X → L.Wit y X' → X = X'
  | .root _, _, _, h, h' => by cases Eq.symm (Eq.trans (Eq.symm h) h'); rfl
  | .step _ (.dia _), _, _, h, h' => by cases h.1.unique h'.1; rfl

/-- The type of an opened witness is its content's. -/
theorem Wit.unique_ref {L : Tree} : ∀ {y : VarSymb} {X T : VarType}, L.Wit y X → L.Ref y T → X = T
  | .root _, _, _, h, h' => by
      rcases h' with h' | ⟨h', -⟩
      · cases Eq.trans (Eq.symm h) h'
      · cases Eq.trans (Eq.symm h) h'; rfl
  | .step _ (.dia _), _, _, h, h' => by cases h.1.unique h'.1; rfl

/-! ### Inclusion -/

theorem Le.entry {L L' : Tree} (h : L.Le L') {r : Root} {e : Entry} (hr : L.entry r = some e) :
    L'.entry r = some e := by
  obtain ⟨p, n | d⟩ := r
  · simp only [Tree.entry] at hr ⊢
    cases hℓ : L.at p with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hle⟩ := h p ℓ hℓ
        rw [hℓ']
        obtain ⟨t, ht⟩ := hle.entries
        simp only [Option.bind_some] at hr ⊢
        rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1, hr]
  · simp only [Tree.entry] at hr ⊢
    cases hℓ : L.at p with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hle⟩ := h p ℓ hℓ
        rw [hℓ']
        simp only [Option.bind_some] at hr ⊢
        cases hd : ℓ.slots.lookup d with
        | none => rw [hd] at hr; cases hr
        | some T => rw [hd] at hr; rw [hle.slots d T hd]; exact hr

theorem Le.opened {L L' : Tree} (h : L.Le L') {y : VarSymb} (hy : L.Opened y) : L'.Opened y :=
  hy.elim fun ℓ hℓ => (h _ ℓ hℓ.1).imp fun _ h => ⟨h.1, h.2.opened y hℓ.2⟩

theorem Le.arrow {L L' : Tree} (h : L.Le L') {p q : Pos} (ha : L.Arrow p q) : L'.Arrow p q :=
  h.sk.arrow ha

/-- ⭐**The lookup is monotone.** -/
theorem Le.ref {L L' : Tree} (h : L.Le L') : ∀ {v : VarSymb} {T : VarType}, L.Ref v T → L'.Ref v T
  | .root _, _, hv => hv.imp h.entry fun hv => ⟨h.entry hv.1, h.opened hv.2⟩
  | .step _ .fst, _, hv => hv.imp fun _ => h.ref
  | .step _ .snd, _, hv => hv.imp fun _ => h.ref
  | .step _ (.box _), _, hv => ⟨h.ref hv.1, h.arrow hv.2⟩
  | .step _ (.dia _), _, hv => ⟨h.ref hv.1, h.arrow hv.2.1, h.opened hv.2.2⟩

theorem Le.wit {L L' : Tree} (h : L.Le L') : ∀ {y : VarSymb} {X : VarType}, L.Wit y X → L'.Wit y X
  | .root _, _, hy => h.entry hy
  | .step _ (.dia _), _, hy => ⟨h.ref hy.1, h.arrow hy.2⟩

end Tree

end V13
