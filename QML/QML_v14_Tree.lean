import QML.QML_v14_Symbols

/-!
# QML v14 — trees of layers, moves, and the typing of addresses and types

As V13's `QML_v13_Tree`, with V14's types.  A **layer** stores what is new at it: its entries (free
roots, at raw types), its bound slots, and the possible contents opened at it.  There are no witness
roots: a possible content is always an address `x.dia t` (`docs/v14-plan.md` §2.3).  A **tree**
gives a layer to finitely many positions.

* ⭐**Moves** (`Tree.Arrow`): copied from V13.  Up a branch always; the axioms close it.  A frozen
  layer (a term's own `ν`) is moved into and not out of.
* ⭐**Addresses** (`Tree.Ref`): typed by following their steps from the root.  `app l` needs a move
  from where the family is held to `l`, and opens the body there; `dia l` needs a move and the
  content opened.
* ⭐**Types** (`Tree.WfTy`): well formed at a position.  `ν.B` opens `B` at a new branch of the
  position, which stays where it is (ν keeps the focus); `@t A` needs a move to `t`, and `A` is
  formed there; `◇A` opens its content type at a new branch and forms it there.  The new branch
  is every fresh one (cofinite, as locally nameless binders usually are), so well-formedness
  survives a growing tree by a plain induction (`Tree.WfTy.mono`), and trees can carry it.
-/

namespace V14

set_option linter.unusedSectionVars false

/-! ## Layers -/

/-- ⭐**A layer**: what is new at it. -/
structure Layer where
  /-- Its free roots' types, oldest first (`Name.free n` is the `n`th). -/
  entries : List Ty := []
  /-- Its bound slots in scope: binder depth and type. -/
  slots : List (ℕ × Ty) := []
  /-- The possible contents opened at it. -/
  opened : List Addr := []
  /-- Opened by a term's own `ν`. -/
  frozen : Bool := false
deriving DecidableEq

/-- A new layer. -/
def Layer.new (f : Bool) : Layer := { frozen := f }

/-- ⭐**A layer included in another**: entries extended at the end, slots and openings kept.  A
    frozen layer may be included in one that is not. -/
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
def Layer.addE (T : Ty) (ℓ : Layer) : Layer := { ℓ with entries := ℓ.entries ++ [T] }

/-- A slot, newest first (it shadows). -/
def Layer.bindF (d : ℕ) (T : Ty) (ℓ : Layer) : Layer := { ℓ with slots := (d, T) :: ℓ.slots }

/-- An opened content. -/
def Layer.openF (y : Addr) (ℓ : Layer) : Layer := { ℓ with opened := ℓ.opened ++ [y] }

theorem Layer.le_addE (T : Ty) (ℓ : Layer) : ℓ.Le (ℓ.addE T) :=
  ⟨List.prefix_append _ _, fun _ _ h => h, fun _ h => h, fun h => h⟩

theorem Layer.le_openF (y : Addr) (ℓ : Layer) : ℓ.Le (ℓ.openF y) :=
  ⟨List.prefix_refl _, fun _ _ h => h, fun _ h => List.mem_append_left _ h, fun h => h⟩

theorem Layer.Le.openF {ℓ ℓ' : Layer} (h : ℓ.Le ℓ') (y : Addr) : (ℓ.openF y).Le (ℓ'.openF y) :=
  ⟨h.entries, h.slots, fun z hz => by
    simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz ⊢
    exact hz.imp_left (h.opened z), h.frozen⟩

theorem Layer.Le.bindF {ℓ ℓ' : Layer} (h : ℓ.Le ℓ') (d : ℕ) (T : Ty) :
    (ℓ.bindF d T).Le (ℓ'.bindF d T) :=
  ⟨h.entries, fun d' T' hd => by
    simp only [Layer.bindF, List.lookup_cons] at hd ⊢
    split at hd
    · exact hd
    · exact h.slots d' T' hd, h.opened, h.frozen⟩

theorem lookup_some_mem {e : ℕ} {U : Ty} :
    ∀ {l : List (ℕ × Ty)}, l.lookup e = some U → ∃ p ∈ l, p.1 = e
  | [], h => by cases h
  | (k, b) :: l, h => by
      simp only [List.lookup_cons] at h
      split at h
      · rename_i hb
        exact ⟨(k, b), List.mem_cons_self, (of_decide_eq_true hb).symm⟩
      · obtain ⟨p, hp, he⟩ := lookup_some_mem h
        exact ⟨p, List.mem_cons_of_mem _ hp, he⟩

/-- ⭐**A fresh slot adds to a layer.** -/
theorem Layer.le_bindF {d : ℕ} {ℓ : Layer} (h : ∀ s ∈ ℓ.slots, s.1 < d) (T : Ty) :
    ℓ.Le (ℓ.bindF d T) := by
  refine ⟨List.prefix_refl _, fun e U he => ?_, fun _ h => h, fun h => h⟩
  simp only [Layer.bindF, List.lookup_cons]
  split
  · rename_i hb
    obtain ⟨p, hp, rfl⟩ := lookup_some_mem he
    exact absurd (of_decide_eq_true hb) (Nat.ne_of_lt (h p hp))
  · exact he

theorem Layer.new_le (f : Bool) {ℓ : Layer} (h : f = false → ℓ.frozen = false) :
    (Layer.new f).Le ℓ :=
  ⟨List.nil_prefix, fun _ _ h => (by cases h), fun _ h => (by cases h), h⟩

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
theorem le_modify {f : Layer → Layer} {L : Tree} {p : Pos}
    (hf : ∀ ℓ, L.at p = some ℓ → ℓ.Le (f ℓ)) : L.Le (L.modify f p) := fun q ℓ hq => by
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

/-- A new layer at `p`. -/
def add (L : Tree) (p : Pos) (f : Bool) : Tree := (p, Layer.new f) :: L

theorem at_add (L : Tree) (p : Pos) (f : Bool) (q : Pos) :
    (L.add p f).at q = if q = p then some (Layer.new f) else L.at q := rfl

theorem le_add {L : Tree} {p : Pos} (hp : ¬ L.Has p) (f : Bool) : L.Le (L.add p f) :=
  fun q ℓ hq => ⟨ℓ, by rw [at_add, if_neg (fun e : q = p => hp ⟨ℓ, e ▸ hq⟩)]; exact hq, .refl ℓ⟩

theorem has_add {L : Tree} {p : Pos} {f : Bool} {q : Pos} (h : (L.add p f).Has q) :
    q = p ∨ L.Has q := by
  obtain ⟨ℓ, h⟩ := h
  rw [at_add] at h
  split_ifs at h with e
  · exact Or.inl e
  · exact Or.inr ⟨ℓ, h⟩

theorem Le.add {L L' : Tree} (h : L.Le L') (p : Pos) {f f' : Bool}
    (hf : f = false → f' = false) : (L.add p f).Le (L'.add p f') := fun q ℓ hq => by
  rw [at_add] at hq ⊢
  split_ifs at hq ⊢
  · cases hq
    exact ⟨_, rfl, Layer.new_le f hf⟩
  · exact h q ℓ hq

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

/-- ⭐**The value pairs of an axiom** (plan §7.2m): where the `box`/`dia` maps of K, T and B
    read, each gated by its axiom, as the weak laws are: any move (K), the loop at a place (T),
    a move and its converse (B).  D's pair is existential, never one of the tree (`ser`); 4 and 5
    have lifts instead (`LiftK`), so no value pairs. -/
def ArrowK (L : Tree) : Kind → Pos → Pos → Prop
  | .edge, p, q => L.Arrow p q
  | .loop, p, q => ModalSys.T = true ∧ p = q ∧ L.Arrow p p
  | .conv, p, q => ModalSys.B = true ∧ L.Arrow p q ∧ L.Arrow q p
  | .ser, _, _ => False
  | .comp, _, _ => False
  | .eucl, _, _ => False

/-- A value pair is a move. -/
theorem ArrowK.arrow {L : Tree} : ∀ {k : Kind} {p q : Pos}, L.ArrowK k p q → L.Arrow p q
  | .edge, _, _, h => h
  | .loop, _, _, ⟨_, rfl, h⟩ => h
  | .conv, _, _, h => h.2.1

/-- ⭐**A map of positions that sends moves to moves sends value pairs to value pairs.** -/
theorem ArrowK.map {L L' : Tree} {ρ : Pos → Pos}
    (hm : ∀ {p q : Pos}, L.Arrow p q → L'.Arrow (ρ p) (ρ q)) :
    ∀ {k : Kind} {p q : Pos}, L.ArrowK k p q → L'.ArrowK k (ρ p) (ρ q)
  | .edge, _, _, h => hm h
  | .loop, _, _, ⟨hT, rfl, h⟩ => ⟨hT, rfl, hm h⟩
  | .conv, _, _, ⟨hB, h₁, h₂⟩ => ⟨hB, hm h₁, hm h₂⟩

theorem Sk.arrowK {L L' : Tree} (h : L.Sk L') {k : Kind} {p q : Pos} (ha : L.ArrowK k p q) :
    L'.ArrowK k p q :=
  ArrowK.map (ρ := fun p => p) h.arrow ha

/-- ⭐**The lift pairs of an axiom** (plan §7.2j, §7.2m): where the lifts of 4 and 5 read,
    gated by the axiom: `q`'s successors are `p`'s, by composite arrows (4, `p → q`) or by
    Euclidean ones (5, `q → p`).  K, T and B have value pairs instead (`ArrowK`). -/
def LiftK (L : Tree) : Kind → Pos → Pos → Prop
  | .comp, p, q => ModalSys.Four = true ∧ L.Arrow p q
  | .eucl, p, q => ModalSys.Five = true ∧ L.Arrow q p
  | .edge, _, _ => False
  | .loop, _, _ => False
  | .conv, _, _ => False
  | .ser, _, _ => False

theorem LiftK.has {L : Tree} : ∀ {k : Kind} {p q : Pos}, L.LiftK k p q → L.Has q
  | .comp, _, _, h => h.2.has.2
  | .eucl, _, _, h => h.2.has.1

/-- ⭐**A lift pair's second place's successors are the first's.** -/
theorem LiftK.succ {L : Tree} : ∀ {k : Kind} {p q c : Pos}, L.Free p → L.LiftK k p q →
    L.Arrow q c → L.Arrow p c
  | .comp, _, _, _, _, ⟨h4, h⟩, hc => .trans h4 h hc
  | .eucl, _, _, _, hf, ⟨h5, h⟩, hc => .eucl h5 hf h hc

/-- A map of positions that sends moves to moves sends lift pairs to lift pairs. -/
theorem LiftK.map {L L' : Tree} {ρ : Pos → Pos}
    (hm : ∀ {p q : Pos}, L.Arrow p q → L'.Arrow (ρ p) (ρ q)) :
    ∀ {k : Kind} {p q : Pos}, L.LiftK k p q → L'.LiftK k (ρ p) (ρ q)
  | .comp, _, _, ⟨h4, h⟩ => ⟨h4, hm h⟩
  | .eucl, _, _, ⟨h5, h⟩ => ⟨h5, hm h⟩

theorem Sk.liftK {L L' : Tree} (h : L.Sk L') {k : Kind} {p q : Pos} (ha : L.LiftK k p q) :
    L'.LiftK k p q :=
  LiftK.map (ρ := fun p => p) h.arrow ha

/-- A move between world references: both free. -/
def ArrowW (L : Tree) : WRef → WRef → Prop
  | .free p, .free q => L.Arrow p q
  | _, _ => False

/-! ## Typing addresses -/

/-- ⭐**What a root is**: its type, for a free root its entry, for a bound one its slot. -/
def entry (L : Tree) : Root → Option Ty
  | ⟨p, .free n⟩ => (L.at p).bind fun ℓ => ℓ.entries[n]?
  | ⟨p, .bnd d⟩ => (L.at p).bind fun ℓ => ℓ.slots.lookup d

/-- The possible content is opened, where it lives. -/
def Opened (L : Tree) (y : Addr) : Prop :=
  ∃ p ℓ, y.pos = .free p ∧ L.at p = some ℓ ∧ y ∈ ℓ.opened

/-- ⭐**The type of an address**, where it denotes a value.  A `ν`-family applied at `l` (one move
    from where it is held) gives its body opened at `l`; a possible content is a value where it is
    opened. -/
def Ref (L : Tree) : Addr → Ty → Prop
  | .root r, T => L.entry r = some T
  | .step v .fst, T => ∃ B, Ref L v (.prod T B)
  | .step v .snd, T => ∃ A, Ref L v (.prod A T)
  | .step v (.app (.free l)), T => ∃ B, Ref L v (.nu B) ∧ L.ArrowW v.pos (.free l) ∧ T = B.inst 0 l
  | .step _ (.app (.bnd _)), _ => False
  | .step v (.at u), T => Ref L v (.at u T)
  | .step v (.dia (.free u)), T => ∃ A, Ref L v (.dia A) ∧ L.ArrowW v.pos (.free u) ∧
      T = A.inst 0 u ∧ L.Opened (.step v (.dia (.free u)))
  | .step _ (.dia (.bnd _)), _ => False

/-- ⭐**The possible contents**, with their types: a possible object's content one move away (opened
    or not).  There are no witness roots. -/
def Wit (L : Tree) : Addr → Ty → Prop
  | .step v (.dia (.free u)), X => ∃ A, L.Ref v (.dia A) ∧ L.ArrowW v.pos (.free u) ∧
      X = A.inst 0 u
  | _, _ => False

/-- ⭐**An opened content is a value.** -/
theorem Wit.ref {L : Tree} : ∀ {y : Addr} {X : Ty}, L.Wit y X → L.Opened y → L.Ref y X
  | .step _ (.dia (.free _)), _, ⟨A, h₁, h₂, h₃⟩, ho => ⟨A, h₁, h₂, h₃, ho⟩
  | .step _ (.dia (.bnd _)), _, h, _ => h.elim
  | .root _, _, h, _ => h.elim
  | .step _ .fst, _, h, _ => h.elim
  | .step _ .snd, _, h, _ => h.elim
  | .step _ (.app _), _, h, _ => h.elim
  | .step _ (.at _), _, h, _ => h.elim

/-- A possible content that is a value is opened. -/
theorem Wit.opened_of_ref {L : Tree} :
    ∀ {y : Addr} {X T : Ty}, L.Wit y X → L.Ref y T → L.Opened y
  | .step _ (.dia (.free _)), _, _, _, ⟨_, _, _, _, ho⟩ => ho
  | .step _ (.dia (.bnd _)), _, _, h, _ => h.elim
  | .root _, _, _, h, _ => h.elim
  | .step _ .fst, _, _, h, _ => h.elim
  | .step _ .snd, _, _, h, _ => h.elim
  | .step _ (.app _), _, _, h, _ => h.elim
  | .step _ (.at _), _, _, h, _ => h.elim

/-- Open a possible content where it lives. -/
def openW (L : Tree) (y : Addr) : Tree :=
  match y.pos with
  | .free q => L.modify (Layer.openF y) q
  | .bnd _ => L

/-! ## Typing types -/

/-- A fresh branch number: no position of the tree goes through it. -/
def FreshB (L : Tree) (b : ℕ) : Prop := ∀ q, L.Has q → b ∉ q

/-- ⭐**A well-formed type at a position.**  `ν.B` is formed at a new branch of the position,
    which stays where it is: `B` opened there is well formed at the position, for every fresh
    branch; `@t A` needs a move to `t` and forms `A` there; `◇A` opens its content type at a new
    branch and forms it there, for every fresh branch.  Introductions close, so the fresh branch
    is gone from the type by construction; eliminations open.  The new branch may be frozen or
    not: a formula's `ν` opens a thawed one, a term's own `ν` a frozen one, and a type must make
    sense at both (they differ only under B and 5, whose return arrows need a thawed branch), so
    that every address is a term by η-expansion. -/
inductive WfTy : Tree → Pos → Ty → Prop
  | base {L : Tree} {p : Pos} : WfTy L p .base
  | unit {L : Tree} {p : Pos} : WfTy L p .unit
  | prod {L : Tree} {p : Pos} {A B : Ty} : WfTy L p A → WfTy L p B → WfTy L p (.prod A B)
  | nu {L : Tree} {p : Pos} {B : Ty} :
      (∀ b, L.FreshB b → ∀ f, WfTy (L.add (b :: p) f) p (B.inst 0 (b :: p))) →
        WfTy L p (.nu B)
  | «at» {L : Tree} {p t : Pos} {A : Ty} :
      L.Arrow p t → WfTy L t A → WfTy L p (.at (.free t) A)
  | dia {L : Tree} {p : Pos} {A : Ty} :
      (∀ b, L.FreshB b → ∀ f, WfTy (L.add (b :: p) f) (b :: p) (A.inst 0 (b :: p))) →
        WfTy L p (.dia A)

/-- The moves between references of a tree with the same positions and no fewer free ones. -/
theorem ArrowW.sk {L L' : Tree} (h : L.Sk L') :
    ∀ {a b : WRef}, L.ArrowW a b → L'.ArrowW a b
  | .free _, .free _, ha => h.arrow ha
  | .free _, .bnd _, ha => ha.elim
  | .bnd _, _, ha => ha.elim

/-- A layer added to both of two trees with the same positions. -/
theorem Sk.add {L L' : Tree} (h : L.Sk L') (c : Pos) (f : Bool) :
    (L.add c f).Sk (L'.add c f) := by
  refine ⟨fun q hq => ?_, fun q ⟨ℓ, hq, hf⟩ => ?_⟩
  · rcases Tree.has_add hq with rfl | hq
    · exact ⟨_, if_pos rfl⟩
    · by_cases e : q = c
      · subst e; exact ⟨_, if_pos rfl⟩
      obtain ⟨ℓ', h'⟩ := h.has q hq
      exact ⟨ℓ', by rw [Tree.at_add, if_neg e]; exact h'⟩
  · refine show ∃ ℓ', (L'.add c f).at q = some ℓ' ∧ ℓ'.frozen = false from ?_
    rw [Tree.at_add] at hq ⊢
    split_ifs at hq ⊢ with e
    · exact ⟨_, rfl, Option.some.inj hq ▸ hf⟩
    · exact h.free q ⟨ℓ, hq, hf⟩

/-- A free position of a tree with a frozen layer added is one of the tree's. -/
theorem free_of_add {L : Tree} {c q : Pos} (h : (L.add c true).Free q) :
    q ≠ c ∧ L.Free q := by
  obtain ⟨ℓ, hq, hf⟩ := h
  change (if q = c then some (Layer.new true) else L.at q) = some ℓ at hq
  split_ifs at hq with e
  · cases hq
    exact absurd hf (by decide)
  · exact ⟨e, ℓ, hq, hf⟩

/-- A held position is listed. -/
theorem mem_of_has : ∀ {L : Tree} {p : Pos}, L.Has p → p ∈ L.map Prod.fst
  | [], _, ⟨_, h⟩ => by cases h
  | (q, _) :: L, p, ⟨ℓ, h⟩ => by
      change (if p = q then _ else _) = _ at h
      split_ifs at h with e
      · exact e ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Tree.mem_of_has ⟨ℓ, h⟩)

/-- A type well formed in a tree is so in any with the same positions. -/
theorem WfTy.of_sk {L : Tree} {p : Pos} {A : Ty} (hA : L.WfTy p A) :
    ∀ {L' : Tree}, L.Sk L' → L'.WfTy p A := by
  induction hA with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ => intro _ h; exact .prod (ih₁ h) (ih₂ h)
  | nu _ ih =>
    intro _ h
    exact .nu fun b hb f => ih b (fun q hq => hb q (h.has q hq)) f
      (h.add _ f)
  | «at» ha _ ih => intro _ h; exact .at (h.arrow ha) (ih h)
  | dia _ ih =>
    intro _ h
    exact .dia fun b hb f => ih b (fun q hq => hb q (h.has q hq)) f
      (h.add _ f)

end Tree

end V14
