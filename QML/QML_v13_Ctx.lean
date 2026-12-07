import QML.QML_v13_Tree

/-!
# QML v13 — contexts: a place in a tree, and the route there

Spec §5.17.  Two kinds of context:
* ⭐a **view** (`View`): a tree and a position in it, the **focus**.  It is what a term needs.
* ⭐a **context** (`Ctx`): a view with the positions visited before, the last one first (`past`).  It
  is what a formula needs: `⇑` undoes the last move.  Names belong to the tree, the route to the
  context.

The formers' contexts:
* `□` moves up a new branch at the focus (`push`), and nothing is dropped.  The branch is numbered
  by how many the context has opened (`bd`), so it is new.  A term's own `□` freezes its layer.
* `⇑` goes back to where the last move came from (`Ctx.down`).
* a binder adds a slot at the focus (`bind`), named by the next bound name (`sd`).  The next bound
  name is **the tree's** (`Tree.nextSlot`: one more than every slot), not stored, so two contexts
  on one tree agree on it, and α-equivalent formulas are identical (bound names are levels).
* `◇⁰` opens a witness at the focus (`openW`).

Contexts are **well formed by construction**: their branches are numbered below `bd` and their slots
below `sd`, whatever is opened is a witness of its layer, and the focus and the past are in the
tree.

**Inclusion** (`Le`): the same place in a larger tree, and for contexts possibly a longer past.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Well-formed trees -/

/-- ⭐**A well-formed tree**, with `bd` the number of branches that `□`s have opened. -/
structure Tree.Good (L : Tree) (bd : ℕ) : Prop where
  boxes : ∀ p, L.Has p → ∀ d ∈ p, d < bd
  opened : ∀ (p : Pos) (ℓ : Layer), L.at p = some ℓ → ∀ y ∈ ℓ.opened, y.pos = p ∧ ∃ X, L.Wit y X

/-- Every slot's depth is below `d`: what makes a slot at `d` new. -/
def Tree.SlotsBelow (L : Tree) (d : ℕ) : Prop :=
  ∀ (p : Pos) (ℓ : Layer), L.at p = some ℓ → ∀ s ∈ ℓ.slots, s.1 < d

theorem Tree.Good.wit {L : Tree} {bd : ℕ} (h : L.Good bd) {y : VarSymb} (hy : L.Opened y) :
    ∃ X, L.Wit y X := hy.elim fun ℓ hℓ => (h.opened _ ℓ hℓ.1 y hℓ.2).2

/-- A tree with one layer grown, whose new openings are witnesses there. -/
theorem Tree.Good.modify {L : Tree} {bd : ℕ} (h : L.Good bd) {f : Layer → Layer} {p : Pos}
    (hf : ∀ ℓ, L.at p = some ℓ → ℓ.Le (f ℓ))
    (ho : ∀ ℓ, ∀ y ∈ (f ℓ).opened, y ∈ ℓ.opened ∨ y.pos = p ∧ ∃ X, L.Wit y X) :
    (L.modify f p).Good bd := by
  have hle := Tree.le_modify hf
  refine ⟨fun q ⟨ℓ, hq⟩ => ?_, fun q ℓ hq y hy => ?_⟩
  · rw [Tree.at_modify] at hq
    split_ifs at hq with e
    · subst e
      cases hℓ : L.at q with
      | none => rw [hℓ] at hq; cases hq
      | some ℓ₀ => exact h.boxes q ⟨ℓ₀, hℓ⟩
    · exact h.boxes q ⟨ℓ, hq⟩
  · rw [Tree.at_modify] at hq
    split_ifs at hq with e
    · subst e
      cases hℓ : L.at q with
      | none => rw [hℓ] at hq; cases hq
      | some ℓ₀ =>
          rw [hℓ] at hq
          cases hq
          rcases ho ℓ₀ y hy with hy | ⟨h₁, h₂⟩
          · exact (h.opened q ℓ₀ hℓ y hy).imp_right fun h => h.imp fun _ => hle.wit
          · exact ⟨h₁, h₂.imp fun _ => hle.wit⟩
    · exact (h.opened q ℓ hq y hy).imp_right fun h => h.imp fun _ => hle.wit

/-! ### A new layer -/

/-- A new layer at `p`. -/
def Tree.add (L : Tree) (p : Pos) (f : Bool) : Tree := (p, Layer.new f) :: L

theorem Tree.at_add (L : Tree) (p : Pos) (f : Bool) (q : Pos) :
    (L.add p f).at q = if q = p then some (Layer.new f) else L.at q := rfl

theorem Tree.le_add {L : Tree} {p : Pos} (hp : ¬ L.Has p) (f : Bool) : L.Le (L.add p f) :=
  fun q ℓ hq => ⟨ℓ, by rw [Tree.at_add, if_neg (fun e : q = p => hp ⟨ℓ, e ▸ hq⟩)]; exact hq, .refl
      ℓ⟩

theorem Tree.has_add {L : Tree} {p : Pos} {f : Bool} {q : Pos} (h : (L.add p f).Has q) :
    q = p ∨ L.Has q := by
  obtain ⟨ℓ, h⟩ := h
  rw [Tree.at_add] at h
  split_ifs at h with e
  · exact Or.inl e
  · exact Or.inr ⟨ℓ, h⟩

theorem Tree.Good.add {L : Tree} {bd bd' : ℕ} (h : L.Good bd) {p : Pos} (hp : ¬ L.Has p) (f : Bool)
    (hb : bd ≤ bd') (hbp : ∀ d ∈ p, d < bd') : (L.add p f).Good bd' := by
  refine ⟨fun q hq => ?_, fun q ℓ hq y hy => ?_⟩
  · rcases Tree.has_add hq with rfl | hq
    · exact hbp
    · exact fun d hd => Nat.lt_of_lt_of_le (h.boxes q hq d hd) hb
  · rw [Tree.at_add] at hq
    split_ifs at hq with e
    · cases hq
      cases hy
    · exact (h.opened q ℓ hq y hy).imp_right fun h => h.imp fun _ => (Tree.le_add hp f).wit

theorem Layer.new_le (f : Bool) {ℓ : Layer} (h : f = false → ℓ.frozen = false) :
    (Layer.new f).Le ℓ :=
  ⟨List.nil_prefix, fun _ _ h => (by cases h), fun _ h => (by cases h), h⟩

theorem Tree.Le.add {L L' : Tree} (h : L.Le L') (p : Pos) {f f' : Bool}
    (hf : f = false → f' = false) : (L.add p f).Le (L'.add p f') := fun q ℓ hq => by
  rw [Tree.at_add] at hq ⊢
  split_ifs at hq ⊢
  · cases hq
    exact ⟨_, rfl, Layer.new_le f hf⟩
  · exact h q ℓ hq

/-! ## Views -/

/-- ⭐**A view**: a tree and a position in it. -/
structure View where
  tree : Tree
  bd : ℕ
  focus : Pos
  good : tree.Good bd
  here : tree.Has focus

namespace View

/-- The addresses visible at the focus, with their types. -/
def Ty (V : View) (v : VarSymb) (T : VarType) : Prop := v.pos = V.focus ∧ V.tree.Ref v T

/-- The witnesses at the focus. -/
def Wit (V : View) (y : VarSymb) (X : VarType) : Prop := y.pos = V.focus ∧ V.tree.Wit y X

/-- Where the next `□` goes: a new branch at the focus. -/
abbrev new (V : View) : Pos := V.bd :: V.focus

/-- The next branch is new everywhere. -/
theorem not_has_bd (V : View) (p : Pos) : ¬ V.tree.Has (V.bd :: p) := fun h =>
  Nat.lt_irrefl _ (V.good.boxes _ h _ List.mem_cons_self)

theorem not_has_new (V : View) : ¬ V.tree.Has V.new := V.not_has_bd _

theorem ne_new {V : View} {p : Pos} (h : V.tree.Has p) : p ≠ V.new := fun e => V.not_has_new (e ▸ h)

/-- ⭐**Up a new branch at the focus**: `□`'s body, and, with the layer frozen, a term's. -/
def push (V : View) (f : Bool) : View where
  tree := V.tree.add V.new f
  bd := V.bd + 1
  focus := V.new
  good := V.good.add V.not_has_new f (Nat.le_succ _) fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (V.good.boxes _ V.here d hd)
  here := ⟨Layer.new f, if_pos rfl⟩

/-- `◇⁰_y`'s body: `y` opened at the focus. -/
def openW (V : View) (y : VarSymb) (hy : ∃ X, V.Wit y X) : View where
  tree := V.tree.modify (Layer.openF y) V.focus
  bd := V.bd
  focus := V.focus
  good := V.good.modify (fun ℓ _ => ℓ.le_openF y) fun ℓ z hz => by
    simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact Or.inl hz
    · exact hy.elim fun X hX => Or.inr ⟨hX.1, X, hX.2⟩
  here := (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has _ V.here

/-- A slot at depth `d` at the position `q` (a walk node, for `∀ⁱ`/`∃ⁱ`); the focus stays. -/
def bindAt (V : View) (q : Pos) (d : ℕ) (hd : V.tree.SlotsBelow d) (T : VarType) : View where
  tree := V.tree.modify (Layer.bindF d T) q
  bd := V.bd
  focus := V.focus
  good := V.good.modify (fun ℓ hℓ => Layer.le_bindF (hd _ ℓ hℓ) T) fun _ _ hz => Or.inl hz
  here := (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has _ V.here

/-- A slot at depth `d` at the focus. -/
abbrev bind (V : View) (d : ℕ) (hd : V.tree.SlotsBelow d) (T : VarType) : View :=
  V.bindAt V.focus d hd T

/-- A new entry at the position `q` (a free root or a witness root, named by its position); the
    focus stays. -/
def addEntryAt (V : View) (q : Pos) (e : Entry) : View where
  tree := V.tree.modify (Layer.addE e) q
  bd := V.bd
  focus := V.focus
  good := V.good.modify (fun ℓ _ => ℓ.le_addE e) fun _ _ hz => Or.inl hz
  here := (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has _ V.here

/-- A new entry at the focus (a free root or a witness root, named by its position). -/
abbrev addEntry (V : View) (e : Entry) : View := V.addEntryAt V.focus e

/-- The same tree, seen from another position. -/
def «at» (V : View) (p : Pos) (hp : V.tree.Has p) : View := ⟨V.tree, V.bd, p, V.good, hp⟩

/-- ⭐**The content, one branch up, of a possible object held in the tree**: what a possible object
    may be built on (spec D18). -/
def Poss (V : View) (y : VarSymb) (X : VarType) : Prop := (V.push true).Wit y X ∧ y.base ≠ V.new

theorem Poss.wit {V : View} {y : VarSymb} (h : ∃ X, V.Poss y X) : ∃ X, (V.push true).Wit y X :=
  h.imp fun _ h => h.1

/-- A possible object's body context: the content opened. -/
abbrev pushW (V : View) (y : VarSymb) (hy : ∃ X, V.Poss y X) : View :=
  (V.push true).openW y (Poss.wit hy)

/-! ### Inclusion -/

/-- ⭐**Inclusion**: the same place in a larger tree. -/
structure Le (V V' : View) : Prop where
  tree : V.tree.Le V'.tree
  bd : V.bd = V'.bd
  focus : V.focus = V'.focus

theorem Le.refl (V : View) : V.Le V := ⟨.refl _, rfl, rfl⟩

theorem Le.trans {V V' V'' : View} (h : V.Le V') (h' : V'.Le V'') : V.Le V'' :=
  ⟨h.tree.trans h'.tree, h.bd.trans h'.bd, h.focus.trans h'.focus⟩

theorem Le.of_eq {V V' : View} (h : V = V') : V.Le V' := h ▸ .refl _

theorem Le.ty {V V' : View} (h : V.Le V') {v : VarSymb} {T : VarType} (hv : V.Ty v T) : V'.Ty v T :=
  ⟨hv.1.trans h.focus, h.tree.ref hv.2⟩

theorem Le.wit {V V' : View} (h : V.Le V') {y : VarSymb} {X : VarType} (hy : V.Wit y X) :
    V'.Wit y X := ⟨hy.1.trans h.focus, h.tree.wit hy.2⟩

theorem Le.new {V V' : View} (h : V.Le V') : V.new = V'.new := by rw [View.new, h.bd, h.focus]

/-- ⭐**Inclusion passes into `□`**, and a frozen layer is included in one that is not. -/
theorem Le.push {V V' : View} (h : V.Le V') {f f' : Bool} (hf : f = false → f' = false) :
    (V.push f).Le (V'.push f') :=
  ⟨by change (V.tree.add V.new f).Le (V'.tree.add V'.new f'); rw [h.new]; exact h.tree.add _ hf,
    congrArg (· + 1) h.bd, h.new⟩

theorem Le.poss {V V' : View} (h : V.Le V') {y : VarSymb} {X : VarType} (hy : V.Poss y X) :
    V'.Poss y X := ⟨(h.push fun h => h).wit hy.1, h.new ▸ hy.2⟩

theorem Le.openW {V V' : View} (h : V.Le V') (y : VarSymb) (hy : ∃ X, V.Wit y X)
    (hy' : ∃ X, V'.Wit y X) : (V.openW y hy).Le (V'.openW y hy') :=
  ⟨by change (V.tree.modify _ V.focus).Le (V'.tree.modify _ V'.focus)
      rw [h.focus]; exact h.tree.modify (fun _ _ hle => hle.openF y) _, h.bd, h.focus⟩

theorem Le.bind {V V' : View} (h : V.Le V') {d d' : ℕ} (e : d = d') (hd : V.tree.SlotsBelow d)
    (hd' : V'.tree.SlotsBelow d') (T : VarType) : (V.bind d hd T).Le (V'.bind d' hd' T) :=
  ⟨by change (V.tree.modify _ V.focus).Le (V'.tree.modify _ V'.focus)
      rw [h.focus, ← e]; exact h.tree.modify (fun _ _ hle => hle.bindF d T) _, h.bd, h.focus⟩

theorem Le.pushW {V V' : View} (h : V.Le V') (y : VarSymb) (hy : ∃ X, V.Poss y X)
    (hy' : ∃ X, V'.Poss y X) : (V.pushW y hy).Le (V'.pushW y hy') :=
  (h.push fun h => h).openW y _ _

theorem le_openW (V : View) (y : VarSymb) (hy : ∃ X, V.Wit y X) : V.Le (V.openW y hy) :=
  ⟨Tree.le_modify fun ℓ _ => ℓ.le_openF y, rfl, rfl⟩

theorem le_bind (V : View) (d : ℕ) (hd : V.tree.SlotsBelow d) (T : VarType) :
    V.Le (V.bind d hd T) := ⟨Tree.le_modify fun ℓ hℓ => Layer.le_bindF (hd _ ℓ hℓ) T, rfl, rfl⟩

theorem le_addEntry (V : View) (e : Entry) : V.Le (V.addEntry e) :=
  ⟨Tree.le_modify fun ℓ _ => ℓ.le_addE e, rfl, rfl⟩

/-- Inclusion passes under a binder at another position. -/
theorem Le.bindAt {V V' : View} (h : V.Le V') {q q' : Pos} (eq : q = q') {d d' : ℕ} (e : d = d')
    (hd : V.tree.SlotsBelow d) (hd' : V'.tree.SlotsBelow d') (T : VarType) :
    (V.bindAt q d hd T).Le (V'.bindAt q' d' hd' T) :=
  ⟨by change (V.tree.modify _ q).Le (V'.tree.modify _ q')
      rw [← eq, ← e]; exact h.tree.modify (fun _ _ hle => hle.bindF d T) _, h.bd, h.focus⟩

theorem le_bindAt (V : View) (q : Pos) (d : ℕ) (hd : V.tree.SlotsBelow d) (T : VarType) :
    V.Le (V.bindAt q d hd T) := ⟨Tree.le_modify fun ℓ hℓ => Layer.le_bindF (hd _ ℓ hℓ) T, rfl, rfl⟩

theorem le_addEntryAt (V : View) (q : Pos) (e : Entry) : V.Le (V.addEntryAt q e) :=
  ⟨Tree.le_modify fun ℓ _ => ℓ.le_addE e, rfl, rfl⟩

/-- The tree of a view grows into `□`'s. -/
theorem tree_push (V : View) (f : Bool) : V.tree.Le (V.push f).tree := Tree.le_add V.not_has_new f

/-- Going up the new branch is a move. -/
theorem arrow_push (V : View) (f : Bool) : (V.push f).tree.Arrow V.focus V.new :=
  .up ((V.tree_push f).sk.has _ V.here) (V.push f).here

end View

/-! ## Walks -/

/-- ⭐**A walk to `q`**: the positions visited before it, the last one first, each one move from the
    next. -/
def Tree.Walk (L : Tree) : Pos → List Pos → Prop
  | _, [] => True
  | q, p :: P => L.Arrow p q ∧ Tree.Walk L p P

theorem Tree.Walk.sk {L L' : Tree} (h : L.Sk L') : ∀ {q : Pos} {P : List Pos}, L.Walk q P →
    L'.Walk q P
  | _, [], _ => trivial
  | _, _ :: _, hw => ⟨h.arrow hw.1, Tree.Walk.sk h hw.2⟩

theorem Tree.Walk.has {L : Tree} : ∀ {q : Pos} {P : List Pos}, L.Walk q P → ∀ p ∈ P, L.Has p
  | _, [], _, _, hp => by cases hp
  | _, _ :: _, hw, p, hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hw.1.has.1
      · exact Tree.Walk.has hw.2 p hp

/-- The walk before the last move. -/
theorem Tree.Walk.tail {L : Tree} {q : Pos} {P : List Pos} (hw : L.Walk q P) (hP : P ≠ []) :
    L.Walk (P.head hP) P.tail := by
  cases P with
  | nil => exact absurd rfl hP
  | cons p P => exact hw.2

/-! ## Contexts -/

/-- ⭐**No layer is frozen**: only a term freezes its own branch, so a context's tree never has
    one. -/
def Tree.Thawed (L : Tree) : Prop := ∀ p, L.Has p → L.Free p

theorem Tree.Thawed.add {L : Tree} (h : L.Thawed) (p : Pos) : (L.add p
    false).Thawed := fun q hq => by
  by_cases e : q = p
  · exact ⟨_, by rw [Tree.at_add, if_pos e], rfl⟩
  · obtain ⟨ℓ, hℓ, hf⟩ := h q ((Tree.has_add hq).resolve_left e)
    exact ⟨ℓ, by rw [Tree.at_add, if_neg e]; exact hℓ, hf⟩

theorem Tree.Thawed.modify {L : Tree} (h : L.Thawed) {f : Layer → Layer}
    (hf : ∀ ℓ, (f ℓ).frozen = ℓ.frozen) (p : Pos) : (L.modify f p).Thawed := fun q hq =>
  (Tree.sk_modify f hf L p).1.free q (h q ((Tree.sk_modify f hf L p).2.has q hq))

/-! ## The next bound name -/

/-- One more than every slot's depth in a list, on top of `m`. -/
def Layer.slotTop (ss : List (ℕ × VarType)) (m : ℕ) : ℕ := ss.foldr (fun s k => max (s.1 + 1) k) m

theorem Layer.le_slotTop : ∀ (ss : List (ℕ × VarType)) (m : ℕ), m ≤ Layer.slotTop ss m
  | [], _ => Nat.le_refl _
  | _ :: ss, m => Nat.le_trans (Layer.le_slotTop ss m) (Nat.le_max_right _ _)

theorem Layer.lt_slotTop : ∀ {ss : List (ℕ × VarType)} (m : ℕ) {s : ℕ × VarType}, s ∈ ss →
    s.1 < Layer.slotTop ss m
  | _ :: ss, m, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (Layer.lt_slotTop m hs) (Nat.le_max_right _ _)

theorem Layer.slotTop_max : ∀ (ss : List (ℕ × VarType)) (a m : ℕ),
    Layer.slotTop ss (max a m) = max a (Layer.slotTop ss m)
  | [], _, _ => rfl
  | s :: ss, a, m => by
      change max (s.1 + 1) (Layer.slotTop ss (max a m)) = max a (max (s.1 + 1) _)
      rw [Layer.slotTop_max ss a m, ← Nat.max_assoc, Nat.max_comm (s.1 + 1) a, Nat.max_assoc]
      rfl

/-- ⭐**The next bound name**: one more than every bound slot of the tree (`0` if there is
    none).  A binder names its slot by it, so it is not stored: contexts on one tree agree. -/
def Tree.nextSlot : Tree → ℕ
  | [] => 0
  | (_, ℓ) :: L => Layer.slotTop ℓ.slots (Tree.nextSlot L)

theorem Tree.slotsBelow_nextSlot : ∀ L : Tree, L.SlotsBelow L.nextSlot
  | [], _, _, hp, _, _ => by cases hp
  | (q, ℓ') :: L, p, ℓ, hp, s, hs => by
      simp only [Tree.at] at hp
      split_ifs at hp
      · cases hp
        exact Layer.lt_slotTop _ hs
      · exact Nat.lt_of_lt_of_le (Tree.slotsBelow_nextSlot L p ℓ hp s hs)
          (Layer.le_slotTop _ _)

/-- A change that keeps the slots keeps the next bound name. -/
theorem Tree.nextSlot_modify {f : Layer → Layer} (hf : ∀ ℓ, (f ℓ).slots = ℓ.slots) :
    ∀ (L : Tree) (p : Pos), (L.modify f p).nextSlot = L.nextSlot
  | [], _ => rfl
  | (q, ℓ) :: L, p => by
      simp only [Tree.modify]
      split_ifs
      · simp only [Tree.nextSlot, hf]
      · simp only [Tree.nextSlot, Tree.nextSlot_modify hf L p]

/-- A binder at a position of the tree. -/
theorem Tree.nextSlot_bindF (d : ℕ) (T : VarType) :
    ∀ (L : Tree) (p : Pos), Tree.Has L p →
      (L.modify (Layer.bindF d T) p).nextSlot = max (d + 1) L.nextSlot
  | [], _, hp => by obtain ⟨_, hp⟩ := hp; cases hp
  | (q, ℓ) :: L, p, hp => by
      simp only [Tree.modify]
      split_ifs with e
      · rfl
      · have hp' : Tree.Has L p := by
          obtain ⟨ℓ', h⟩ := hp
          simp only [Tree.at, if_neg e] at h
          exact ⟨ℓ', h⟩
        change Layer.slotTop ℓ.slots _ = max (d + 1) (Layer.slotTop ℓ.slots _)
        rw [Tree.nextSlot_bindF d T L p hp', Layer.slotTop_max]

/-- ⭐**A context**: a view, and the walk there: the positions visited before, the last one first,
    each one move from the next.  Its tree has no frozen layer.  The next bound name is the tree's
    (`Ctx.sd`). -/
structure Ctx extends View where
  past : List Pos
  walk : tree.Walk focus past
  thawed : tree.Thawed

namespace Ctx

/-- ⭐**The next bound name**, the binders in scope: the tree's. -/
def sd (Γ : Ctx) : ℕ := Γ.tree.nextSlot

theorem slots (Γ : Ctx) : Γ.tree.SlotsBelow Γ.sd := Tree.slotsBelow_nextSlot _

theorem visited (Γ : Ctx) : ∀ p ∈ Γ.past, Γ.tree.Has p := Γ.walk.has

theorem walk_modify {L : Tree} {f : Layer → Layer} (hf : ∀ ℓ, (f ℓ).frozen = ℓ.frozen) {p q : Pos}
    {P : List Pos} (h : L.Walk q P) : (L.modify f p).Walk q P := h.sk (Tree.sk_modify f hf L p).1

/-- ⭐**`□`'s body**: up a new branch at the focus. -/
def push (Γ : Ctx) : Ctx where
  toView := Γ.toView.push false
  past := Γ.focus :: Γ.past
  walk := ⟨Γ.toView.arrow_push false, Γ.walk.sk (Γ.toView.tree_push false).sk⟩
  thawed := Γ.thawed.add _

/-- ⭐**`⇑`'s body**: back to where the last move came from. -/
def down (Γ : Ctx) (hh : Γ.past ≠ []) : Ctx where
  toView := Γ.toView.at (Γ.past.head hh) (Γ.visited _ (List.head_mem hh))
  past := Γ.past.tail
  walk := Γ.walk.tail hh
  thawed := Γ.thawed

/-- ⭐**After a move to `l`.** -/
def go (Γ : Ctx) (l : Pos) (ha : Γ.tree.Arrow Γ.focus l) : Ctx where
  toView := Γ.toView.at l ha.has.2
  past := Γ.focus :: Γ.past
  walk := ⟨ha, Γ.walk⟩
  thawed := Γ.thawed

/-- ⭐**The walk's node `i` steps back**: `0` is the focus, `1` where the last move came from; past
    the walk's start, the focus (never used: binders ask `i ≤ past.length`). -/
def node (Γ : Ctx) (i : ℕ) : Pos := (Γ.focus :: Γ.past).getD i Γ.focus

theorem node_zero (Γ : Ctx) : Γ.node 0 = Γ.focus := rfl

theorem has_node (Γ : Ctx) (i : ℕ) : Γ.tree.Has (Γ.node i) := by
  unfold node
  rw [List.getD_eq_getElem?_getD]
  cases h : (Γ.focus :: Γ.past)[i]? with
  | none => exact Γ.here
  | some p =>
      rcases List.mem_cons.mp (List.mem_of_getElem? h) with rfl | hp
      · exact Γ.here
      · exact Γ.visited p hp

/-- The view at the walk's node `i`: the same tree, focused there. -/
abbrev nodeView (Γ : Ctx) (i : ℕ) : View := Γ.toView.at (Γ.node i) (Γ.has_node i)

/-- ⭐**A binder's body at the walk's node `i`** (`∀ⁱ`, `∃ⁱ`): a slot there, numbered tree-wide;
    the focus and the walk stay. -/
def bindAt (Γ : Ctx) (i : ℕ) (T : VarType) : Ctx where
  toView := Γ.toView.bindAt (Γ.node i) Γ.sd Γ.slots T
  past := Γ.past
  walk := walk_modify (fun _ => by rfl) Γ.walk
  thawed := Γ.thawed.modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) _

/-- A binder's body: a slot at the focus (`Γ.bindAt 0 T`, `bindAt_zero`). -/
def bind (Γ : Ctx) (T : VarType) : Ctx where
  toView := Γ.toView.bind Γ.sd Γ.slots T
  past := Γ.past
  walk := walk_modify (fun _ => by rfl) Γ.walk
  thawed := Γ.thawed.modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) _

theorem bindAt_zero (Γ : Ctx) (T : VarType) : Γ.bindAt 0 T = Γ.bind T := rfl

/-- `◇⁰_y`'s body: `y` opened at the focus. -/
def openW (Γ : Ctx) (y : VarSymb) (hy : ∃ X, Γ.Wit y X) : Ctx where
  toView := Γ.toView.openW y hy
  past := Γ.past
  walk := walk_modify (fun _ => by rfl) Γ.walk
  thawed := Γ.thawed.modify (f := Layer.openF y) (fun _ => rfl) _

/-- A new entry at the walk's node `i` (a fresh root for `∀ⁱ`-introduction, `∃ⁱ`-elimination). -/
def addEntryAt (Γ : Ctx) (i : ℕ) (e : Entry) : Ctx where
  toView := Γ.toView.addEntryAt (Γ.node i) e
  past := Γ.past
  walk := walk_modify (fun _ => by rfl) Γ.walk
  thawed := Γ.thawed.modify (f := Layer.addE e) (fun _ => rfl) _

/-- A walk node other than the focus is on the past. -/
theorem node_mem_past (Γ : Ctx) {i : ℕ} (hi : i ≤ Γ.past.length) (hpos : 0 < i) :
    Γ.node i ∈ Γ.past := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  change (Γ.focus :: Γ.past).getD (k + 1) Γ.focus ∈ Γ.past
  rw [List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : k < Γ.past.length)]
  exact List.getElem_mem _

theorem node_bindAt (Γ : Ctx) (j : ℕ) (T : VarType) (i : ℕ) : (Γ.bindAt j T).node i = Γ.node i :=
  rfl

theorem node_addEntryAt (Γ : Ctx) (j : ℕ) (e : Entry) (i : ℕ) :
    (Γ.addEntryAt j e).node i = Γ.node i := rfl

/-- A new entry at the focus (`Γ.addEntryAt 0 e`, `addEntryAt_zero`). -/
def addEntry (Γ : Ctx) (e : Entry) : Ctx where
  toView := Γ.toView.addEntry e
  past := Γ.past
  walk := walk_modify (fun _ => by rfl) Γ.walk
  thawed := Γ.thawed.modify (f := Layer.addE e) (fun _ => rfl) _

theorem addEntryAt_zero (Γ : Ctx) (e : Entry) : Γ.addEntryAt 0 e = Γ.addEntry e := rfl

/-- ⭐**A new branch at `p`**, the place and the route unchanged. -/
def grow (Γ : Ctx) (p : Pos) (hp : Γ.tree.Has p) : Ctx where
  toView := ⟨Γ.tree.add (Γ.bd :: p) false, Γ.bd + 1, Γ.focus,
    Γ.good.add (Γ.not_has_bd p) false (Nat.le_succ _) fun d hd => by
      rcases List.mem_cons.mp hd with rfl | hd
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (Γ.good.boxes p hp d hd),
    (Tree.le_add (Γ.not_has_bd p) false).sk.has _ Γ.here⟩
  past := Γ.past
  walk := Γ.walk.sk (Tree.le_add (Γ.not_has_bd p) false).sk
  thawed := Γ.thawed.add _

/-! ### The next bound name through the changes -/

theorem sd_bind (Γ : Ctx) (T : VarType) : (Γ.bind T).sd = Γ.sd + 1 :=
  (Tree.nextSlot_bindF _ T _ _ Γ.here).trans (Nat.max_eq_left (Nat.le_succ _))

theorem sd_openW (Γ : Ctx) (y : VarSymb) (hy : ∃ X, Γ.Wit y X) : (Γ.openW y hy).sd = Γ.sd :=
  Tree.nextSlot_modify (f := Layer.openF y) (fun _ => rfl) Γ.tree Γ.focus

theorem sd_addEntry (Γ : Ctx) (e : Entry) : (Γ.addEntry e).sd = Γ.sd :=
  Tree.nextSlot_modify (f := Layer.addE e) (fun _ => rfl) Γ.tree Γ.focus

theorem sd_bindAt (Γ : Ctx) (i : ℕ) (T : VarType) : (Γ.bindAt i T).sd = Γ.sd + 1 :=
  (Tree.nextSlot_bindF _ T _ _ (Γ.has_node i)).trans (Nat.max_eq_left (Nat.le_succ _))

theorem sd_addEntryAt (Γ : Ctx) (i : ℕ) (e : Entry) : (Γ.addEntryAt i e).sd = Γ.sd :=
  Tree.nextSlot_modify (f := Layer.addE e) (fun _ => rfl) Γ.tree (Γ.node i)

/-! ### Walk nodes -/

/-- An index read in a longer list with the same beginning. -/
theorem getD_of_prefix {l l' : List Pos} (h : l <+: l') {i : ℕ} (hi : i < l.length)
    (d d' : Pos) : l.getD i d = l'.getD i d' := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]
  rfl

/-- An index read through a map, in a longer list. -/
theorem getD_map_prefix {ρ : Pos → Pos} {l l' : List Pos} (h : l.map ρ <+: l') {i : ℕ}
    (hi : i < l.length) (d d' : Pos) : ρ (l.getD i d) = l'.getD i d' := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_map]; exact hi), List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

/-- Under `□`, the walk's nodes are one further back. -/
theorem node_push (Γ : Ctx) {i : ℕ} (hi : i ≤ Γ.past.length) : Γ.push.node (i + 1) = Γ.node i := by
  change (Γ.new :: Γ.focus :: Γ.past).getD (i + 1) Γ.new = (Γ.focus :: Γ.past).getD i Γ.focus
  rw [List.getD_cons_succ]
  exact getD_of_prefix (List.prefix_refl _) (Nat.lt_succ_of_le hi) _ _

/-- Under `⇑`, the walk's nodes are one nearer. -/
theorem node_down (Γ : Ctx) (hh : Γ.past ≠ []) {i : ℕ} (hi : i ≤ (Γ.down hh).past.length) :
    (Γ.down hh).node i = Γ.node (i + 1) := by
  change ((Γ.past.head hh) :: Γ.past.tail).getD i _ = (Γ.focus :: Γ.past).getD (i + 1) Γ.focus
  rw [List.getD_cons_succ, List.cons_head_tail hh]
  refine getD_of_prefix (List.prefix_refl _) ?_ _ _
  have : (Γ.down hh).past.length = Γ.past.length - 1 := List.length_tail
  have hl : 0 < Γ.past.length := List.length_pos_iff.mpr hh
  omega

/-! ### Inclusion -/

/-- ⭐**Inclusion**: the same place in a larger tree, with possibly a longer past. -/
structure Le (Γ Γ' : Ctx) : Prop where
  view : Γ.toView.Le Γ'.toView
  sd : Γ.sd = Γ'.sd
  past : Γ.past <+: Γ'.past

theorem Le.refl (Γ : Ctx) : Γ.Le Γ := ⟨.refl _, rfl, List.prefix_refl _⟩

theorem Le.trans {Γ Γ' Γ'' : Ctx} (h : Γ.Le Γ') (h' : Γ'.Le Γ'') : Γ.Le Γ'' :=
  ⟨h.view.trans h'.view, h.sd.trans h'.sd, h.past.trans h'.past⟩

theorem Le.of_eq {Γ Γ' : Ctx} (h : Γ = Γ') : Γ.Le Γ' := h ▸ .refl _

/-- ⭐**Inclusion passes into `□`.** -/
theorem Le.push {Γ Γ' : Ctx} (h : Γ.Le Γ') : Γ.push.Le Γ'.push :=
  ⟨h.view.push fun h => h, h.sd, by
    change Γ.focus :: Γ.past <+: Γ'.focus :: Γ'.past
    rw [h.view.focus]
    exact (List.prefix_cons_inj _).mpr h.past⟩

theorem Le.past_ne {Γ Γ' : Ctx} (h : Γ.Le Γ') (hh : Γ.past ≠ []) : Γ'.past ≠ [] := fun e =>
  hh (List.prefix_nil.mp (e ▸ h.past))

/-- Inclusion passes into `⇑`. -/
theorem Le.down {Γ Γ' : Ctx} (h : Γ.Le Γ') (hh : Γ.past ≠ []) (hh' : Γ'.past ≠ []) :
    (Γ.down hh).Le (Γ'.down hh') := by
  have key : ∀ {P P' : List Pos} (_ : P <+: P') (hP : P ≠ []) (hP' : P' ≠ []),
      P.head hP = P'.head hP' ∧ P.tail <+: P'.tail := by
    intro P P' h hP hP'
    cases P with
    | nil => exact absurd rfl hP
    | cons a P =>
        obtain ⟨t, rfl⟩ := h
        exact ⟨rfl, List.prefix_append _ _⟩
  obtain ⟨h₁, h₂⟩ := key h.past hh hh'
  exact ⟨⟨h.view.tree, h.view.bd, h₁⟩, h.sd, h₂⟩

/-- Inclusion passes under a binder. -/
theorem Le.bind {Γ Γ' : Ctx} (h : Γ.Le Γ') (T : VarType) : (Γ.bind T).Le (Γ'.bind T) :=
  ⟨h.view.bind h.sd Γ.slots Γ'.slots T, by rw [sd_bind, sd_bind, h.sd], h.past⟩

/-- Inclusion passes into `◇⁰`. -/
theorem Le.openW {Γ Γ' : Ctx} (h : Γ.Le Γ') (y : VarSymb) (hy : ∃ X, Γ.Wit y X)
    (hy' : ∃ X, Γ'.Wit y X) : (Γ.openW y hy).Le (Γ'.openW y hy') :=
  ⟨h.view.openW y hy hy', by rw [sd_openW, sd_openW, h.sd], h.past⟩

theorem le_addEntry (Γ : Ctx) (e : Entry) : Γ.Le (Γ.addEntry e) :=
  ⟨Γ.toView.le_addEntry e, (sd_addEntry Γ e).symm, List.prefix_refl _⟩

/-- ⭐**A walk node is the same in a larger context**, within the walk. -/
theorem Le.node {Γ Γ' : Ctx} (h : Γ.Le Γ') {i : ℕ} (hi : i ≤ Γ.past.length) :
    Γ.node i = Γ'.node i := by
  unfold Ctx.node
  rw [h.view.focus]
  exact getD_of_prefix ((List.prefix_cons_inj _).mpr h.past) (Nat.lt_succ_of_le hi) _ _

/-- Inclusion passes under a binder at a walk node, given that the node is the same. -/
theorem Le.bindAtN {Γ Γ' : Ctx} (h : Γ.Le Γ') {i : ℕ} (hn : Γ.node i = Γ'.node i) (T : VarType) :
    (Γ.bindAt i T).Le (Γ'.bindAt i T) :=
  ⟨h.view.bindAt hn h.sd Γ.slots Γ'.slots T, by rw [sd_bindAt, sd_bindAt, h.sd], h.past⟩

/-- Inclusion passes under a binder at a walk node. -/
theorem Le.bindAt {Γ Γ' : Ctx} (h : Γ.Le Γ') {i : ℕ} (hi : i ≤ Γ.past.length) (T : VarType) :
    (Γ.bindAt i T).Le (Γ'.bindAt i T) := h.bindAtN (h.node hi) T

theorem le_addEntryAt (Γ : Ctx) (i : ℕ) (e : Entry) : Γ.Le (Γ.addEntryAt i e) :=
  ⟨Γ.toView.le_addEntryAt _ e, (sd_addEntryAt Γ i e).symm, List.prefix_refl _⟩

theorem le_openW (Γ : Ctx) (y : VarSymb) (hy : ∃ X, Γ.Wit y X) : Γ.Le (Γ.openW y hy) :=
  ⟨Γ.toView.le_openW y hy, (sd_openW Γ y hy).symm, List.prefix_refl _⟩

/-- A context with one layer: a world's language. -/
def root (n : List Entry) : Ctx where
  tree := [([], { entries := n })]
  bd := 0
  focus := []
  good :=
    { boxes := fun p hp d hd => by
        obtain ⟨ℓ, hp⟩ := hp
        simp only [Tree.at] at hp
        split_ifs at hp with e
        subst e; cases hd
      opened := fun p ℓ hp y hy => by
        simp only [Tree.at] at hp
        split_ifs at hp
        cases hp; cases hy }
  here := ⟨_, if_pos rfl⟩
  past := []
  walk := trivial
  thawed := fun p ⟨ℓ, hp⟩ => ⟨ℓ, hp, by
    simp only [Tree.at] at hp
    split_ifs at hp
    cases hp; rfl⟩

end Ctx

end V13
