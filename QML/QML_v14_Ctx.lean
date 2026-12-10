import QML.QML_v14_Tree

/-!
# QML v14 — views and contexts: a tree and a focus, no walk

As V13's `QML_v13_Ctx`, without the walk (`docs/v14-plan.md` §2.1).  A **view** is a tree and a
position in it, the focus; a **context** is a view whose tree has no frozen layer.  Every node of
the tree is a held world.

The formers' contexts:
* `ν_m` adds a new branch at the held world `m` (`addChild`); the focus stays.  The branch is
  numbered by how many the context has opened (`bd`), so it is new.  A term's own `ν` freezes its
  layer.
* `goto t` moves the focus to `t` (`at`), along a move.
* `◇⁰` opens a possible content where it lives (`openW`), whatever the focus.
* a binder adds a slot at the focus (`bind`), named by the next bound name (`Tree.nextSlot`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys]

/-! ## Inclusion keeps typing -/

namespace Tree

theorem Le.entry {L L' : Tree} (h : L.Le L') {r : Root} {T : Ty} (hr : L.entry r = some T) :
    L'.entry r = some T := by
  obtain ⟨p, n⟩ := r
  cases n with
  | free n =>
      simp only [Tree.entry, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨ℓ, hℓ, he⟩ := hr
      obtain ⟨ℓ', hℓ', hle⟩ := h p ℓ hℓ
      exact ⟨ℓ', hℓ', by
        obtain ⟨k, hk⟩ := hle.entries
        rw [← hk, List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
        exact he⟩
  | bnd d =>
      simp only [Tree.entry, Option.bind_eq_some_iff] at hr ⊢
      obtain ⟨ℓ, hℓ, he⟩ := hr
      obtain ⟨ℓ', hℓ', hle⟩ := h p ℓ hℓ
      exact ⟨ℓ', hℓ', hle.slots d T he⟩

theorem Le.opened {L L' : Tree} (h : L.Le L') {y : Addr} (hy : L.Opened y) : L'.Opened y := by
  obtain ⟨p, ℓ, hp, hℓ, hy⟩ := hy
  obtain ⟨ℓ', hℓ', hle⟩ := h p ℓ hℓ
  exact ⟨p, ℓ', hp, hℓ', hle.opened y hy⟩

theorem Le.arrowW {L L' : Tree} (h : L.Le L') : ∀ {a b : WRef}, L.ArrowW a b → L'.ArrowW a b
  | .free _, .free _, ha => h.sk.arrow ha
  | .free _, .bnd _, ha => ha.elim
  | .bnd _, _, ha => ha.elim

/-- ⭐**Inclusion keeps an address's type.** -/
theorem Le.ref {L L' : Tree} (h : L.Le L') : ∀ {v : Addr} {T : Ty}, L.Ref v T → L'.Ref v T
  | .root _, _, hv => h.entry hv
  | .step _ .fst, _, ⟨B, hv⟩ => ⟨B, h.ref hv⟩
  | .step _ .snd, _, ⟨A, hv⟩ => ⟨A, h.ref hv⟩
  | .step _ (.app (.free _)), _, ⟨B, hv, ha, e⟩ => ⟨B, h.ref hv, h.arrowW ha, e⟩
  | .step _ (.app (.bnd _)), _, hv => hv.elim
  | .step v (.at _), _, hv => h.ref (v := v) hv
  | .step _ (.dia (.free _)), _, ⟨A, hv, ha, e, ho⟩ => ⟨A, h.ref hv, h.arrowW ha, e, h.opened ho⟩
  | .step _ (.dia (.bnd _)), _, hv => hv.elim
  | .step _ .opn, _, ⟨y, hv, ho⟩ => ⟨y, h.ref hv, h.opened ho⟩

theorem Le.wit {L L' : Tree} (h : L.Le L') : ∀ {y : Addr} {X : Ty}, L.Wit y X → L'.Wit y X
  | .step _ (.dia (.free _)), _, ⟨A, hv, ha, e⟩ => ⟨A, h.ref hv, h.arrowW ha, e⟩
  | .step _ (.dia (.bnd _)), _, hy => hy.elim
  | .root _, _, hy => hy.elim
  | .step _ .fst, _, hy => hy.elim
  | .step _ .snd, _, hy => hy.elim
  | .step _ (.app _), _, hy => hy.elim
  | .step _ (.at _), _, hy => hy.elim
  | .step _ .opn, _, hy => hy.elim

end Tree

/-! ## Well-formed trees -/

/-- ⭐**A well-formed tree**, with `bd` the number of branches opened so far: every branch is
    numbered below it, and whatever is opened is a possible content of its layer. -/
structure Tree.Good (L : Tree) (bd : ℕ) : Prop where
  boxes : ∀ p, L.Has p → ∀ d ∈ p, d < bd
  opened : ∀ (p : Pos) (ℓ : Layer), L.at p = some ℓ → ∀ y ∈ ℓ.opened,
    y.pos = .free p ∧ ∃ X, L.Wit y X

/-- Every slot's depth is below `d`: what makes a slot at `d` new. -/
def Tree.SlotsBelow (L : Tree) (d : ℕ) : Prop :=
  ∀ (p : Pos) (ℓ : Layer), L.at p = some ℓ → ∀ s ∈ ℓ.slots, s.1 < d

theorem Tree.Good.wit {L : Tree} {bd : ℕ} (h : L.Good bd) {y : Addr} (hy : L.Opened y) :
    ∃ X, L.Wit y X := by
  obtain ⟨p, ℓ, _, hℓ, hy⟩ := hy
  exact (h.opened p ℓ hℓ y hy).2

/-- A tree with one layer grown, whose new openings are possible contents there. -/
theorem Tree.Good.modify {L : Tree} {bd : ℕ} (h : L.Good bd) {f : Layer → Layer} {p : Pos}
    (hf : ∀ ℓ, L.at p = some ℓ → ℓ.Le (f ℓ))
    (ho : ∀ ℓ, ∀ y ∈ (f ℓ).opened, y ∈ ℓ.opened ∨ y.pos = .free p ∧ ∃ X, L.Wit y X) :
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

/-! ## The next bound name -/

/-- One more than every slot's depth in a list, on top of `m`. -/
def Layer.slotTop (ss : List (ℕ × Ty)) (m : ℕ) : ℕ := ss.foldr (fun s k => max (s.1 + 1) k) m

theorem Layer.le_slotTop : ∀ (ss : List (ℕ × Ty)) (m : ℕ), m ≤ Layer.slotTop ss m
  | [], _ => Nat.le_refl _
  | _ :: ss, m => Nat.le_trans (Layer.le_slotTop ss m) (Nat.le_max_right _ _)

theorem Layer.lt_slotTop : ∀ {ss : List (ℕ × Ty)} (m : ℕ) {s : ℕ × Ty}, s ∈ ss →
    s.1 < Layer.slotTop ss m
  | _ :: ss, m, s, hs => by
      rcases List.mem_cons.mp hs with rfl | hs
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (Layer.lt_slotTop m hs) (Nat.le_max_right _ _)

/-- ⭐**The next bound name**: one more than every bound slot of the tree.  A binder names its slot
    by it, so contexts on one tree agree. -/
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
def Ty (V : View) (v : Addr) (T : V14.Ty) : Prop := v.pos = .free V.focus ∧ V.tree.Ref v T

/-- A type well formed at the focus. -/
def WfTy (V : View) (T : V14.Ty) : Prop := V.tree.WfTy V.bd V.focus T

/-- Where the next branch at `m` goes. -/
abbrev newAt (V : View) (m : Pos) : Pos := V.bd :: m

/-- The next branch is new everywhere. -/
theorem not_has_bd (V : View) (p : Pos) : ¬ V.tree.Has (V.bd :: p) := fun h =>
  Nat.lt_irrefl _ (V.good.boxes _ h _ List.mem_cons_self)

theorem ne_newAt {V : View} {p : Pos} (h : V.tree.Has p) (m : Pos) : p ≠ V.newAt m := fun e =>
  V.not_has_bd m (by rw [e] at h; exact h)

/-- ⭐**A new branch at the held world `m`**: `ν_m`'s body, the focus staying.  With the layer
    frozen, a term's own `ν`. -/
def addChild (V : View) (m : Pos) (hm : V.tree.Has m) (f : Bool) : View where
  tree := V.tree.add (V.newAt m) f
  bd := V.bd + 1
  focus := V.focus
  good := V.good.add (V.not_has_bd m) f (Nat.le_succ _) fun d hd => by
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (V.good.boxes _ hm d hd)
  here := by
    obtain ⟨ℓ, h⟩ := V.here
    exact ⟨ℓ, by rw [Tree.at_add, if_neg (V.ne_newAt V.here m)]; exact h⟩

/-- The same tree, seen from another position: `goto`'s body. -/
def «at» (V : View) (p : Pos) (hp : V.tree.Has p) : View := ⟨V.tree, V.bd, p, V.good, hp⟩

/-- `◇⁰_y`'s body: the possible content `y` opened where it lives. -/
def openW (V : View) (y : Addr) (hy : ∃ X, V.tree.Wit y X) : View where
  tree := V.tree.openW y
  bd := V.bd
  focus := V.focus
  good := by
    unfold Tree.openW
    split
    · rename_i q hq
      exact V.good.modify (fun ℓ _ => ℓ.le_openF y) fun ℓ z hz => by
        simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact Or.inl hz
        · exact Or.inr ⟨hq, hy⟩
    · exact V.good
  here := by
    unfold Tree.openW
    split
    · exact (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has _ V.here
    · exact V.here

/-- A slot at depth `d` at the focus. -/
def bind (V : View) (d : ℕ) (hd : V.tree.SlotsBelow d) (T : V14.Ty) : View where
  tree := V.tree.modify (Layer.bindF d T) V.focus
  bd := V.bd
  focus := V.focus
  good := V.good.modify (fun ℓ hℓ => Layer.le_bindF (hd _ ℓ hℓ) T) fun _ _ hz => Or.inl hz
  here := (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has _ V.here

/-- A new free root at the focus, named by its position. -/
def addEntry (V : View) (T : V14.Ty) : View where
  tree := V.tree.modify (Layer.addE T) V.focus
  bd := V.bd
  focus := V.focus
  good := V.good.modify (fun ℓ _ => ℓ.le_addE T) fun _ _ hz => Or.inl hz
  here := (Tree.sk_modify _ (fun _ => by rfl) _ _).1.has _ V.here

end View

/-! ## Contexts -/

/-- ⭐**No layer is frozen**: only a term freezes its own branch. -/
def Tree.Thawed (L : Tree) : Prop := ∀ p, L.Has p → L.Free p

theorem Tree.Thawed.add {L : Tree} (h : L.Thawed) (p : Pos) : (L.add p false).Thawed :=
  fun q hq => by
    by_cases e : q = p
    · exact ⟨_, by rw [Tree.at_add, if_pos e], rfl⟩
    · obtain ⟨ℓ, hℓ, hf⟩ := h q ((Tree.has_add hq).resolve_left e)
      exact ⟨ℓ, by rw [Tree.at_add, if_neg e]; exact hℓ, hf⟩

theorem Tree.Thawed.modify {L : Tree} (h : L.Thawed) {f : Layer → Layer}
    (hf : ∀ ℓ, (f ℓ).frozen = ℓ.frozen) (p : Pos) : (L.modify f p).Thawed := fun q hq =>
  (Tree.sk_modify f hf L p).1.free q (h q ((Tree.sk_modify f hf L p).2.has q hq))

theorem Tree.Thawed.openW {L : Tree} (h : L.Thawed) (y : Addr) : (L.openW y).Thawed := by
  unfold Tree.openW
  split
  · exact h.modify (f := Layer.openF y) (fun _ => rfl) _
  · exact h

/-- ⭐**A context**: a view whose tree has no frozen layer.  There is no walk: every node of the tree
    is held, and the focus moves only by `goto`. -/
structure Ctx extends View where
  thawed : tree.Thawed

namespace Ctx

/-- ⭐**The next bound name**: the tree's. -/
def sd (Γ : Ctx) : ℕ := Γ.tree.nextSlot

/-- ⭐**`ν_m`'s body**: a new branch at `m`, the focus staying. -/
def nu (Γ : Ctx) (m : Pos) (hm : Γ.tree.Has m) : Ctx where
  toView := Γ.toView.addChild m hm false
  thawed := Γ.thawed.add _

/-- The new branch of `ν_m`. -/
abbrev newAt (Γ : Ctx) (m : Pos) : Pos := Γ.toView.newAt m

/-- ⭐**`goto t`'s body**: the focus at `t`, one move from the focus. -/
def goto (Γ : Ctx) (t : Pos) (ha : Γ.tree.Arrow Γ.focus t) : Ctx where
  toView := Γ.toView.at t ha.has.2
  thawed := Γ.thawed

/-- ⭐**`◇⁰_y`'s body**: `y` opened where it lives. -/
def openW (Γ : Ctx) (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) : Ctx where
  toView := Γ.toView.openW y hy
  thawed := Γ.thawed.openW y

/-- ⭐**A binder's body**: a slot at the focus, named by the next bound name. -/
def bind (Γ : Ctx) (T : V14.Ty) : Ctx where
  toView := Γ.toView.bind Γ.sd (Tree.slotsBelow_nextSlot _) T
  thawed := Γ.thawed.modify (f := Layer.bindF Γ.sd T) (fun _ => rfl) _

/-- A new free root at the focus. -/
def addEntry (Γ : Ctx) (T : V14.Ty) : Ctx where
  toView := Γ.toView.addEntry T
  thawed := Γ.thawed.modify (f := Layer.addE T) (fun _ => rfl) _

end Ctx

end V14
