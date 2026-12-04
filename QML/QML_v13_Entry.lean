import QML.QML_v13_MoveBase

/-!
# QML v13 — what the formers add to the lookup

A new branch declares nothing and opens nothing; a binder declares its slot; a new entry, its root;
`◇⁰` opens its witness.  Every other root and opening is as before.

⭐`View.arrow_frozen`: nothing moves out of a term's frozen branch, and moves between older positions
are those of the old tree.  So an address up that branch comes, by its last step, from one of the
old tree (`View.ref_of_push`), and a term builds no object that the axioms' frame conditions alone
would not give (spec §5.17).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace Tree

/-- A root with an entry (declared, or a witness root). -/
def Typed (L : Tree) (r : Root) : Prop := ∃ e, L.entry r = some e

theorem Typed.has {L : Tree} {r : Root} (h : L.Typed r) : L.Has r.pos := by
  obtain ⟨e, h⟩ := h
  obtain ⟨p, n | d⟩ := r
  · simp only [entry] at h
    cases hℓ : L.at p with
    | none => rw [hℓ] at h; cases h
    | some ℓ => exact ⟨ℓ, hℓ⟩
  · simp only [entry] at h
    cases hℓ : L.at p with
    | none => rw [hℓ] at h; cases h
    | some ℓ => exact ⟨ℓ, hℓ⟩

theorem Le.typed {L L' : Tree} (h : L.Le L') {r : Root} (hr : L.Typed r) : L'.Typed r :=
  hr.imp fun _ => h.entry

theorem Ref.typed {L : Tree} : ∀ {v : VarSymb} {T : VarType}, L.Ref v T → L.Typed v.rt
  | .root _, _, h => h.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h.1⟩
  | .step v .fst, _, ⟨_, h⟩ => Ref.typed (v := v) h
  | .step v .snd, _, ⟨_, h⟩ => Ref.typed (v := v) h
  | .step v (.box _), _, h => Ref.typed (v := v) h.1
  | .step v (.dia _), _, h => Ref.typed (v := v) h.1

theorem Wit.typed {L : Tree} : ∀ {y : VarSymb} {X : VarType}, L.Wit y X → L.Typed y.rt
  | .root _, _, h => ⟨_, h⟩
  | .step v (.dia _), _, h => Ref.typed (v := v) h.1

/-! ## A new layer -/

theorem entry_add {L : Tree} {p : Pos} {f : Bool} {r : Root} {e : Entry}
    (h : (L.add p f).entry r = some e) : r.pos ≠ p ∧ L.entry r = some e := by
  obtain ⟨q, n | d⟩ := r <;> simp only [entry, at_add] at h ⊢ <;> split_ifs at h with he
  · cases h
  · exact ⟨he, h⟩
  · cases h
  · exact ⟨he, h⟩

theorem opened_add {L : Tree} {p : Pos} {f : Bool} {y : VarSymb} (h : (L.add p f).Opened y) :
    y.pos ≠ p ∧ L.Opened y := by
  obtain ⟨ℓ, h, hy⟩ := h
  rw [at_add] at h
  split_ifs at h with he
  · cases h; cases hy
  · exact ⟨he, ℓ, h, hy⟩

/-! ## An opening -/

theorem entry_openF (L : Tree) (p : Pos) (y : VarSymb) (r : Root) :
    (L.modify (Layer.openF y) p).entry r = L.entry r := by
  obtain ⟨q, n | d⟩ := r <;> simp only [entry, at_modify] <;> split_ifs with h
  · subst h; cases L.at q <;> rfl
  · rfl
  · subst h; cases L.at q <;> rfl
  · rfl

theorem opened_openF {L : Tree} {p : Pos} {y z : VarSymb}
    (h : (L.modify (Layer.openF y) p).Opened z) : z = y ∨ L.Opened z := by
  obtain ⟨ℓ, h, hz⟩ := h
  rw [at_modify] at h
  split_ifs at h with he
  · cases hℓ : L.at p with
    | none => rw [hℓ] at h; cases h
    | some ℓ₀ =>
        rw [hℓ] at h
        cases h
        simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
        exact hz.symm.imp_right fun hz => ⟨ℓ₀, he ▸ hℓ, hz⟩
  · exact Or.inr ⟨ℓ, h, hz⟩

theorem opened_openF_self {L : Tree} {y : VarSymb} (h : L.Has y.pos) :
    (L.modify (Layer.openF y) y.pos).Opened y := by
  obtain ⟨ℓ, h⟩ := h
  refine ⟨ℓ.openF y, by rw [at_modify, if_pos rfl, h]; rfl, ?_⟩
  exact List.mem_append_right _ List.mem_cons_self

/-! ## A slot -/

theorem entry_bindF_self {L : Tree} {p : Pos} (h : L.Has p) (d : ℕ) (T : VarType) :
    (L.modify (Layer.bindF d T) p).entry ⟨p, .bnd d⟩ = some (.decl T) := by
  obtain ⟨ℓ, h⟩ := h
  simp only [entry, at_modify, if_true, h, Option.map_some, Option.bind_some, Layer.bindF,
    List.lookup_cons]
  split
  · rfl
  · rename_i hb
    exact Bool.noConfusion ((decide_eq_true (Eq.refl d)).symm.trans hb)

theorem entry_bindF_ne {L : Tree} {p : Pos} {d : ℕ} {T : VarType} {r : Root} (hr : r ≠ ⟨p, .bnd
    d⟩) :
    (L.modify (Layer.bindF d T) p).entry r = L.entry r := by
  obtain ⟨q, n | e⟩ := r <;> simp only [entry, at_modify] <;> split_ifs with h
  · subst h; cases L.at q <;> rfl
  · rfl
  · subst h
    cases L.at q with
    | none => rfl
    | some ℓ =>
        simp only [Option.map_some, Option.bind_some, Layer.bindF, List.lookup_cons]
        split
        · rename_i hb
          exact absurd (by rw [of_decide_eq_true hb]) hr
        · rfl
  · rfl

theorem opened_bindF {L : Tree} {p : Pos} {d : ℕ} {T : VarType} {y : VarSymb}
    (h : (L.modify (Layer.bindF d T) p).Opened y) : L.Opened y := by
  obtain ⟨ℓ, h, hy⟩ := h
  rw [at_modify] at h
  split_ifs at h with he
  · cases hℓ : L.at p with
    | none => rw [hℓ] at h; cases h
    | some ℓ₀ => rw [hℓ] at h; cases h; exact ⟨ℓ₀, he ▸ hℓ, hy⟩
  · exact ⟨ℓ, h, hy⟩

/-- A typed root is no slot at a new depth. -/
theorem SlotsBelow.ne {L : Tree} {d : ℕ} (h : L.SlotsBelow d) {r : Root} (hr : L.Typed r) (p :
    Pos) :
    r ≠ ⟨p, .bnd d⟩ := by
  rintro rfl
  obtain ⟨e, he⟩ := hr
  simp only [entry] at he
  cases hℓ : L.at p with
  | none => rw [hℓ] at he; cases he
  | some ℓ =>
      rw [hℓ] at he
      simp only [Option.bind_some] at he
      cases hs : ℓ.slots.lookup d with
      | none => rw [hs] at he; cases he
      | some T =>
          obtain ⟨s, hm, rfl⟩ := lookup_some_mem hs
          exact Nat.lt_irrefl _ (h p ℓ hℓ s hm)

end Tree

/-! ## A new entry -/

/-- The name the next entry at the focus gets. -/
def View.nextName (V : View) : ℕ :=
  match V.tree.at V.focus with
  | some ℓ => ℓ.entries.length
  | none => 0

/-- ⭐**The next free root of the focus.** -/
abbrev View.newRoot (V : View) : Root := ⟨V.focus, .free V.nextName⟩

theorem View.nextName_eq {V : View} {ℓ : Layer} (h : V.tree.at V.focus = some ℓ) :
    V.nextName = ℓ.entries.length := by
  unfold View.nextName
  rw [h]

theorem View.not_typed_newRoot (V : View) : ¬ V.tree.Typed V.newRoot := fun ⟨e, h⟩ => by
  obtain ⟨ℓ, hℓ⟩ := V.here
  simp only [Tree.entry, hℓ, Option.bind_some, View.nextName_eq hℓ] at h
  rw [List.getElem?_eq_none (Nat.le_refl _)] at h
  cases h

theorem View.entry_addEntry_self (V : View) (e : Entry) :
    (V.addEntry e).tree.entry V.newRoot = some e := by
  obtain ⟨ℓ, hℓ⟩ := V.here
  change Tree.entry (V.tree.modify _ V.focus) _ = _
  simp only [Tree.entry, Tree.at_modify, if_true, hℓ, Option.map_some, Option.bind_some, Layer.addE,
    View.nextName_eq hℓ]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem View.entry_addEntry_ne {V : View} {e : Entry} {r : Root} (hr : r ≠ V.newRoot) :
    (V.addEntry e).tree.entry r = V.tree.entry r := by
  obtain ⟨ℓ, hℓ⟩ := V.here
  obtain ⟨q, n | d⟩ := r <;> change Tree.entry (V.tree.modify _ V.focus) _ = _ <;>
    simp only [Tree.entry, Tree.at_modify] <;> split_ifs with h
  · subst h
    rw [hℓ]
    simp only [Option.map_some, Option.bind_some, Layer.addE]
    have hn : n ≠ ℓ.entries.length := fun e => hr (by
      rw [View.newRoot, View.nextName_eq hℓ, e])
    rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (Nat.le_of_lt hgt), List.getElem?_eq_none (l := ℓ.entries)
        (Nat.le_of_lt hgt), List.getElem?_eq_none (Nat.le_sub_of_add_le (by
          rw [Nat.add_comm]; exact hgt))]
  · rfl
  · subst h; cases V.tree.at V.focus <;> rfl
  · rfl

theorem View.opened_addEntry {V : View} {e : Entry} {y : VarSymb}
    (h : (V.addEntry e).tree.Opened y) : V.tree.Opened y := by
  obtain ⟨ℓ, h, hy⟩ := h
  change Tree.at (V.tree.modify _ V.focus) _ = _ at h
  rw [Tree.at_modify] at h
  split_ifs at h with he
  · cases hℓ : V.tree.at V.focus with
    | none => rw [hℓ] at h; cases h
    | some ℓ₀ => rw [hℓ] at h; cases h; exact ⟨ℓ₀, he ▸ hℓ, hy⟩
  · exact ⟨ℓ, h, hy⟩

theorem View.addEntry_has {V : View} {e : Entry} {p : Pos} (h : (V.addEntry e).tree.Has p) :
    V.tree.Has p := (Tree.sk_modify _ (fun _ => by rfl) _ _).2.has p h

/-! ## The frozen branch -/

/-- ⭐**Nothing moves out of a term's own branch**, and older positions move as before. -/
theorem View.arrow_frozen {V : View} {p q : Pos} (h : (V.push true).tree.Arrow p q) :
    (p ≠ V.new → q ≠ V.new → V.tree.Arrow p q) ∧ (p = V.new → q = V.new) := by
  have hfree : ∀ {p}, (V.push true).tree.Free p → p ≠ V.new ∧ V.tree.Free p := fun {p} ⟨ℓ, h,
      hf⟩ => by
    change Tree.at (V.tree.add V.new true) p = _ at h
    rw [Tree.at_add] at h
    split_ifs at h with e
    · cases h; cases hf
    · exact ⟨e, ℓ, h, hf⟩
  have hhas : ∀ {p}, (V.push true).tree.Has p → p ≠ V.new → V.tree.Has p := fun h hp =>
    (Tree.has_add h).resolve_left hp
  induction h with
  | @up p b h h' =>
      refine ⟨fun h₁ h₂ => .up (hhas h h₁) (hhas h' h₂), fun e => ?_⟩
      subst e
      by_contra hb
      exact Nat.lt_irrefl _ (V.good.boxes _ (hhas h' hb) _ (List.mem_cons_of_mem _
        List.mem_cons_self))
  | refl hT h => exact ⟨fun h₁ _ => .refl hT (hhas h h₁), fun e => e⟩
  | symm hB h _ ih =>
      have hq := hfree h
      exact ⟨fun h₁ h₂ => .symm hB hq.2 (ih.1 h₂ h₁), fun e => absurd e hq.1⟩
  | @trans h4 p q r _ _ i₁ i₂ =>
      refine ⟨fun h₁ h₂ => ?_, fun e => i₂.2 (i₁.2 e)⟩
      have hq : q ≠ V.new := fun e => h₂ (i₂.2 e)
      exact .trans h4 (i₁.1 h₁ hq) (i₂.1 hq h₂)
  | @eucl h5 p q r h _ _ i₁ i₂ =>
      have hq := hfree h
      refine ⟨fun h₁ h₂ => ?_, fun e => absurd e hq.1⟩
      have hp : p ≠ V.new := fun e => hq.1 (i₁.2 e)
      exact .eucl h5 hq.2 (i₁.1 hp h₁) (i₂.1 hp h₂)

/-- ⭐**An older address, in a term's body, is one of the old tree.** -/
theorem View.ref_of_push {V : View} : ∀ {v : VarSymb} {T : VarType}, (V.push true).tree.Ref v T →
    v.pos ≠ V.new → V.tree.Ref v T
  | .root _, _, h, _ => h.imp (fun h => (Tree.entry_add h).2) fun h =>
      ⟨(Tree.entry_add h.1).2, (Tree.opened_add h.2).2⟩
  | .step _ .fst, _, h, hp => h.imp fun _ h => View.ref_of_push h hp
  | .step _ .snd, _, h, hp => h.imp fun _ h => View.ref_of_push h hp
  | .step v (.box l), _, h, hp => by
      have hv : v.pos ≠ V.new := fun e => hp ((View.arrow_frozen h.2).2 e)
      exact ⟨View.ref_of_push h.1 hv, (View.arrow_frozen h.2).1 hv hp⟩
  | .step v (.dia l), _, h, hp => by
      have hv : v.pos ≠ V.new := fun e => hp ((View.arrow_frozen h.2.1).2 e)
      exact ⟨View.ref_of_push h.1 hv, (View.arrow_frozen h.2.1).1 hv hp,
        (Tree.opened_add h.2.2).2⟩

/-- The possible object whose content a term's body is built on is one of the old tree. -/
theorem View.Poss.held {V : View} {y : VarSymb} {X : VarType} (h : V.Poss y X) :
    ∃ x, y = .step x (.dia V.new) ∧ x.pos ≠ V.new ∧ V.tree.Ref x (.VTypeDia X) ∧
      (V.push true).tree.Arrow x.pos V.new := by
  obtain ⟨⟨hp, hw⟩, hb⟩ := h
  cases y with
  | root r => exact absurd hp hb
  | step x s =>
      cases s with
      | dia l => exact ⟨x, by rw [show l = V.new from hp], hb, View.ref_of_push hw.1 hb,
          (show l = V.new from hp) ▸ hw.2⟩
      | _ => exact hw.elim

end V13
