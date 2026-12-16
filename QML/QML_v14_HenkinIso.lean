import QML.QML_v14_Henkin
import QML.QML_v14_NDSeq

/-!
# QML v14 — isolated positions

The canonical model needs infinitely many worlds: a type's meaning is told from another's at a
world new to both (`ν`'s family read at a fresh successor), and the limit tree of a theory such as
`ν_▢ ⊥` has one position.  So each step of the chain adds an **isolated position** `[bd, bd]`
(`View.addIso`), with an empty layer: its parent `[bd]` is never made (every later branch is
numbered from `bd + 1` on), so no arrow reaches it under K, and it is an ordinary canonical world
once the chain has served the requests at it.  Its frame laws are those of any world, so T and D
(step 5) need nothing more.  (Rejected: non-limit worlds with trivial carriers, which break T: a
loop needs real carriers.)

* ⭐`Tree.Moves.fold`: an empty layer with neither parent nor children folds into any thawed
  position, the rest fixed.
* ⭐`Cons.addIso`: an isolated position keeps consistency, by moving a contradiction back along the
  fold (`Der.Raw.map`, through tree sequents).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The isolated position -/

/-- ⭐**The isolated position** of a view: `[bd, bd]`, whose parent `[bd]` no later branch can be. -/
abbrev View.isoPos (V : View) : Pos := [V.bd, V.bd]

/-- The view with an empty layer at its isolated position. -/
def View.addIso (V : View) : View where
  tree := V.tree.add V.isoPos false
  bd := V.bd + 1
  focus := V.focus
  good := V.good.add (V.not_has_bd _) false (Nat.le_succ _) fun d hd => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hd
    omega
  here := (Tree.le_add (V.not_has_bd _) false).sk.has _ V.here

/-- ⭐**A context with an isolated position added.** -/
def Ctx.addIso (Γ : Ctx) : Ctx where
  toView := Γ.toView.addIso
  thawed := Γ.thawed.add _

theorem Ctx.le_addIso (Γ : Ctx) : Γ.tree.Le Γ.addIso.tree :=
  Tree.le_add (Γ.toView.not_has_bd _) false

theorem Ctx.in_addIso (Γ : Ctx) : Γ.In Γ.addIso := ⟨Γ.le_addIso, rfl⟩

theorem Ctx.addIso_has (Γ : Ctx) : Γ.addIso.tree.Has Γ.toView.isoPos :=
  ⟨Layer.new false, if_pos rfl⟩

/-! ## Folding an empty layer -/

/-- ⭐**Folding an empty layer back**: an empty layer at a position with neither parent nor
    children in the tree goes to a thawed position `t`, the rest fixed. -/
theorem Tree.Moves.fold {L : Tree} {bd : ℕ} (hg : L.Good bd) {q t : Pos} (hq : ¬ L.Has q)
    (ht : L.Free t) (hpar : ∀ b p, q = b :: p → ¬ L.Has p) (hch : ∀ b, ¬ L.Has (b :: q)) :
    Tree.Moves (upd (fun p => p) q t) (L.add q false) L (fun r => r.name) := by
  have hold : ∀ p, L.Has p → upd (fun p => p) q t p = p := fun p hp =>
    upd_ne fun e => hq (e ▸ hp)
  have hid := Tree.Moves.of_le (Tree.Le.refl L)
  refine ⟨fun p ℓ hp => ?_, fun p b hp hb => ?_, hid.bnd⟩
  · rw [Tree.at_add] at hp
    split_ifs at hp with e
    · subst e
      cases hp
      obtain ⟨ℓ', hℓ', hf⟩ := ht
      rw [upd_self]
      exact ⟨ℓ', hℓ', fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        fun _ h => (by cases h), fun _ => hf⟩
    · rw [hold p ⟨ℓ, hp⟩]
      obtain ⟨ℓ', hℓ', hm⟩ := hid.layer p ℓ hp
      exact ⟨ℓ', hℓ', Tree.Moves.layer_congr hg (fun r hr => (hold r hr).symm) hp hm⟩
  · rcases Tree.has_add hb with e | hb'
    · rcases Tree.has_add hp with e' | hp'
      · exact absurd (e.trans e'.symm) (List.cons_ne_self b p)
      · exact absurd hp' (hpar b p e.symm)
    · rcases Tree.has_add hp with rfl | hp'
      · exact absurd hb' (hch b)
      · rw [hold _ hp', hold _ hb']
        exact .up hp' hb'

/-- ⭐**An isolated position keeps consistency**: a contradiction in the tree with the new layer
    folds back into the old tree. -/
theorem Cons.addIso {C : Ctx} {T : Set (Hyp σ)} (hT : ∀ x ∈ T, x.1.In C) (h : Cons C T) :
    Cons C.addIso T := fun H hH hin => ⟨fun p => by
  have hHC : HypsIn H C := fun y hy => hT y (hH y hy)
  have hne : C.focus ≠ C.toView.isoPos := C.toView.ne_newAt C.here _
  have hold : ∀ q, C.tree.Has q → upd (fun p => p) C.toView.isoPos C.focus q = q :=
    fun q hq => upd_ne (C.toView.ne_newAt hq _)
  have M : Tree.Moves (upd (fun p => p) C.toView.isoPos C.focus) C.addIso.tree C.tree
      (fun r => r.name) :=
    Tree.Moves.fold C.good (C.toView.not_has_bd _) (C.thawed _ C.here)
      (fun b p e hp => by
        obtain ⟨-, rfl⟩ := List.cons.inj e
        exact C.toView.not_has_bd [] hp)
      (fun b hb => Nat.lt_irrefl _ (C.good.boxes _ hb C.bd (by simp)))
  have N : C.addIso.Moves (upd (fun p => p) C.toView.isoPos C.focus) C (fun r => r.name) :=
    ⟨⟨by change C.focus = upd _ _ _ C.focus; rw [upd_ne hne], M⟩, rfl⟩
  obtain ⟨d⟩ := p.toDer hin
  obtain ⟨d'⟩ := Der.Raw.map d M rfl hin (Proof.Raw.in_one (Ctx.In.refl _)) hHC
    (Proof.Raw.in_one (Ctx.In.refl C))
    (fun x hx => ⟨x, hx, (Hyp.Moved.refl x).congr_pos fun q hq =>
      (hold q ((hHC x hx).tree.sk.has q hq)).symm⟩)
    (fun x hx => ⟨⟨C, .bot⟩, List.mem_cons_self, by
      rw [List.mem_singleton.mp hx]
      exact Hyp.Moved.of N rfl⟩)
  have q := d'.toND hHC (Proof.Raw.in_one (Ctx.In.refl C))
  exact (h H hH hHC).false (Proof.Raw.posTree rfl (q.addHyps fun y hy => by
    rcases List.mem_append.mp hy with hy | hy
    · exact List.mem_cons_of_mem _ hy
    · rw [List.mem_singleton.mp hy]
      exact List.mem_cons_self))⟩

/-! ## Stages -/

namespace Stage

variable {Γ₀ : Ctx} (s : Stage Γ₀ σ)

/-- ⭐**An isolated position added to a stage**, the hypotheses kept. -/
def iso : Stage Γ₀ σ where
  C := s.C.addIso
  sd := s.sd
  le := s.le.trans s.C.le_addIso
  T := s.T
  sub x hx := (s.sub x hx).trans s.C.in_addIso
  cons := Cons.addIso s.sub s.cons

theorem ext_iso : s.Ext s.iso := ⟨s.C.le_addIso, fun _ h => h⟩

/-- The isolated position is new to the stage and lies in the next. -/
theorem iso_new : s.iso.C.tree.Has s.C.toView.isoPos ∧ ¬ s.C.tree.Has s.C.toView.isoPos :=
  ⟨s.C.addIso_has, s.C.toView.not_has_bd _⟩

end Stage

end V14
