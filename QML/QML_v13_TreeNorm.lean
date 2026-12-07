import QML.QML_v13_TreeCraig
import QML.QML_v13_SatPath

/-!
# QML v13 — tree interpolants: the normal form (K, D, T, 4)

Spec §5.20, milestone 1, step 4 ("Step 4 on paper").  A tree interpolant with branches becomes a
formula once every branch's body holds only its own node's pieces.  Pieces away from a branch's
node come out by pulls; this file builds them.

* `MFB.PlacedN`: placement for the normal form.  Hypotheses and eigen formulas are constrained only
  on their focus's ancestors, which is all they read without B and 5 (`sat_agreeP`), so a piece
  pulled out of a branch stays placed.  `Placed` gives it (`MFB.Placed.toN`) when the strong laws
  in force put `cover`'s fact at its root's place.
* `MFB.Away D`: no piece at a place in `D`; the readings of such a multiformula agree on
  environments that differ only in `D` (`MFB.agreeOff`).  With `D` a branch's subtree this is
  condition (U); with `D` empty it is agreement on the tree.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Layers within another tree's, along a path -/

/-- The layer at `p`, if any, is within the other tree's. -/
def Tree.LeAt (L L' : Tree) (p : Pos) : Prop :=
  ∀ ℓ, L.at p = some ℓ → ∃ ℓ', L'.at p = some ℓ' ∧ ℓ.Le ℓ'

/-- ⭐**The layers on the path to `F` are within the other tree's.** -/
def Tree.PathLe (L L' : Tree) (F : Pos) : Prop := ∀ p, p <:+ F → L.LeAt L' p

theorem Tree.Le.pathLe {L L' : Tree} (h : L.Le L') (F : Pos) : L.PathLe L' F :=
  fun p _ ℓ hℓ => h p ℓ hℓ

theorem Tree.PathLe.anti {L L' : Tree} {F F' : Pos} (h : L.PathLe L' F) (hF : F' <:+ F) :
    L.PathLe L' F' := fun p hp => h p (hp.trans hF)

theorem Tree.LeAt.has {L L' : Tree} {p : Pos} (h : L.LeAt L' p) (hp : L.Has p) : L'.Has p :=
  hp.elim fun ℓ hℓ => (h ℓ hℓ).imp fun _ h => h.1

theorem Tree.LeAt.entry {L L' : Tree} {r : Root} (h : L.LeAt L' r.pos) {e : Entry}
    (hr : L.entry r = some e) : L'.entry r = some e := by
  obtain ⟨p, n | d⟩ := r
  · simp only [Tree.entry] at hr ⊢
    cases hℓ : L.at p with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hle⟩ := h ℓ hℓ
        rw [hℓ']
        obtain ⟨t, ht⟩ := hle.entries
        simp only [Option.bind_some] at hr ⊢
        rw [← ht, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1, hr]
  · simp only [Tree.entry] at hr ⊢
    cases hℓ : L.at p with
    | none => rw [hℓ] at hr; cases hr
    | some ℓ =>
        rw [hℓ] at hr
        obtain ⟨ℓ', hℓ', hle⟩ := h ℓ hℓ
        rw [hℓ']
        simp only [Option.bind_some] at hr ⊢
        cases hd : ℓ.slots.lookup d with
        | none => rw [hd] at hr; cases hr
        | some T => rw [hd] at hr; rw [hle.slots d T hd]; exact hr

theorem Tree.LeAt.typed {L L' : Tree} {r : Root} (h : L.LeAt L' r.pos) (hr : L.Typed r) :
    L'.Typed r := hr.imp fun _ => h.entry

/-! ## Changes to a tree, entry by entry -/

/-- A new entry at `p` adds only the root it names. -/
theorem Tree.entry_addE_ne {L : Tree} {p : Pos} {ℓ : Layer} (hℓ : L.at p = some ℓ) {e : Entry}
    {r : Root} (hr : r ≠ ⟨p, .free ℓ.entries.length⟩) :
    (L.modify (Layer.addE e) p).entry r = L.entry r := by
  obtain ⟨q, n | d⟩ := r <;> simp only [Tree.entry, Tree.at_modify] <;> split_ifs with h
  · subst h
    rw [hℓ]
    simp only [Option.map_some, Option.bind_some, Layer.addE]
    have hn : n ≠ ℓ.entries.length := fun e => hr (by rw [e])
    rcases Nat.lt_or_gt_of_ne hn with hlt | hgt
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_append_right (Nat.le_of_lt hgt), List.getElem?_eq_none (l := ℓ.entries)
        (Nat.le_of_lt hgt), List.getElem?_eq_none (Nat.le_sub_of_add_le (by
          rw [Nat.add_comm]; exact hgt))]
  · rfl
  · subst h; cases L.at q <;> rfl
  · rfl

theorem Tree.has_modify {L : Tree} {f : Layer → Layer} (hf : ∀ ℓ, (f ℓ).frozen = ℓ.frozen)
    {p q : Pos} : (L.modify f p).Has q ↔ L.Has q :=
  ⟨(Tree.sk_modify f hf L p).2.has q, (Tree.sk_modify f hf L p).1.has q⟩

/-! ## Strong laws that keep their place -/

/-- ⭐**Without B, 5 and strong 4, a strong law's fact is at its root's place.** -/
theorem CoverAt.eq (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (h4s : ModalSys.FourStrong = false) (h4w : ModalSys.FourStrongW = false) {p q : Pos} :
    CoverAt p q → p = q := by
  rintro ⟨_, _, _, ⟨c⟩⟩
  cases c with
  | box hs _ _ =>
      rcases hs with ⟨_, _, e⟩ | ⟨hB', _⟩
      · exact e
      · rw [hB] at hB'; cases hB'
  | dia hs _ _ =>
      rcases hs with ⟨_, _, e⟩ | ⟨hB', _⟩
      · exact e
      · rw [hB] at hB'; cases hB'
  | liftB hs _ =>
      rcases hs with ⟨_, h, _⟩ | ⟨h5', _, _⟩
      · rw [h4s] at h; cases h
      · rw [h5] at h5'; cases h5'
  | liftD hs _ =>
      rcases hs with ⟨_, h, _⟩ | ⟨h5', _, _⟩
      · rw [h4w] at h; cases h
      · rw [h5] at h5'; cases h5'
  | ext _ e => exact e

/-! ## Placement for the normal form -/

/-- A branch's label is above every label of a smaller tree. -/
theorem labels_mono {L L' : Tree} {c p : Pos}
    (h : ∃ b, c = b :: p ∧ ∀ q, L.Has q → ∀ d ∈ q, d < b) (hs : ∀ q, L'.Has q → L.Has q) :
    ∃ b, c = b :: p ∧ ∀ q, L'.Has q → ∀ d ∈ q, d < b :=
  h.imp fun _ h => ⟨h.1, fun q hq => h.2 q (hs q hq)⟩

namespace MFB

/-- ⭐**Placed for the normal form**: as `Placed`, but hypotheses and eigen formulas only within the
    tree on their focus's ancestors, and eigen formulas at their root's place. -/
def PlacedN : MFB σ → Tree → ℕ → Prop
  | atom x, L, sd => L.Has x.1.focus ∧ x.1.sd = sd ∧ x.1.past = [] ∧
      x.1.tree.PathLe L x.1.focus ∧ x.2.UpFree
  | top, _, _ => True
  | bot, _, _ => True
  | and A B, L, sd => A.PlacedN L sd ∧ B.PlacedN L sd
  | or A B, L, sd => A.PlacedN L sd ∧ B.PlacedN L sd
  | bind r T _ e B, L, sd => ∃ ℓ, L.at r.pos = some ℓ ∧ r.name = .free ℓ.entries.length ∧
      e.1.focus = r.pos ∧ e.1.tree.PathLe (L.modify (Layer.addE (.decl T)) r.pos) r.pos ∧
      B.PlacedN (L.modify (Layer.addE (.decl T)) r.pos) sd
  | opn y _ B, L, sd => (∃ X, L.Wit y X) ∧ B.PlacedN (L.modify (Layer.openF y) y.pos) sd
  | branch p c _ B, L, sd => L.Has p ∧ ¬ L.Has c ∧
      (∃ b, c = b :: p ∧ ∀ q, L.Has q → ∀ d ∈ q, d < b) ∧
      (∀ q, L.Has q → ¬ c <:+ q) ∧ B.PlacedN (L.add c false) sd

theorem PlacedN.neg : ∀ {M : MFB σ} {L : Tree} {sd : ℕ}, M.PlacedN L sd → M.neg.PlacedN L sd
  | atom _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, trivial⟩
  | top, _, _, _ => trivial
  | bot, _, _, _ => trivial
  | and _ _, _, _, h => ⟨h.1.neg, h.2.neg⟩
  | or _ _, _, _, h => ⟨h.1.neg, h.2.neg⟩
  | bind _ _ _ _ _, _, _, ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩ => ⟨ℓ, h₁, h₂, h₃, h₄, h₅.neg⟩
  | opn _ _ _, _, _, h => ⟨h.1, h.2.neg⟩
  | branch _ _ _ _, _, _, h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.neg⟩

/-- ⭐**`Placed` gives the normal form's placement**, when the strong laws keep their place. -/
theorem Placed.toN (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (h4s : ModalSys.FourStrong = false) (h4w : ModalSys.FourStrongW = false) :
    ∀ {M : MFB σ} {L : Tree} {sd : ℕ}, M.Placed false L sd → M.PlacedN L sd
  | atom x, _, _, h => ⟨h.1.sk.has _ x.1.here, h.2.1, h.2.2.1, h.1.pathLe _, h.2.2.2⟩
  | top, _, _, _ => trivial
  | bot, _, _, _ => trivial
  | and _ _, _, _, h => ⟨Placed.toN hB h5 h4s h4w h.1, Placed.toN hB h5 h4s h4w h.2⟩
  | or _ _, _, _, h => ⟨Placed.toN hB h5 h4s h4w h.1, Placed.toN hB h5 h4s h4w h.2⟩
  | bind _ _ _ _ _, _, _, ⟨ℓ, h₁, h₂, h₃, _, h₅, h₆⟩ =>
      ⟨ℓ, h₁, h₂, h₅.elim id fun h => h.elim (fun h => (CoverAt.eq hB h5 h4s h4w h).symm)
        fun h => absurd h.1 (by decide), h₃.pathLe _,
        Placed.toN hB h5 h4s h4w h₆⟩
  | opn _ _ _, _, _, h => ⟨h.1, Placed.toN hB h5 h4s h4w h.2⟩
  | branch _ _ _ _, _, _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Placed.toN hB h5 h4s h4w h.2.2.2.2⟩

/-- ⭐**No piece at a place in `D`**: hypotheses, binders, openings and branches (both ends). -/
def Away (D : Pos → Prop) : MFB σ → Prop
  | atom x => ¬ D x.1.focus
  | top => True
  | bot => True
  | and A B => A.Away D ∧ B.Away D
  | or A B => A.Away D ∧ B.Away D
  | bind r _ _ _ B => ¬ D r.pos ∧ B.Away D
  | opn y _ B => ¬ D y.pos ∧ B.Away D
  | branch p c _ B => ¬ D p ∧ ¬ D c ∧ B.Away D

theorem Away.neg {D : Pos → Prop} : ∀ {M : MFB σ}, M.Away D → M.neg.Away D
  | atom _, h => h
  | top, _ => trivial
  | bot, _ => trivial
  | and _ _, h => ⟨h.1.neg, h.2.neg⟩
  | or _ _, h => ⟨h.1.neg, h.2.neg⟩
  | bind _ _ _ _ _, h => ⟨h.1, h.2.neg⟩
  | opn _ _ _, h => ⟨h.1, h.2.neg⟩
  | branch _ _ _ _, h => ⟨h.1, h.2.1, h.2.2.neg⟩

end MFB

/-! ## Agreement away from a set of places -/

section agree

variable {Mdl : Model.{0} σ}

/-- ⭐**Two environments agree on a tree away from `D`.** -/
structure Env.AgreeOff (D : Pos → Prop) (L : Tree) (η η' : Env Mdl) : Prop where
  world : ∀ p, L.Has p → ¬ D p → η.world p = η'.world p
  root : ∀ r : Root, L.Typed r → ¬ D r.pos → η.root r = η'.root r

namespace Env.AgreeOff

variable {D : Pos → Prop} {L : Tree} {η η' : Env Mdl}

/-- Away from `D` and upward closed, agreement on a place's ancestors. -/
theorem toP (hD : ∀ a q : Pos, a <:+ q → D a → D q) (h : Env.AgreeOff D L η η') {F : Pos}
    (hF : ¬ D F) : Env.AgreeP L F η η' :=
  ⟨fun p hp hL => h.world p hL fun hd => hF (hD p F hp hd),
    fun r hr hL => h.root r hL fun hd => hF (hD _ F hr hd)⟩

theorem set {r : Root} {T : VarType} {ℓ : Layer} (h : Env.AgreeOff D L η η')
    (hℓ : L.at r.pos = some ℓ) (hn : r.name = .free ℓ.entries.length) (o : Mdl.frame.Obj) :
    Env.AgreeOff D (L.modify (Layer.addE (.decl T)) r.pos) (η.set r o) (η'.set r o) := by
  refine ⟨fun p hp hd =>
    h.world p ((Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl).mp hp) hd,
    fun r' hr hd => ?_⟩
  simp only [Env.set]
  split_ifs with e
  · rfl
  · refine h.root r' ?_ hd
    rwa [Tree.Typed, Tree.entry_addE_ne hℓ (fun e' => e (e'.trans (by rw [← hn]))), ← Tree.Typed]
      at hr

theorem push {c : Pos} (h : Env.AgreeOff D L η η') (v : Mdl.frame.W) :
    Env.AgreeOff D (L.add c false) (η.push c v) (η'.push c v) := by
  refine ⟨fun p hp hd => ?_, fun r hr hd => ?_⟩
  · simp only [Env.push]
    split_ifs with e
    · rfl
    · exact h.world p ((Tree.has_add hp).resolve_left e) hd
  · simp only [Env.push]
    split_ifs with e
    · rfl
    · exact h.root r (hr.imp fun _ h => (Tree.entry_add h).2) hd

theorem openF {y : VarSymb} (h : Env.AgreeOff D L η η') :
    Env.AgreeOff D (L.modify (Layer.openF y) y.pos) η η' :=
  ⟨fun p hp hd => h.world p ((Tree.has_modify (f := Layer.openF y) fun _ => rfl).mp hp) hd,
    fun r hr hd => h.root r (by rwa [Tree.Typed, Tree.entry_openF] at hr) hd⟩

end Env.AgreeOff

/-- On a place's ancestors, agreement passes to a tree whose layers there are within. -/
theorem Env.AgreeP.ofPathLe {L L₀ : Tree} {F : Pos} {η η' : Env Mdl} (h : Env.AgreeP L F η η')
    (hL : L₀.PathLe L F) : Env.AgreeP L₀ F η η' :=
  ⟨fun p hp hp' => h.world p hp ((hL p hp).has hp'),
    fun r hr hr' => h.root r hr ((hL _ hr).typed hr')⟩

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐⭐**The readings agree on environments that differ only in `D`**, for a multiformula placed
    for the normal form with no piece there (K, D, T, 4). -/
theorem MFB.agreeOff {D : Pos → Prop} (hD : ∀ a q : Pos, a <:+ q → D a → D q) :
    ∀ (M : MFB σ) {L : Tree} {sd : ℕ} {η η' : Env Mdl}, M.PlacedN L sd → M.Away D →
      Env.AgreeOff D L η η' →
      (M.satL η ↔ M.satL η') ∧ (M.satR η ↔ M.satR η') ∧ (M.satP η ↔ M.satP η')
  | .atom x, _, _, _, _, hP, hA, h => by
      have := sat_agreeP hB h5 x.2 ((h.toP hD hA).ofPathLe hP.2.2.2.1)
      exact ⟨this, this, this⟩
  | .top, _, _, _, _, _, _, _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | .bot, _, _, _, _, _, _, _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | .and A B, _, _, _, _, hP, hA, h => by
      obtain ⟨a₁, a₂, a₃⟩ := MFB.agreeOff hD A hP.1 hA.1 h
      obtain ⟨b₁, b₂, b₃⟩ := MFB.agreeOff hD B hP.2 hA.2 h
      exact ⟨and_congr a₁ b₁, and_congr a₂ b₂, and_congr a₃ b₃⟩
  | .or A B, _, _, _, _, hP, hA, h => by
      obtain ⟨a₁, a₂, a₃⟩ := MFB.agreeOff hD A hP.1 hA.1 h
      obtain ⟨b₁, b₂, b₃⟩ := MFB.agreeOff hD B hP.2 hA.2 h
      exact ⟨or_congr a₁ b₁, or_congr a₂ b₂, or_congr a₃ b₃⟩
  | .bind r T f e B, L, _, η, η', ⟨ℓ, hℓ, hn, he, heP, hP⟩, hA, h => by
      have hw : η.world r.pos = η'.world r.pos := h.world _ ⟨ℓ, hℓ⟩ hA.1
      have ih : ∀ o : Mdl.frame.Obj, _ := fun o => MFB.agreeOff hD B hP hA.2 (h.set hℓ hn o)
      have hs : ∀ o : Mdl.frame.Obj, sat (η.set r o) e.2 ↔ sat (η'.set r o) e.2 := fun o =>
        sat_agreeP hB h5 e.2 (he ▸ ((((h.set hℓ hn (T := T) o).toP hD hA.1).ofPathLe
          (he ▸ heP))))
      cases f
      · simp only [satL, satR, satP]
        refine ⟨?_, ?_, ?_⟩
        · rw [Frame.forall_dom (P := fun o => B.satL (η.set r o)),
            Frame.forall_dom (P := fun o => B.satL (η'.set r o)), hw]
          exact forall_congr' fun o => imp_congr_right fun _ => imp_congr_right fun _ => (ih o).1
        · rw [Frame.forall_dom (P := fun o => ¬ sat (η.set r o) e.2),
            Frame.forall_dom (P := fun o => ¬ sat (η'.set r o) e.2),
            Frame.exists_dom (P := fun o => sat (η.set r o) e.2 ∧ B.satR (η.set r o)),
            Frame.exists_dom (P := fun o => sat (η'.set r o) e.2 ∧ B.satR (η'.set r o)), hw]
          refine or_congr (forall_congr' fun o => imp_congr_right fun _ =>
            imp_congr_right fun _ => not_congr (hs o)) (exists_congr fun o =>
              and_congr_right fun _ => and_congr_right fun _ => and_congr (hs o) (ih o).2.1)
        · rw [Frame.forall_dom (P := fun o => B.satP (η.set r o)),
            Frame.forall_dom (P := fun o => B.satP (η'.set r o)), hw]
          exact forall_congr' fun o => imp_congr_right fun _ => imp_congr_right fun _ =>
            (ih o).2.2
      · simp only [satL, satR, satP]
        refine ⟨?_, ?_, ?_⟩
        · rw [Frame.exists_dom (P := fun o => sat (η.set r o) e.2),
            Frame.exists_dom (P := fun o => sat (η'.set r o) e.2),
            Frame.forall_dom (P := fun o => sat (η.set r o) e.2 → B.satL (η.set r o)),
            Frame.forall_dom (P := fun o => sat (η'.set r o) e.2 → B.satL (η'.set r o)), hw]
          refine and_congr (exists_congr fun o => and_congr_right fun _ =>
            and_congr_right fun _ => hs o) (forall_congr' fun o => imp_congr_right fun _ =>
              imp_congr_right fun _ => imp_congr (hs o) (ih o).1)
        · rw [Frame.exists_dom (P := fun o => B.satR (η.set r o)),
            Frame.exists_dom (P := fun o => B.satR (η'.set r o)), hw]
          exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ =>
            (ih o).2.1
        · rw [Frame.exists_dom (P := fun o => B.satP (η.set r o)),
            Frame.exists_dom (P := fun o => B.satP (η'.set r o)), hw]
          exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ =>
            (ih o).2.2
  | .opn y f B, _, _, η, η', hP, hA, h => by
      have hg : (η.get y).isSome = (η'.get y).isSome := by
        obtain ⟨X, hX⟩ := hP.1
        rw [Env.get_agreeP_wit hB h5 (h.toP hD hA.1) hX (List.suffix_refl _)]
      obtain ⟨b₁, b₂, b₃⟩ := MFB.agreeOff hD B hP.2 hA.2 h.openF
      cases f <;> simp only [satL, satR, satP, hg] <;>
        exact ⟨by rw [b₁], by rw [b₂], by rw [b₃]⟩
  | .branch p c f B, _, _, η, η', hP, hA, h => by
      have hw : η.world p = η'.world p := h.world p hP.1 hA.1
      have ih : ∀ v, _ := fun v => MFB.agreeOff hD B hP.2.2.2.2 hA.2.2 (h.push (c := c) v)
      cases f <;> simp only [satL, satR, satP, hw]
      · exact ⟨forall_congr' fun v => imp_congr_right fun _ => (ih v).1,
          forall_congr' fun v => imp_congr_right fun _ => (ih v).2.1,
          forall_congr' fun v => imp_congr_right fun _ => (ih v).2.2⟩
      · exact ⟨exists_congr fun v => and_congr_right fun _ => (ih v).1,
          exists_congr fun v => and_congr_right fun _ => (ih v).2.1,
          exists_congr fun v => and_congr_right fun _ => (ih v).2.2⟩

end agree

/-! ## Environments that differ only in a set of places -/

section off

variable {Mdl : Model.{0} σ}

/-- ⭐**Two environments differ only in `D`**: the same worlds and roots everywhere else. -/
structure Env.Off (D : Pos → Prop) (η η' : Env Mdl) : Prop where
  world : ∀ p, ¬ D p → η.world p = η'.world p
  root : ∀ r : Root, ¬ D r.pos → η.root r = η'.root r

namespace Env.Off

variable {D : Pos → Prop} {η η' η'' : Env Mdl}

theorem refl (D : Pos → Prop) (η : Env Mdl) : Env.Off D η η := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem symm (h : Env.Off D η η') : Env.Off D η' η :=
  ⟨fun p hp => (h.world p hp).symm, fun r hr => (h.root r hr).symm⟩

theorem trans (h : Env.Off D η η') (h' : Env.Off D η' η'') : Env.Off D η η'' :=
  ⟨fun p hp => (h.world p hp).trans (h'.world p hp),
    fun r hr => (h.root r hr).trans (h'.root r hr)⟩

theorem agreeOff (h : Env.Off D η η') (L : Tree) : Env.AgreeOff D L η η' :=
  ⟨fun p _ hp => h.world p hp, fun r _ hr => h.root r hr⟩

theorem set_in {r : Root} (hr : D r.pos) (o : Mdl.frame.Obj) : Env.Off D η (η.set r o) :=
  ⟨fun _ _ => rfl, fun r' hr' => by
    simp only [Env.set]
    split_ifs with e
    · subst e; exact absurd hr hr'
    · rfl⟩

theorem push_in {c : Pos} (hc : D c) (v : Mdl.frame.W) : Env.Off D η (η.push c v) :=
  ⟨fun p hp => by
    simp only [Env.push]
    split_ifs with e
    · subst e; exact absurd hc hp
    · rfl, fun r hr => by
    simp only [Env.push]
    split_ifs with e
    · rw [e] at hr; exact absurd hc hr
    · rfl⟩

theorem set (h : Env.Off D η η') (r : Root) (o : Mdl.frame.Obj) :
    Env.Off D (η.set r o) (η'.set r o) :=
  ⟨h.world, fun r' hr' => by
    simp only [Env.set]
    split_ifs
    · rfl
    · exact h.root r' hr'⟩

end Env.Off

/-- Setting two different roots commutes. -/
theorem Env.set_comm (η : Env Mdl) {r r' : Root} (h : r ≠ r') (o o' : Mdl.frame.Obj) :
    (η.set r o).set r' o' = (η.set r' o').set r o := by
  simp only [Env.set, Env.mk.injEq, true_and]
  funext r''
  split_ifs with e₁ e₂ <;> first | rfl | (subst e₁; subst e₂; exact absurd rfl h)

/-- A new position and a root elsewhere commute. -/
theorem Env.push_set (η : Env Mdl) {r : Root} {c : Pos} (h : r.pos ≠ c) (o : Mdl.frame.Obj)
    (v : Mdl.frame.W) : (η.set r o).push c v = (η.push c v).set r o := by
  simp only [Env.set, Env.push, Env.mk.injEq, true_and]
  funext r''
  split_ifs with e₁ e₂ <;> first | rfl | (subst e₂; exact absurd e₁ h)

end off

/-! ## One-hole contexts -/

/-- ⭐**A multiformula with one hole.** -/
inductive Hole (σ : Signature) : Type where
  | here
  | andL (K : Hole σ) (B : MFB σ)
  | andR (A : MFB σ) (K : Hole σ)
  | orL (K : Hole σ) (B : MFB σ)
  | orR (A : MFB σ) (K : Hole σ)
  | bind (r : Root) (T : VarType) (first : Bool) (e : Hyp σ) (K : Hole σ)
  | opn (y : VarSymb) (first : Bool) (K : Hole σ)
  | branch (p c : Pos) (first : Bool) (K : Hole σ)

namespace Hole

/-- The hole filled. -/
def plug : Hole σ → MFB σ → MFB σ
  | here, N => N
  | andL K B, N => .and (K.plug N) B
  | andR A K, N => .and A (K.plug N)
  | orL K B, N => .or (K.plug N) B
  | orR A K, N => .or A (K.plug N)
  | bind r T f e K, N => .bind r T f e (K.plug N)
  | opn y f K, N => .opn y f (K.plug N)
  | branch p c f K, N => .branch p c f (K.plug N)

/-- Its negation. -/
def neg : Hole σ → Hole σ
  | here => here
  | andL K B => orL K.neg B.neg
  | andR A K => orR A.neg K.neg
  | orL K B => andL K.neg B.neg
  | orR A K => andR A.neg K.neg
  | bind r T f e K => bind r T (!f) e K.neg
  | opn y f K => opn y (!f) K.neg
  | branch p c f K => branch p c (!f) K.neg

theorem plug_neg : ∀ (K : Hole σ) (N : MFB σ), (K.plug N).neg = K.neg.plug N.neg
  | here, _ => rfl
  | andL K _, N => by simp only [plug, neg, MFB.neg, plug_neg K N]
  | andR _ K, N => by simp only [plug, neg, MFB.neg, plug_neg K N]
  | orL K _, N => by simp only [plug, neg, MFB.neg, plug_neg K N]
  | orR _ K, N => by simp only [plug, neg, MFB.neg, plug_neg K N]
  | bind _ _ _ _ K, N => by simp only [plug, neg, MFB.neg, plug_neg K N]
  | opn _ _ K, N => by simp only [plug, neg, MFB.neg, plug_neg K N]
  | branch _ _ _ K, N => by simp only [plug, neg, MFB.neg, plug_neg K N]

/-- ⭐**The hole's path stays in `D`**: its binders, openings and new branches are there. -/
def PathIn (D : Pos → Prop) : Hole σ → Prop
  | here => True
  | andL K _ => K.PathIn D
  | andR _ K => K.PathIn D
  | orL K _ => K.PathIn D
  | orR _ K => K.PathIn D
  | bind r _ _ _ K => D r.pos ∧ K.PathIn D
  | opn y _ K => D y.pos ∧ K.PathIn D
  | branch _ c _ K => D c ∧ K.PathIn D

theorem PathIn.neg {D : Pos → Prop} : ∀ {K : Hole σ}, K.PathIn D → K.neg.PathIn D
  | here, _ => trivial
  | andL K _, h => PathIn.neg (K := K) h
  | andR _ K, h => PathIn.neg (K := K) h
  | orL K _, h => PathIn.neg (K := K) h
  | orR _ K, h => PathIn.neg (K := K) h
  | bind _ _ _ _ _, h => ⟨h.1, PathIn.neg h.2⟩
  | opn _ _ _, h => ⟨h.1, PathIn.neg h.2⟩
  | branch _ _ _ _, h => ⟨h.1, PathIn.neg h.2⟩

theorem PathIn.univ : ∀ (K : Hole σ), K.PathIn fun _ => True
  | here => trivial
  | andL K _ => PathIn.univ K
  | andR _ K => PathIn.univ K
  | orL K _ => PathIn.univ K
  | orR _ K => PathIn.univ K
  | bind _ _ _ _ K => ⟨trivial, PathIn.univ K⟩
  | opn _ _ K => ⟨trivial, PathIn.univ K⟩
  | branch _ _ _ K => ⟨trivial, PathIn.univ K⟩

variable {Mdl : Model.{0} σ} {D : Pos → Prop}

/-- ⭐**Monotone in the hole**, where the environments reached differ from the start only in `D`. -/
theorem monoL : ∀ (K : Hole σ), K.PathIn D → ∀ {N N' : MFB σ} {η₀ η : Env Mdl},
    Env.Off D η₀ η → (∀ η', Env.Off D η₀ η' → N.satL η' → N'.satL η') →
    (K.plug N).satL η → (K.plug N').satL η
  | here, _, _, _, _, _, ho, hN, h => hN _ ho h
  | andL K _, hK, _, _, _, _, ho, hN, h => ⟨monoL K hK ho hN h.1, h.2⟩
  | andR _ K, hK, _, _, _, _, ho, hN, h => ⟨h.1, monoL K hK ho hN h.2⟩
  | orL K _, hK, _, _, _, _, ho, hN, h => h.imp_left (monoL K hK ho hN)
  | orR _ K, hK, _, _, _, _, ho, hN, h => h.imp_right (monoL K hK ho hN)
  | bind _ _ true _ K, hK, _, _, _, _, ho, hN, h =>
      ⟨h.1, fun o he => monoL K hK.2 (ho.trans (Env.Off.set_in hK.1 _)) hN (h.2 o he)⟩
  | bind _ _ false _ K, hK, _, _, _, _, ho, hN, h =>
      fun o => monoL K hK.2 (ho.trans (Env.Off.set_in hK.1 _)) hN (h o)
  | opn _ true K, hK, _, _, _, _, ho, hN, h => ⟨h.1, monoL K hK.2 ho hN h.2⟩
  | opn _ false K, hK, _, _, _, _, ho, hN, h => fun hs => monoL K hK.2 ho hN (h hs)
  | branch _ _ true K, hK, _, _, _, _, ho, hN, ⟨v, hv, h⟩ =>
      ⟨v, hv, monoL K hK.2 (ho.trans (Env.Off.push_in hK.1 _)) hN h⟩
  | branch _ _ false K, hK, _, _, _, _, ho, hN, h =>
      fun v hv => monoL K hK.2 (ho.trans (Env.Off.push_in hK.1 _)) hN (h v hv)

theorem monoR : ∀ (K : Hole σ), K.PathIn D → ∀ {N N' : MFB σ} {η₀ η : Env Mdl},
    Env.Off D η₀ η → (∀ η', Env.Off D η₀ η' → N.satR η' → N'.satR η') →
    (K.plug N).satR η → (K.plug N').satR η
  | here, _, _, _, _, _, ho, hN, h => hN _ ho h
  | andL K _, hK, _, _, _, _, ho, hN, h => ⟨monoR K hK ho hN h.1, h.2⟩
  | andR _ K, hK, _, _, _, _, ho, hN, h => ⟨h.1, monoR K hK ho hN h.2⟩
  | orL K _, hK, _, _, _, _, ho, hN, h => h.imp_left (monoR K hK ho hN)
  | orR _ K, hK, _, _, _, _, ho, hN, h => h.imp_right (monoR K hK ho hN)
  | bind _ _ true _ K, hK, _, _, _, _, ho, hN, ⟨o, h⟩ =>
      ⟨o, monoR K hK.2 (ho.trans (Env.Off.set_in hK.1 _)) hN h⟩
  | bind _ _ false _ K, hK, _, _, _, _, ho, hN, h =>
      h.imp_right fun ⟨o, he, h⟩ => ⟨o, he, monoR K hK.2 (ho.trans (Env.Off.set_in hK.1 _)) hN h⟩
  | opn _ true K, hK, _, _, _, _, ho, hN, h => ⟨h.1, monoR K hK.2 ho hN h.2⟩
  | opn _ false K, hK, _, _, _, _, ho, hN, h => fun hs => monoR K hK.2 ho hN (h hs)
  | branch _ _ true K, hK, _, _, _, _, ho, hN, ⟨v, hv, h⟩ =>
      ⟨v, hv, monoR K hK.2 (ho.trans (Env.Off.push_in hK.1 _)) hN h⟩
  | branch _ _ false K, hK, _, _, _, _, ho, hN, h =>
      fun v hv => monoR K hK.2 (ho.trans (Env.Off.push_in hK.1 _)) hN (h v hv)

end Hole

/-! ## Carrying a hole under a new binder -/

/-- The siblings read alike with the new root set. -/
def SibOK (x : Root) (B B' : MFB σ) : Prop :=
  ∀ (Mdl : Model.{0} σ) (η : Env Mdl) (o : Mdl.frame.Obj),
    (B.satL η ↔ B'.satL (η.set x o)) ∧ (B.satR η ↔ B'.satR (η.set x o))

/-- An eigen formula on the path does not read the new root. -/
def EigOK (x : Root) (e : Hyp σ) : Prop :=
  ∀ (Mdl : Model.{0} σ) (η : Env Mdl) (o : Mdl.frame.Obj), sat η e.2 ↔ sat (η.set x o) e.2

/-- A witness on the path does not read the new root. -/
def OpnOK (σ : Signature) (x : Root) (y : VarSymb) : Prop :=
  ∀ (Mdl : Model.{0} σ) (η : Env Mdl) (o : Mdl.frame.Obj), (η.set x o).get y = η.get y

namespace Hole

/-- ⭐**Two holes alike under a new root `x`**: the same path (none of it at `x`, nothing on it
    reading `x`), the siblings reading alike once `x` is set. -/
inductive Corr (x : Root) : Hole σ → Hole σ → Prop
  | here : Corr x here here
  | andL {K K' : Hole σ} {B B' : MFB σ} : Corr x K K' → SibOK x B B' →
      Corr x (andL K B) (andL K' B')
  | andR {K K' : Hole σ} {A A' : MFB σ} : Corr x K K' → SibOK x A A' →
      Corr x (andR A K) (andR A' K')
  | orL {K K' : Hole σ} {B B' : MFB σ} : Corr x K K' → SibOK x B B' →
      Corr x (orL K B) (orL K' B')
  | orR {K K' : Hole σ} {A A' : MFB σ} : Corr x K K' → SibOK x A A' →
      Corr x (orR A K) (orR A' K')
  | bind {K K' : Hole σ} {r : Root} {T : VarType} {f : Bool} {e : Hyp σ} : Corr x K K' →
      x ≠ r → EigOK x e → Corr x (bind r T f e K) (bind r T f e K')
  | opn {K K' : Hole σ} {y : VarSymb} {f : Bool} : Corr x K K' → OpnOK σ x y →
      Corr x (opn y f K) (opn y f K')
  | branch {K K' : Hole σ} {p c : Pos} {f : Bool} : Corr x K K' → x.pos ≠ c →
      Corr x (branch p c f K) (branch p c f K')

variable {Mdl : Model.{0} σ} {D : Pos → Prop} {x : Root} {o : Mdl.frame.Obj}

/-- ⭐**Transport under a new root**, the first reading. -/
theorem transportL : ∀ {K K' : Hole σ}, Corr x K K' → K.PathIn D → ∀ {N N' : MFB σ}
    {η₀ η : Env Mdl}, Env.Off D η₀ η →
    (∀ η₁, Env.Off D η₀ η₁ → N.satL η₁ → N'.satL (η₁.set x o)) →
    (K.plug N).satL η → (K'.plug N').satL (η.set x o)
  | _, _, .here, _, _, _, _, _, ho, hN, h => hN _ ho h
  | _, _, .andL hK hs, hP, _, _, _, η, ho, hN, h =>
      ⟨transportL hK hP ho hN h.1, ((hs Mdl η o).1).mp h.2⟩
  | _, _, .andR hK hs, hP, _, _, _, η, ho, hN, h =>
      ⟨((hs Mdl η o).1).mp h.1, transportL hK hP ho hN h.2⟩
  | _, _, .orL hK hs, hP, _, _, _, η, ho, hN, h =>
      h.imp (transportL hK hP ho hN) ((hs Mdl η o).1).mp
  | _, _, .orR hK hs, hP, _, _, _, η, ho, hN, h =>
      h.imp ((hs Mdl η o).1).mp (transportL hK hP ho hN)
  | _, _, .bind (f := true) hK hxr he, hP, _, _, _, η, ho, hN, h => by
      obtain ⟨⟨o', he'⟩, hall⟩ := h
      refine ⟨⟨o', ?_⟩, fun o' he'' => ?_⟩
      · rw [Env.set_comm _ hxr]; exact (he Mdl _ o).mp he'
      · rw [Env.set_comm _ hxr] at he'' ⊢
        exact transportL hK hP.2 (ho.trans (Env.Off.set_in hP.1 _)) hN
          (hall o' ((he Mdl _ o).mpr he''))
  | _, _, .bind (f := false) hK hxr _, hP, _, _, _, η, ho, hN, h => fun o' => by
      rw [Env.set_comm _ hxr]
      exact transportL hK hP.2 (ho.trans (Env.Off.set_in hP.1 _)) hN (h o')
  | _, _, .opn (f := true) hK hy, hP, _, _, _, η, ho, hN, h => by
      refine ⟨?_, transportL hK hP.2 ho hN h.2⟩
      change ((η.set x o).get _).isSome
      rw [hy Mdl η o]; exact h.1
  | _, _, .opn (f := false) hK hy, hP, _, _, _, η, ho, hN, h => fun hs => by
      change ((η.set x o).get _).isSome at hs
      rw [hy Mdl η o] at hs
      exact transportL hK hP.2 ho hN (h hs)
  | _, _, .branch (f := true) hK hxc, hP, _, _, _, η, ho, hN, ⟨v, hv, h⟩ =>
      ⟨v, hv, by
        rw [Env.push_set _ hxc]
        exact transportL hK hP.2 (ho.trans (Env.Off.push_in hP.1 _)) hN h⟩
  | _, _, .branch (f := false) hK hxc, hP, _, _, _, η, ho, hN, h => fun v hv => by
      rw [Env.push_set _ hxc]
      exact transportL hK hP.2 (ho.trans (Env.Off.push_in hP.1 _)) hN (h v hv)

/-- ⭐**Transport back from under a new root**, the second reading. -/
theorem transportR : ∀ {K K' : Hole σ}, Corr x K K' → K.PathIn D → ∀ {N N' : MFB σ}
    {η₀ η : Env Mdl}, Env.Off D η₀ η →
    (∀ η₁, Env.Off D η₀ η₁ → N'.satR (η₁.set x o) → N.satR η₁) →
    (K'.plug N').satR (η.set x o) → (K.plug N).satR η
  | _, _, .here, _, _, _, _, _, ho, hN, h => hN _ ho h
  | _, _, .andL hK hs, hP, _, _, _, η, ho, hN, h =>
      ⟨transportR hK hP ho hN h.1, ((hs Mdl η o).2).mpr h.2⟩
  | _, _, .andR hK hs, hP, _, _, _, η, ho, hN, h =>
      ⟨((hs Mdl η o).2).mpr h.1, transportR hK hP ho hN h.2⟩
  | _, _, .orL hK hs, hP, _, _, _, η, ho, hN, h =>
      h.imp (transportR hK hP ho hN) ((hs Mdl η o).2).mpr
  | _, _, .orR hK hs, hP, _, _, _, η, ho, hN, h =>
      h.imp ((hs Mdl η o).2).mpr (transportR hK hP ho hN)
  | _, _, .bind (f := true) hK hxr _, hP, _, _, _, η, ho, hN, ⟨o', h⟩ => by
      rw [Env.set_comm _ hxr] at h
      exact ⟨o', transportR hK hP.2 (ho.trans (Env.Off.set_in hP.1 _)) hN h⟩
  | _, _, .bind (f := false) hK hxr he, hP, _, _, _, η, ho, hN, h => by
      rcases h with h | ⟨o', he', h⟩
      · exact Or.inl fun o' he' => h o' (by rw [Env.set_comm _ hxr]; exact (he Mdl _ o).mp he')
      · rw [Env.set_comm _ hxr] at he' h
        exact Or.inr ⟨o', (he Mdl _ o).mpr he',
          transportR hK hP.2 (ho.trans (Env.Off.set_in hP.1 _)) hN h⟩
  | _, _, .opn (f := true) hK hy, hP, _, _, _, η, ho, hN, h => by
      refine ⟨?_, transportR hK hP.2 ho hN h.2⟩
      have := h.1
      change ((η.set x o).get _).isSome at this
      rwa [hy Mdl η o] at this
  | _, _, .opn (f := false) hK hy, hP, _, _, _, η, ho, hN, h => fun hs => by
      refine transportR hK hP.2 ho hN (h ?_)
      rwa [hy Mdl η o]
  | _, _, .branch (f := true) hK hxc, hP, _, _, _, η, ho, hN, ⟨v, hv, h⟩ =>
      ⟨v, hv, by
        rw [Env.push_set _ hxc] at h
        exact transportR hK hP.2 (ho.trans (Env.Off.push_in hP.1 _)) hN h⟩
  | _, _, .branch (f := false) hK hxc, hP, _, _, _, η, ho, hN, h => fun v hv => by
      have h' := h v hv
      rw [Env.push_set _ hxc] at h'
      exact transportR hK hP.2 (ho.trans (Env.Off.push_in hP.1 _)) hN h'

end Hole

/-! ## Sandwiches -/

/-- ⭐**`M'` lies between `M`'s readings**: the first reading passes from `M` to `M'`, the second
    back.  A tree interpolant may be replaced by one between its readings. -/
def MFB.Sand (M M' : MFB σ) : Prop :=
  ∀ (Mdl : Model.{0} σ) (η : Env Mdl), (M.satL η → M'.satL η) ∧ (M'.satR η → M.satR η)

namespace MFB.Sand

theorem refl (M : MFB σ) : M.Sand M := fun _ _ => ⟨id, id⟩

theorem trans {M M' M'' : MFB σ} (h : M.Sand M') (h' : M'.Sand M'') : M.Sand M'' :=
  fun Mdl η => ⟨fun a => (h' Mdl η).1 ((h Mdl η).1 a), fun a => (h Mdl η).2 ((h' Mdl η).2 a)⟩

/-- A sandwich is one between the negations. -/
theorem neg {M M' : MFB σ} (h : M.Sand M') : M.neg.Sand M'.neg := fun Mdl η =>
  ⟨fun a => (MFB.neg_sat M' η).2.mpr fun h' => (MFB.neg_sat M η).2.mp a ((h Mdl η).2 h'),
    fun a => (MFB.neg_sat M η).1.mpr fun h' => (MFB.neg_sat M' η).1.mp a ((h Mdl η).1 h')⟩

/-- ⭐**Sandwiches pass into any context.** -/
theorem plug {N N' : MFB σ} (h : N.Sand N') (K : Hole σ) : (K.plug N).Sand (K.plug N') :=
  fun Mdl η =>
    ⟨Hole.monoL K (Hole.PathIn.univ K) (Env.Off.refl _ η)
        (fun η' _ => (h Mdl η').1),
      Hole.monoR K (Hole.PathIn.univ K) (Env.Off.refl _ η) (fun η' _ => (h Mdl η').2)⟩

end MFB.Sand

/-- A sandwich is a tree interpolant's replacement. -/
def TItp.sand {C : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (I : TItp C Δ₁ Θ₁ Δ₂ Θ₂) {M' : MFB σ}
    (h : I.M.Sand M')
    (occ : ∀ r, M'.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)) :
    TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  M := M'
  occ := occ
  right Mdl η hη hΔ := (I.right Mdl η hη hΔ).imp_right (h Mdl η).1
  left Mdl η hη hΔ hM := I.left Mdl η hη hΔ ((h Mdl η).2 hM)

/-- The first part's binder, objects as objects. -/
theorem satL_bind_true {Mdl : Model.{0} σ} (r : Root) (T : VarType) (e : Hyp σ) (B : MFB σ)
    (η : Env Mdl) : (MFB.bind r T true e B).satL η ↔
      (∃ o : Mdl.frame.Obj, o.1 = η.world r.pos ∧ o.2.1 = T ∧ sat (η.set r o) e.2) ∧
        ∀ o : Mdl.frame.Obj, o.1 = η.world r.pos → o.2.1 = T → sat (η.set r o) e.2 →
          B.satL (η.set r o) := by
  simp only [MFB.satL]
  rw [Frame.exists_dom (P := fun o => sat (η.set r o) e.2),
    Frame.forall_dom (P := fun o => sat (η.set r o) e.2 → B.satL (η.set r o))]

/-! ## The pulls -/

section pulls

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

variable {D : Pos → Prop} (hD : ∀ a q : Pos, a <:+ q → D a → D q)
include hD

/-- An eigen formula at a place away from `D` reads alike on environments differing in `D`. -/
theorem sat_off {Mdl : Model.{0} σ} {η η' : Env Mdl} (ho : Env.Off D η η') {e : Hyp σ}
    (hF : ¬ D e.1.focus) : sat η e.2 ↔ sat η' e.2 :=
  sat_agreeP hB h5 e.2 ((ho.agreeOff e.1.tree).toP hD hF)

/-- ⭐**Pulling a closed piece out**: `K[S] ⇝ (S ∧ K[⊤]) ∨ K[⊥]`, for `S` away from `D` and `K`'s
    path in `D`. -/
theorem sand_closed {K : Hole σ} (hK : K.PathIn D) {S : MFB σ} {L : Tree} {sd : ℕ}
    (hS : S.PlacedN L sd) (hA : S.Away D) :
    (K.plug S).Sand (.or (.and S (K.plug .top)) (K.plug .bot)) := fun Mdl η => by
  have inv : ∀ η', Env.Off D η η' →
      (S.satL η ↔ S.satL η') ∧ (S.satR η ↔ S.satR η') ∧ (S.satP η ↔ S.satP η') :=
    fun η' ho => MFB.agreeOff hB h5 hD S hS hA (ho.agreeOff L)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hs : S.satL η
    · exact Or.inl ⟨hs, Hole.monoL K hK (N' := .top) (Env.Off.refl _ η)
        (fun _ _ _ => trivial) h⟩
    · exact Or.inr (Hole.monoL K hK (N' := .bot) (Env.Off.refl _ η)
        (fun η' ho h' => hs ((inv η' ho).1.mpr h')) h)
  · rcases h with ⟨hs, h⟩ | h
    · exact Hole.monoR K hK (N := .top) (Env.Off.refl _ η)
        (fun η' ho _ => (inv η' ho).2.1.mp hs) h
    · exact Hole.monoR K hK (N := .bot) (Env.Off.refl _ η) (fun _ _ (h' : False) => h'.elim) h

/-- ⭐**Pulling an opening out, first part**: `K[◇⁰_y B] ⇝ K[⊥] ∨ ◇⁰_y K[B]`. -/
theorem sand_opn_first {K : Hole σ} (hK : K.PathIn D) {y : VarSymb} {L : Tree} {X : VarType}
    (hy : L.Wit y X) (hyD : ¬ D y.pos) (B : MFB σ) :
    (K.plug (.opn y true B)).Sand (.or (K.plug .bot) (.opn y true (K.plug B))) := fun Mdl η => by
  have inv : ∀ η', Env.Off D η η' → η.get y = η'.get y := fun η' ho =>
    Env.get_agreeP_wit hB h5 ((ho.agreeOff L).toP hD hyD) hy (List.suffix_refl _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hs : (η.get y).isSome
    · exact Or.inr ⟨hs, Hole.monoL K hK (N := .opn y true B) (N' := B) (Env.Off.refl _ η)
        (fun _ _ h' => h'.2) h⟩
    · exact Or.inl (Hole.monoL K hK (N := .opn y true B) (N' := .bot) (Env.Off.refl _ η)
        (fun η' ho h' => hs (by rw [inv η' ho]; exact h'.1)) h)
  · rcases h with h | ⟨hs, h⟩
    · exact Hole.monoR K hK (N := .bot) (Env.Off.refl _ η) (fun _ _ (h' : False) => h'.elim) h
    · exact Hole.monoR K hK (N := B) (N' := .opn y true B) (Env.Off.refl _ η)
        (fun η' ho h' => ⟨by rw [← inv η' ho]; exact hs, h'⟩) h

/-- ⭐**Pulling an opening out, second part**: `K[◇⁰_y ⊤ → B] ⇝ K[⊤] ∧ (◇⁰_y ⊤ → K[B])`. -/
theorem sand_opn_second {K : Hole σ} (hK : K.PathIn D) {y : VarSymb} {L : Tree} {X : VarType}
    (hy : L.Wit y X) (hyD : ¬ D y.pos) (B : MFB σ) :
    (K.plug (.opn y false B)).Sand (.and (K.plug .top) (.opn y false (K.plug B))) :=
  fun Mdl η => by
  have inv : ∀ η', Env.Off D η η' → η.get y = η'.get y := fun η' ho =>
    Env.get_agreeP_wit hB h5 ((ho.agreeOff L).toP hD hyD) hy (List.suffix_refl _)
  refine ⟨fun h => ⟨Hole.monoL K hK (N' := .top) (Env.Off.refl _ η) (fun _ _ _ => trivial) h,
    fun hs => ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · exact Hole.monoL K hK (N := .opn y false B) (N' := B) (Env.Off.refl _ η)
      (fun η' ho h' => h' (by rw [← inv η' ho]; exact hs)) h
  · by_cases hs : (η.get y).isSome
    · exact Hole.monoR K hK (N := B) (N' := .opn y false B) (Env.Off.refl _ η)
        (fun _ _ h' _ => h') (h₂ hs)
    · exact Hole.monoR K hK (N := .top) (N' := .opn y false B) (Env.Off.refl _ η)
        (fun η' ho _ hs' => absurd (by rw [inv η' ho]; exact hs') hs) h₁

/-- ⭐⭐**Pulling a binder out, first part**: `K[∃x B] ⇝ K[⊥] ∨ ∃x K'[B]`, `K'` the hole alike
    under `x`; the binder's existence read off where it holds, by (U). -/
theorem sand_bind_first {K K' : Hole σ} (hK : K.PathIn D) (hC : Hole.Corr x K K')
    {T : VarType} {e : Hyp σ} (he : e.1.focus = x.pos) (hxD : ¬ D x.pos) (B : MFB σ) :
    (K.plug (.bind x T true e B)).Sand (.or (K.plug .bot) (.bind x T true e (K'.plug B))) :=
  fun Mdl η => by
  have inv : ∀ η', Env.Off D η η' → ∀ o, sat (η.set x o) e.2 ↔ sat (η'.set x o) e.2 :=
    fun η' ho o => sat_off hB h5 hD (ho.set x o) (he ▸ hxD)
  have hw : ∀ η', Env.Off D η η' → η.world x.pos = η'.world x.pos :=
    fun η' ho => ho.world _ hxD
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hex : ∃ o : Mdl.frame.Obj, o.1 = η.world x.pos ∧ o.2.1 = T ∧ sat (η.set x o) e.2
    · refine Or.inr ((satL_bind_true x T e _ η).mpr ⟨hex, fun o h₁ h₂ h₃ => ?_⟩)
      refine Hole.transportL hC hK (Env.Off.refl _ η) (fun η₁ ho h' => ?_) h
      exact ((satL_bind_true x T e B η₁).mp h').2 o (h₁.trans (hw η₁ ho)) h₂
        ((inv η₁ ho o).mp h₃)
    · refine Or.inl (Hole.monoL K hK (N' := .bot) (Env.Off.refl _ η) (fun η₁ ho h' => ?_) h)
      obtain ⟨o, h₁, h₂, h₃⟩ := ((satL_bind_true x T e B η₁).mp h').1
      exact hex ⟨o, h₁.trans (hw η₁ ho).symm, h₂, (inv η₁ ho o).mpr h₃⟩
  · rcases h with h | h
    · exact Hole.monoR K hK (N := .bot) (Env.Off.refl _ η) (fun _ _ (h' : False) => h'.elim) h
    · simp only [MFB.satR] at h
      rw [Frame.exists_dom (P := fun o => (K'.plug B).satR (η.set x o))] at h
      obtain ⟨o, h₁, h₂, h⟩ := h
      refine Hole.transportR hC hK (Env.Off.refl _ η) (fun η₁ ho h' => ?_) h
      simp only [MFB.satR]
      rw [Frame.exists_dom (P := fun o => B.satR (η₁.set x o))]
      exact ⟨o, h₁.trans (hw η₁ ho), h₂, h'⟩

/-- ⭐⭐**Pulling a binder out, second part**: `K[∀x B] ⇝ K[⊤] ∧ ∀x K'[B]`. -/
theorem sand_bind_second {K K' : Hole σ} (hK : K.PathIn D) (hC : Hole.Corr x K K')
    {T : VarType} {e : Hyp σ} (he : e.1.focus = x.pos) (hxD : ¬ D x.pos) (B : MFB σ) :
    (K.plug (.bind x T false e B)).Sand (.and (K.plug .top) (.bind x T false e (K'.plug B))) :=
  fun Mdl η => by
  have inv : ∀ η', Env.Off D η η' → ∀ o, sat (η.set x o) e.2 ↔ sat (η'.set x o) e.2 :=
    fun η' ho o => sat_off hB h5 hD (ho.set x o) (he ▸ hxD)
  have hw : ∀ η', Env.Off D η η' → η.world x.pos = η'.world x.pos :=
    fun η' ho => ho.world _ hxD
  refine ⟨fun h => ⟨Hole.monoL K hK (N' := .top) (Env.Off.refl _ η) (fun _ _ _ => trivial) h, ?_⟩,
    fun ⟨h₁, h₂⟩ => ?_⟩
  · simp only [MFB.satL]
    rw [Frame.forall_dom (P := fun o => (K'.plug B).satL (η.set x o))]
    intro o h₁ h₂
    refine Hole.transportL hC hK (Env.Off.refl _ η) (fun η₁ ho h' => ?_) h
    simp only [MFB.satL] at h'
    rw [Frame.forall_dom (P := fun o => B.satL (η₁.set x o))] at h'
    exact h' o (h₁.trans (hw η₁ ho)) h₂
  · simp only [MFB.satR] at h₂ ⊢
    rw [Frame.forall_dom (P := fun o => ¬ sat (η.set x o) e.2),
      Frame.exists_dom (P := fun o => sat (η.set x o) e.2 ∧ (K'.plug B).satR (η.set x o))] at h₂
    rcases h₂ with h₂ | ⟨o, ho₁, ho₂, he', h₂⟩
    · refine Hole.monoR K hK (N := .top) (Env.Off.refl _ η) (fun η₁ ho _ => ?_) h₁
      simp only [MFB.satR]
      rw [Frame.forall_dom (P := fun o => ¬ sat (η₁.set x o) e.2)]
      exact Or.inl fun o h₃ h₄ he'' =>
        h₂ o (h₃.trans (hw η₁ ho).symm) h₄ ((inv η₁ ho o).mpr he'')
    · refine Hole.transportR hC hK (Env.Off.refl _ η) (fun η₁ ho h' => ?_) h₂
      simp only [MFB.satR]
      rw [Frame.exists_dom (P := fun o => sat (η₁.set x o) e.2 ∧ B.satR (η₁.set x o))]
      exact Or.inr ⟨o, ho₁.trans (hw η₁ ho), ho₂, (inv η₁ ho o).mp he', h'⟩

end pulls

/-! ## Making room for a name: the shift -/

theorem insertIdx_append_le {α : Type*} (l t : List α) {n : ℕ} (e : α) (h : n ≤ l.length) :
    (l ++ t).insertIdx n e = l.insertIdx n e ++ t := by
  induction l generalizing n with
  | nil => simp only [List.length_nil, Nat.le_zero] at h; subst h; simp
  | cons a l ih =>
      cases n with
      | zero => simp
      | succ n => simp [List.insertIdx_succ_cons, ih (by simpa using h)]

theorem insertIdx_append_ge {α : Type*} (l t : List α) {n : ℕ} (e : α) (h : l.length ≤ n) :
    (l ++ t).insertIdx n e = l ++ t.insertIdx (n - l.length) e := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
      cases n with
      | zero => simp at h
      | succ n => simp [List.insertIdx_succ_cons, ih (by simpa using h)]

theorem insertIdx_prefix {α : Type*} {l l' : List α} (h : l <+: l') (n : ℕ) (e : α) :
    l.insertIdx n e <+: l'.insertIdx n e := by
  obtain ⟨t, rfl⟩ := h
  by_cases hn : n ≤ l.length
  · rw [insertIdx_append_le l t e hn]; exact List.prefix_append _ _
  · rw [List.insertIdx_of_length_lt (by omega), insertIdx_append_ge l t e (by omega)]
    exact List.prefix_append _ _

/-- ⭐**The renaming that makes room at index `n` of `q`'s entries**: names there from `n` up go up
    one. -/
def shiftN (q : Pos) (n : ℕ) : Root → Name
  | ⟨p, .free k⟩ => if p = q ∧ n ≤ k then .free (k + 1) else .free k
  | ⟨_, .bnd d⟩ => .bnd d

/-- A root, renamed. -/
def Root.shift (q : Pos) (n : ℕ) (r : Root) : Root := ⟨r.pos, shiftN q n r⟩

theorem Root.shift_inj {q : Pos} {n : ℕ} {r r' : Root} (h : r.shift q n = r'.shift q n) :
    r = r' := by
  obtain ⟨p, a | a⟩ := r <;> obtain ⟨p', b | b⟩ := r' <;>
    simp only [Root.shift, shiftN, Root.mk.injEq] at h ⊢ <;> obtain ⟨rfl, h⟩ := h
  · refine ⟨rfl, ?_⟩
    by_cases hp : p = q <;> by_cases ha : n ≤ a <;> by_cases hb : n ≤ b <;>
      simp only [hp, ha, hb, and_true, and_false, if_true, if_false,
        Name.free.injEq] at h ⊢ <;> omega
  · split_ifs at h
  · split_ifs at h
  · exact ⟨rfl, h⟩

/-- A layer with room made at `q`, its openings renamed. -/
def Layer.shiftAt (q : Pos) (n : ℕ) (e : Entry) (p : Pos) (ℓ : Layer) : Layer :=
  { ℓ with
    entries := if p = q then ℓ.entries.insertIdx n e else ℓ.entries
    opened := ℓ.opened.map (VarSymb.move (fun p => p) (shiftN q n)) }

theorem Layer.Le.shiftAt {q : Pos} {n : ℕ} {e : Entry} {p : Pos} {ℓ ℓ' : Layer} (h : ℓ.Le ℓ') :
    (ℓ.shiftAt q n e p).Le (ℓ'.shiftAt q n e p) := by
  refine ⟨?_, h.slots, fun y hy => ?_, h.frozen⟩
  · simp only [Layer.shiftAt]
    split_ifs
    · exact insertIdx_prefix h.entries n e
    · exact h.entries
  · obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem (h.opened y₀ hy₀)

/-- ⭐**A tree with room made at index `n` of `q`'s entries**. -/
def Tree.shift (q : Pos) (n : ℕ) (e : Entry) (L : Tree) : Tree :=
  L.map fun a => (a.1, Layer.shiftAt q n e a.1 a.2)

section shiftTree

variable {q : Pos} {n : ℕ} {e : Entry}

theorem Tree.at_shift : ∀ (L : Tree) (p : Pos),
    (L.shift q n e).at p = (L.at p).map (Layer.shiftAt q n e p)
  | [], _ => rfl
  | (r, ℓ) :: L, p => by
      simp only [Tree.shift, List.map_cons, Tree.at]
      split_ifs with h
      · subst h; rfl
      · exact Tree.at_shift L p

theorem Tree.has_shift {L : Tree} {p : Pos} : (L.shift q n e).Has p ↔ L.Has p := by
  simp only [Tree.Has, Tree.at_shift, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, ℓ, h, _⟩ => ⟨ℓ, h⟩, fun ⟨ℓ, h⟩ => ⟨_, ℓ, h, rfl⟩⟩

theorem Tree.free_shift {L : Tree} {p : Pos} : (L.shift q n e).Free p ↔ L.Free p := by
  simp only [Tree.Free, Tree.at_shift, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, ⟨ℓ, h, e'⟩, hf⟩ => ⟨ℓ, h, by rw [← e'] at hf; exact hf⟩,
    fun ⟨ℓ, h, hf⟩ => ⟨_, ⟨ℓ, h, rfl⟩, hf⟩⟩

theorem Tree.sk_shift (L : Tree) : L.Sk (L.shift q n e) ∧ (L.shift q n e).Sk L :=
  ⟨⟨fun _ h => Tree.has_shift.mpr h, fun _ h => Tree.free_shift.mpr h⟩,
    ⟨fun _ h => Tree.has_shift.mp h, fun _ h => Tree.free_shift.mp h⟩⟩

/-- ⭐**The shift is a move**, renaming by `shiftN`. -/
theorem Tree.moves_shift (L : Tree) :
    Tree.Moves (fun p => p) L (L.shift q n e) (shiftN q n) where
  layer p ℓ h := ⟨_, by rw [Tree.at_shift, h]; rfl, by
    refine ⟨fun k e' hk => ?_, fun _ _ h => h, fun y hy => List.mem_map_of_mem hy, id⟩
    simp only [Layer.shiftAt]
    by_cases hp : p = q
    · rw [if_pos hp]
      by_cases hk' : n ≤ k
      · refine ⟨k + 1, by simp only [shiftN, if_pos (And.intro hp hk')], ?_⟩
        rw [List.getElem?_insertIdx_of_gt (by omega)]; exact hk
      · refine ⟨k, by simp only [shiftN, hp, hk', and_false, if_false], ?_⟩
        rw [List.getElem?_insertIdx_of_lt (by omega)]; exact hk
    · rw [if_neg hp]
      exact ⟨k, by simp only [shiftN, hp, false_and, if_false], hk⟩⟩
  up p b hp hb := .up (Tree.has_shift.mpr hp) (Tree.has_shift.mpr hb)

theorem Tree.nextSlot_shift : ∀ L : Tree, (L.shift q n e).nextSlot = L.nextSlot
  | [] => rfl
  | (r, ℓ) :: L => by
      simp only [Tree.shift, List.map_cons, Tree.nextSlot] at *
      rw [← Tree.shift, Tree.nextSlot_shift L]
      rfl

end shiftTree

/-- ⭐**A context with room made at index `n` of `q`'s entries.** -/
def Ctx.shift (Γ : Ctx) (q : Pos) (n : ℕ) (e : Entry) : Ctx where
  tree := Γ.tree.shift q n e
  bd := Γ.bd
  focus := Γ.focus
  good := ⟨fun p hp => Γ.good.boxes p (Tree.has_shift.mp hp), fun p ℓ' hp y hy => by
    rw [Tree.at_shift, Option.map_eq_some_iff] at hp
    obtain ⟨ℓ, hℓ, rfl⟩ := hp
    obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hpos, X, hX⟩ := Γ.good.opened p ℓ hℓ y₀ hy₀
    exact ⟨by rw [VarSymb.pos_move]; exact hpos, X, (Tree.moves_shift _).wit hX⟩⟩
  here := Tree.has_shift.mpr Γ.here
  past := Γ.past
  walk := Γ.walk.sk (Tree.sk_shift _).1
  thawed := fun p hp => Tree.free_shift.mpr (Γ.thawed p (Tree.has_shift.mp hp))

theorem Ctx.moves_shift (Γ : Ctx) (q : Pos) (n : ℕ) (e : Entry) :
    Γ.Moves (fun p => p) (Γ.shift q n e) (shiftN q n) :=
  ⟨⟨rfl, Tree.moves_shift _⟩, (Tree.nextSlot_shift _).symm, by
    rw [List.map_id']; exact List.prefix_refl _⟩

/-- A hypothesis with room made. -/
def Hyp.shift (x : Hyp σ) (q : Pos) (n : ℕ) (e : Entry) : Hyp σ :=
  ⟨x.1.shift q n e, x.2.move (x.1.moves_shift q n e)⟩

/-- ⭐**A multiformula with room made at index `n` of `q`'s entries**: hypotheses moved, binders
    and openings renamed. -/
def MFB.shift (q : Pos) (n : ℕ) (e : Entry) : MFB σ → MFB σ
  | atom x => atom (x.shift q n e)
  | top => top
  | bot => bot
  | and A B => and (A.shift q n e) (B.shift q n e)
  | or A B => or (A.shift q n e) (B.shift q n e)
  | bind r T f e' B => bind (r.shift q n) T f (e'.shift q n e) (B.shift q n e)
  | opn y f B => opn (y.move (fun p => p) (shiftN q n)) f (B.shift q n e)
  | branch p c f B => branch p c f (B.shift q n e)

section shiftSat

variable {Mdl : Model.{0} σ} {q : Pos} {n : ℕ} {e : Entry}

theorem Env.pull_set_shift (η : Env Mdl) (r : Root) (o : Mdl.frame.Obj) :
    (η.set (r.shift q n) o).pull (fun p => p) (shiftN q n) =
      (η.pull (fun p => p) (shiftN q n)).set r o := by
  simp only [Env.pull, Env.set, Env.mk.injEq, true_and]
  funext r'
  by_cases h : r' = r
  · subst h; simp [Root.shift]
  · rw [if_neg (show ¬ (⟨r'.pos, shiftN q n r'⟩ : Root) = r.shift q n from
      fun e' => h (Root.shift_inj e')), if_neg h]

/-- ⭐**The shifted multiformula reads as the multiformula, in the pulled-back environment.** -/
theorem MFB.sat_shift : ∀ (M : MFB σ) (η : Env Mdl),
    ((M.shift q n e).satL η ↔ M.satL (η.pull (fun p => p) (shiftN q n))) ∧
    ((M.shift q n e).satR η ↔ M.satR (η.pull (fun p => p) (shiftN q n))) ∧
    ((M.shift q n e).satP η ↔ M.satP (η.pull (fun p => p) (shiftN q n)))
  | .atom x, η => by
      have := sat_move x.2 (x.1.moves_shift q n e) η
      exact ⟨this, this, this⟩
  | .top, _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | .bot, _ => ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | .and A B, η => by
      obtain ⟨a₁, a₂, a₃⟩ := MFB.sat_shift A η
      obtain ⟨b₁, b₂, b₃⟩ := MFB.sat_shift B η
      exact ⟨and_congr a₁ b₁, and_congr a₂ b₂, and_congr a₃ b₃⟩
  | .or A B, η => by
      obtain ⟨a₁, a₂, a₃⟩ := MFB.sat_shift A η
      obtain ⟨b₁, b₂, b₃⟩ := MFB.sat_shift B η
      exact ⟨or_congr a₁ b₁, or_congr a₂ b₂, or_congr a₃ b₃⟩
  | .bind r T f e' B, η => by
      have hs : ∀ o : Mdl.frame.Obj, sat (η.set (r.shift q n) o) (e'.shift q n e).2 ↔
          sat ((η.pull (fun p => p) (shiftN q n)).set r o) e'.2 := fun o => by
        rw [← Env.pull_set_shift]; exact sat_move e'.2 (e'.1.moves_shift q n e) _
      have ih : ∀ o : Mdl.frame.Obj, _ := fun o => by
        have := MFB.sat_shift B (η.set (r.shift q n) o)
        rw [Env.pull_set_shift] at this
        exact this
      cases f <;> simp only [MFB.shift, MFB.satL, MFB.satR, MFB.satP, hs, fun o => (ih o).1,
        fun o => (ih o).2.1, fun o => (ih o).2.2] <;> exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  | .opn y f B, η => by
      obtain ⟨b₁, b₂, b₃⟩ := MFB.sat_shift B η
      cases f <;> simp only [MFB.shift, MFB.satL, MFB.satR, MFB.satP, Env.get_move, b₁, b₂, b₃,
        and_self]
  | .branch p c f B, η => by
      have ih : ∀ v, _ := fun v => MFB.sat_shift B (η.push c v)
      cases f
      · exact ⟨forall_congr' fun v => imp_congr_right fun _ => (ih v).1,
          forall_congr' fun v => imp_congr_right fun _ => (ih v).2.1,
          forall_congr' fun v => imp_congr_right fun _ => (ih v).2.2⟩
      · exact ⟨exists_congr fun v => and_congr_right fun _ => (ih v).1,
          exists_congr fun v => and_congr_right fun _ => (ih v).2.1,
          exists_congr fun v => and_congr_right fun _ => (ih v).2.2⟩

end shiftSat

/-! ## Trees with the same layers -/

/-- Two trees with the same layers at every position. -/
def Tree.Eqv (L L' : Tree) : Prop := ∀ p, L.at p = L'.at p

namespace Tree.Eqv

variable {L L' : Tree}

theorem refl (L : Tree) : L.Eqv L := fun _ => rfl

theorem symm (h : L.Eqv L') : L'.Eqv L := fun p => (h p).symm

theorem trans {L'' : Tree} (h : L.Eqv L') (h' : L'.Eqv L'') : L.Eqv L'' :=
  fun p => (h p).trans (h' p)

theorem le (h : L.Eqv L') : L.Le L' := fun p ℓ hp => ⟨ℓ, (h p) ▸ hp, Layer.Le.refl ℓ⟩

theorem modify (h : L.Eqv L') (f : Layer → Layer) (p : Pos) :
    (L.modify f p).Eqv (L'.modify f p) := fun q => by
  simp only [Tree.at_modify, h q, h p]

theorem add (h : L.Eqv L') (c : Pos) (f : Bool) : (L.add c f).Eqv (L'.add c f) := fun q => by
  rw [Tree.at_add, Tree.at_add, h q]

theorem pathLe {L₀ : Tree} {F : Pos} (h : L.Eqv L') (hL : L₀.PathLe L F) : L₀.PathLe L' F :=
  fun p hp ℓ hℓ => by rw [← h p]; exact hL p hp ℓ hℓ

end Tree.Eqv

/-- ⭐**Placement depends only on the layers.** -/
theorem MFB.PlacedN.congr : ∀ {M : MFB σ} {L L' : Tree} {sd : ℕ}, L.Eqv L' → M.PlacedN L sd →
    M.PlacedN L' sd
  | .atom _, _, _, _, hE, h =>
      ⟨hE.le.sk.has _ h.1, h.2.1, h.2.2.1, hE.pathLe h.2.2.2.1, h.2.2.2.2⟩
  | .top, _, _, _, _, _ => trivial
  | .bot, _, _, _, _, _ => trivial
  | .and _ _, _, _, _, hE, h => ⟨PlacedN.congr hE h.1, PlacedN.congr hE h.2⟩
  | .or _ _, _, _, _, hE, h => ⟨PlacedN.congr hE h.1, PlacedN.congr hE h.2⟩
  | .bind r _ _ _ _, _, _, _, hE, ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩ =>
      ⟨ℓ, (hE r.pos) ▸ h₁, h₂, h₃, (hE.modify _ _).pathLe h₄, PlacedN.congr (hE.modify _ _) h₅⟩
  | .opn _ _ _, _, _, _, hE, h =>
      ⟨h.1.imp fun _ h => hE.le.wit h, PlacedN.congr (hE.modify _ _) h.2⟩
  | .branch _ _ _ _, _, _, _, hE, h =>
      ⟨hE.le.sk.has _ h.1, fun h' => h.2.1 (hE.symm.le.sk.has _ h'),
        labels_mono h.2.2.1 fun _ hq => hE.symm.le.sk.has _ hq,
        fun q hq => h.2.2.2.1 q (hE.symm.le.sk.has _ hq), PlacedN.congr (hE.add _ _) h.2.2.2.2⟩

/-! ## The shift keeps the placement -/

section shiftPlaced

variable {q : Pos} {n : ℕ} {e : Entry}

theorem Layer.shiftAt_addE {p : Pos} {ℓ : Layer} (d : Entry) (h : p = q → n ≤ ℓ.entries.length) :
    (ℓ.addE d).shiftAt q n e p = (ℓ.shiftAt q n e p).addE d := by
  simp only [Layer.shiftAt, Layer.addE]
  split_ifs with hp
  · rw [insertIdx_append_le _ _ _ (h hp)]
  · rfl

theorem Layer.shiftAt_openF {p : Pos} {ℓ : Layer} (y : VarSymb) :
    (ℓ.openF y).shiftAt q n e p =
      (ℓ.shiftAt q n e p).openF (y.move (fun p => p) (shiftN q n)) := by
  simp only [Layer.shiftAt, Layer.openF, List.map_append, List.map_cons, List.map_nil]

theorem Tree.shift_modify_addE {L : Tree} (d : Entry) (p : Pos)
    (h : ∀ ℓ, L.at q = some ℓ → n ≤ ℓ.entries.length) :
    ((L.modify (Layer.addE d) p).shift q n e).Eqv ((L.shift q n e).modify (Layer.addE d) p) :=
  fun p' => by
    simp only [Tree.at_shift, Tree.at_modify]
    split_ifs with hp
    · subst hp
      cases hℓ : L.at p' with
      | none => rfl
      | some ℓ =>
          simp only [Option.map_some]
          rw [Layer.shiftAt_addE d fun e' => h ℓ (by rw [← e']; exact hℓ)]
    · rfl

theorem Tree.shift_modify_openF {L : Tree} (y : VarSymb) :
    ((L.modify (Layer.openF y) y.pos).shift q n e).Eqv
      ((L.shift q n e).modify (Layer.openF (y.move (fun p => p) (shiftN q n)))
        (y.move (fun p => p) (shiftN q n)).pos) := fun p' => by
  simp only [VarSymb.pos_move, Tree.at_shift, Tree.at_modify]
  split_ifs with hp
  · subst hp
    cases L.at y.pos with
    | none => rfl
    | some ℓ => simp only [Option.map_some, Layer.shiftAt_openF]
  · rfl

theorem Tree.shift_add {L : Tree} (c : Pos) (hc : c ≠ q) :
    ((L.add c false).shift q n e).Eqv ((L.shift q n e).add c false) := fun p' => by
  simp only [Tree.at_shift, Tree.at_add]
  split_ifs with hp
  · subst hp
    simp only [Option.map_some, Layer.shiftAt, Layer.new, if_neg hc, List.map_nil]
  · rfl

/-- ⭐**The shift keeps the placement**, on a tree with at least `n` entries at `q`. -/
theorem MFB.PlacedN.shift : ∀ {M : MFB σ} {L : Tree} {sd : ℕ}, L.Has q →
    (∀ ℓ, L.at q = some ℓ → n ≤ ℓ.entries.length) → M.PlacedN L sd →
    (M.shift q n e).PlacedN (L.shift q n e) sd
  | .atom x, L, _, _, _, h => by
      refine ⟨Tree.has_shift.mpr h.1, (Tree.nextSlot_shift _).trans h.2.1, h.2.2.1,
        fun p hp ℓ' hℓ' => ?_, (WFF.upFree_move _ _).mpr h.2.2.2.2⟩
      change (x.1.tree.shift q n e).at p = _ at hℓ'
      rw [Tree.at_shift, Option.map_eq_some_iff] at hℓ'
      obtain ⟨ℓ, hℓ, rfl⟩ := hℓ'
      obtain ⟨ℓ₁, hℓ₁, hle⟩ := h.2.2.2.1 p hp ℓ hℓ
      exact ⟨_, by rw [Tree.at_shift, hℓ₁]; rfl, hle.shiftAt⟩
  | .top, _, _, _, _, _ => trivial
  | .bot, _, _, _, _, _ => trivial
  | .and _ _, _, _, hq, hn, h => ⟨PlacedN.shift hq hn h.1, PlacedN.shift hq hn h.2⟩
  | .or _ _, _, _, hq, hn, h => ⟨PlacedN.shift hq hn h.1, PlacedN.shift hq hn h.2⟩
  | .bind ⟨rp, rn⟩ T f e' B, L, _, hq, hn, ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩ => by
      dsimp only at h₁ h₂ h₃ h₄ h₅
      subst h₂
      have hn' : ∀ ℓ', (L.modify (Layer.addE (.decl T)) rp).at q = some ℓ' →
          n ≤ ℓ'.entries.length := fun ℓ' h' => by
        rw [Tree.at_modify] at h'
        split_ifs at h' with e'
        · subst e'
          rw [h₁] at h'
          cases h'
          simp only [Layer.addE, List.length_append, List.length_singleton]
          exact Nat.le_succ_of_le (hn ℓ h₁)
        · exact hn ℓ' h'
      have hE := Tree.shift_modify_addE (e := e) (.decl T) rp hn
      dsimp only [MFB.shift, MFB.PlacedN, Root.shift]
      refine ⟨ℓ.shiftAt q n e rp, by rw [Tree.at_shift, h₁]; rfl, ?_, h₃, ?_, ?_⟩
      · simp only [shiftN, Layer.shiftAt]
        split_ifs with h₆ h₇ h₇
        · rw [List.length_insertIdx, if_pos h₆.2]
        · exact absurd h₆.1 h₇
        · rw [List.length_insertIdx, if_neg fun h' => h₆ ⟨h₇, h'⟩]
        · rfl
      · intro p hp ℓ' hℓ'
        change (e'.1.tree.shift q n e).at p = _ at hℓ'
        rw [Tree.at_shift, Option.map_eq_some_iff] at hℓ'
        obtain ⟨ℓ₀, hℓ₀, rfl⟩ := hℓ'
        obtain ⟨ℓ₁, hℓ₁, hle⟩ := h₄ p hp ℓ₀ hℓ₀
        refine ⟨ℓ₁.shiftAt q n e p, ?_, hle.shiftAt⟩
        rw [← hE p, Tree.at_shift, hℓ₁]; rfl
      · exact PlacedN.congr hE (PlacedN.shift
          ((Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl).mpr hq) hn' h₅)
  | .opn y _ B, L, _, hq, hn, h => by
      refine ⟨h.1.imp fun _ h' => (Tree.moves_shift L).wit h', PlacedN.congr
        (Tree.shift_modify_openF y) (PlacedN.shift
          ((Tree.has_modify (f := Layer.openF y) fun _ => rfl).mpr hq) (fun ℓ' h' => ?_) h.2)⟩
      rw [Tree.at_modify] at h'
      split_ifs at h' with e'
      · subst e'
        cases hℓ : L.at y.pos with
        | none => rw [hℓ] at h'; cases h'
        | some ℓ =>
            rw [hℓ] at h'
            cases h'
            exact hn ℓ hℓ
      · exact hn ℓ' h'
  | .branch p c _ B, L, _, hq, hn, h => by
      have hc : c ≠ q := fun e' => h.2.1 (e' ▸ hq)
      refine ⟨Tree.has_shift.mpr h.1, fun h' => h.2.1 (Tree.has_shift.mp h'),
        labels_mono h.2.2.1 fun q' hq' => Tree.has_shift.mp hq',
        fun q' hq' => h.2.2.2.1 q' (Tree.has_shift.mp hq'), PlacedN.congr
          (Tree.shift_add c hc) (PlacedN.shift ((Tree.le_add h.2.1 false).sk.has _ hq)
            (fun ℓ' h' => ?_) h.2.2.2.2)⟩
      rw [Tree.at_add, if_neg (Ne.symm hc)] at h'
      exact hn ℓ' h'

end shiftPlaced

/-! ## Siblings under a new binder -/

theorem MFB.Away.empty : ∀ M : MFB σ, M.Away (fun _ => False)
  | .atom _ => id
  | .top => trivial
  | .bot => trivial
  | .and A B => ⟨Away.empty A, Away.empty B⟩
  | .or A B => ⟨Away.empty A, Away.empty B⟩
  | .bind _ _ _ _ B => ⟨id, Away.empty B⟩
  | .opn _ _ B => ⟨id, Away.empty B⟩
  | .branch _ _ _ B => ⟨id, id, Away.empty B⟩

section sib

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐**A sibling, shifted, reads under the new root `⟨q, n⟩` as before**, when its tree has at
    most `n` entries at `q`. -/
theorem MFB.sibOK_shift {B : MFB σ} {L : Tree} {sd : ℕ} {q : Pos} {n : ℕ} (e : Entry)
    (hP : B.PlacedN L sd) (hn : ∀ ℓ, L.at q = some ℓ → ℓ.entries.length ≤ n) :
    SibOK ⟨q, .free n⟩ B (B.shift q n e) := fun Mdl η o => by
  have ag : Env.AgreeOff (fun _ => False) L η
      ((η.set ⟨q, .free n⟩ o).pull (fun p => p) (shiftN q n)) := by
    refine ⟨fun _ _ _ => rfl, fun r hr _ => ?_⟩
    obtain ⟨rp, k | d⟩ := r
    · have hk : rp = q → k < n := fun e' => by
        subst e'
        obtain ⟨ex, hex⟩ := hr
        simp only [Tree.entry] at hex
        cases hℓ : L.at rp with
        | none => rw [hℓ] at hex; cases hex
        | some ℓ =>
            rw [hℓ] at hex
            simp only [Option.bind_some] at hex
            exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hex).1 (hn ℓ hℓ)
      simp only [Env.pull, Env.set, shiftN]
      by_cases hq' : rp = q
      · have := hk hq'
        have hnk : ¬ (rp = q ∧ n ≤ k) := fun h' => absurd h'.2 (by omega)
        simp only [hnk, if_false]
        rw [if_neg (fun e' => by simp only [Root.mk.injEq, Name.free.injEq] at e'; omega)]
      · have hnk : ¬ (rp = q ∧ n ≤ k) := fun h' => hq' h'.1
        simp only [hnk, if_false]
        rw [if_neg (fun e' => hq' (by simp only [Root.mk.injEq] at e'; exact e'.1))]
    · simp only [Env.pull, Env.set, shiftN]
      rw [if_neg (fun e' => by simp at e')]
  have h := MFB.agreeOff hB h5 (fun _ _ _ h => h) B hP (MFB.Away.empty B) ag
  have hs := MFB.sat_shift (q := q) (n := n) (e := e) B (η.set ⟨q, .free n⟩ o)
  exact ⟨h.1.trans hs.1.symm, h.2.1.trans hs.2.1.symm⟩

end sib

/-! ## Holes on a tree -/

namespace Hole

/-- The tree at the hole. -/
def tr : Hole σ → Tree → Tree
  | here, L => L
  | andL K _, L => K.tr L
  | andR _ K, L => K.tr L
  | orL K _, L => K.tr L
  | orR _ K, L => K.tr L
  | bind r T _ _ K, L => K.tr (L.modify (Layer.addE (.decl T)) r.pos)
  | opn y _ K, L => K.tr (L.modify (Layer.openF y) y.pos)
  | branch _ c _ K, L => K.tr (L.add c false)

/-- ⭐**The path and the siblings placed**, the hole aside. -/
def Pl : Hole σ → Tree → ℕ → Prop
  | here, _, _ => True
  | andL K B, L, sd => K.Pl L sd ∧ B.PlacedN L sd
  | andR A K, L, sd => A.PlacedN L sd ∧ K.Pl L sd
  | orL K B, L, sd => K.Pl L sd ∧ B.PlacedN L sd
  | orR A K, L, sd => A.PlacedN L sd ∧ K.Pl L sd
  | bind r T _ e K, L, sd => (∃ ℓ, L.at r.pos = some ℓ ∧ r.name = .free ℓ.entries.length ∧
      e.1.focus = r.pos ∧ e.1.tree.PathLe (L.modify (Layer.addE (.decl T)) r.pos) r.pos) ∧
      K.Pl (L.modify (Layer.addE (.decl T)) r.pos) sd
  | opn y _ K, L, sd => (∃ X, L.Wit y X) ∧ K.Pl (L.modify (Layer.openF y) y.pos) sd
  | branch p c _ K, L, sd => (L.Has p ∧ ¬ L.Has c ∧
      (∃ b, c = b :: p ∧ ∀ q, L.Has q → ∀ d ∈ q, d < b) ∧
      ∀ q, L.Has q → ¬ c <:+ q) ∧ K.Pl (L.add c false) sd

/-- ⭐**Placement splits at the hole.** -/
theorem placedN_plug : ∀ (K : Hole σ) (L : Tree) (sd : ℕ) (N : MFB σ),
    (K.plug N).PlacedN L sd ↔ K.Pl L sd ∧ N.PlacedN (K.tr L) sd
  | here, _, _, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | andL K _, L, sd, N => by
      simp only [plug, MFB.PlacedN, Pl, tr, placedN_plug K L sd N]; tauto
  | andR _ K, L, sd, N => by
      simp only [plug, MFB.PlacedN, Pl, tr, placedN_plug K L sd N]; tauto
  | orL K _, L, sd, N => by
      simp only [plug, MFB.PlacedN, Pl, tr, placedN_plug K L sd N]; tauto
  | orR _ K, L, sd, N => by
      simp only [plug, MFB.PlacedN, Pl, tr, placedN_plug K L sd N]; tauto
  | bind r T _ e K, L, sd, N => by
      simp only [plug, MFB.PlacedN, Pl, tr, placedN_plug K _ sd N]
      constructor
      · rintro ⟨ℓ, h₁, h₂, h₃, h₄, h₅, h₆⟩; exact ⟨⟨⟨ℓ, h₁, h₂, h₃, h₄⟩, h₅⟩, h₆⟩
      · rintro ⟨⟨⟨ℓ, h₁, h₂, h₃, h₄⟩, h₅⟩, h₆⟩; exact ⟨ℓ, h₁, h₂, h₃, h₄, h₅, h₆⟩
  | opn y _ K, L, sd, N => by
      simp only [plug, MFB.PlacedN, Pl, tr, placedN_plug K _ sd N]; tauto
  | branch _ c _ K, L, sd, N => by
      simp only [plug, MFB.PlacedN, Pl, tr, placedN_plug K _ sd N]; tauto

end Hole

/-! ## Pieces away from a node, and the local form -/

namespace MFB

/-- ⭐**The number of pieces outside `D`**, branches counted as one piece (not entered). -/
def cnt (D : Pos → Prop) [DecidablePred D] : MFB σ → ℕ
  | atom x => if D x.1.focus then 0 else 1
  | top => 0
  | bot => 0
  | and A B => A.cnt D + B.cnt D
  | or A B => A.cnt D + B.cnt D
  | bind r _ _ _ B => (if D r.pos then 0 else 1) + B.cnt D
  | opn y _ B => (if D y.pos then 0 else 1) + B.cnt D
  | branch p _ _ _ => if D p then 0 else 1

/-- The subtree of `c`, decidably. -/
abbrev Sub (c : Pos) : Pos → Prop := fun p => c <:+ p

instance (c : Pos) : DecidablePred (Sub c) := fun p => inferInstanceAs (Decidable (c <:+ p))

/-- ⭐**The local form**: every branch's body has its pieces in its new node's subtree, branches
    within it local too. -/
def Loc : MFB σ → Prop
  | atom _ => True
  | top => True
  | bot => True
  | and A B => A.Loc ∧ B.Loc
  | or A B => A.Loc ∧ B.Loc
  | bind _ _ _ _ B => B.Loc
  | opn _ _ B => B.Loc
  | branch _ c _ B => B.cnt (Sub c) = 0 ∧ B.Loc

/-- The root former is a piece outside `D`. -/
def Out (D : Pos → Prop) : MFB σ → Prop
  | atom x => ¬ D x.1.focus
  | top => False
  | bot => False
  | and _ _ => False
  | or _ _ => False
  | bind r _ _ _ _ => ¬ D r.pos
  | opn y _ _ => ¬ D y.pos
  | branch p _ _ _ => ¬ D p

end MFB

namespace Hole

variable {D : Pos → Prop} [DecidablePred D]

/-- No branch on the hole's path. -/
def Flat : Hole σ → Prop
  | here => True
  | andL K _ => K.Flat
  | andR _ K => K.Flat
  | orL K _ => K.Flat
  | orR _ K => K.Flat
  | bind _ _ _ _ K => K.Flat
  | opn _ _ K => K.Flat
  | branch _ _ _ _ => False

/-- ⭐**The count is additive at a flat hole whose path is in `D`.** -/
theorem cnt_plug : ∀ (K : Hole σ), K.Flat → K.PathIn D → ∀ N : MFB σ,
    (K.plug N).cnt D = (K.plug .top).cnt D + N.cnt D
  | here, _, _, _ => by simp [plug, MFB.cnt]
  | andL K _, hf, hK, N => by
      simp only [plug, MFB.cnt, cnt_plug K hf hK N]; omega
  | andR _ K, hf, hK, N => by
      simp only [plug, MFB.cnt, cnt_plug K hf hK N]; omega
  | orL K _, hf, hK, N => by
      simp only [plug, MFB.cnt, cnt_plug K hf hK N]; omega
  | orR _ K, hf, hK, N => by
      simp only [plug, MFB.cnt, cnt_plug K hf hK N]; omega
  | bind _ _ _ _ K, hf, hK, N => by
      simp only [plug, MFB.cnt, if_pos hK.1, cnt_plug K hf hK.2 N]; omega
  | opn _ _ K, hf, hK, N => by
      simp only [plug, MFB.cnt, if_pos hK.1, cnt_plug K hf hK.2 N]; omega

/-- ⭐**An outermost piece outside `D`**: a body with some piece outside `D` is a flat hole, its
    path in `D`, filled with such a piece. -/
theorem decomp : ∀ (B : MFB σ), 0 < B.cnt D →
    ∃ (K : Hole σ) (P : MFB σ), B = K.plug P ∧ K.Flat ∧ K.PathIn D ∧ P.Out D
  | .atom x, h => ⟨here, _, rfl, trivial, trivial, by
      simp only [MFB.cnt] at h; split_ifs at h with e; · simp at h
      · exact e⟩
  | .top, h => by simp [MFB.cnt] at h
  | .bot, h => by simp [MFB.cnt] at h
  | .and A B, h => by
      by_cases hA : 0 < A.cnt D
      · obtain ⟨K, P, rfl, hf, hK, hP⟩ := decomp A hA
        exact ⟨andL K B, P, rfl, hf, hK, hP⟩
      · obtain ⟨K, P, rfl, hf, hK, hP⟩ := decomp B (by simp only [MFB.cnt] at h; omega)
        exact ⟨andR A K, P, rfl, hf, hK, hP⟩
  | .or A B, h => by
      by_cases hA : 0 < A.cnt D
      · obtain ⟨K, P, rfl, hf, hK, hP⟩ := decomp A hA
        exact ⟨orL K B, P, rfl, hf, hK, hP⟩
      · obtain ⟨K, P, rfl, hf, hK, hP⟩ := decomp B (by simp only [MFB.cnt] at h; omega)
        exact ⟨orR A K, P, rfl, hf, hK, hP⟩
  | .bind r T f e B, h => by
      by_cases hr : D r.pos
      · obtain ⟨K, P, rfl, hf, hK, hP⟩ := decomp B (by simp only [MFB.cnt, if_pos hr] at h; omega)
        exact ⟨bind r T f e K, P, rfl, hf, ⟨hr, hK⟩, hP⟩
      · exact ⟨here, _, rfl, trivial, trivial, hr⟩
  | .opn y f B, h => by
      by_cases hr : D y.pos
      · obtain ⟨K, P, rfl, hf, hK, hP⟩ := decomp B (by simp only [MFB.cnt, if_pos hr] at h; omega)
        exact ⟨opn y f K, P, rfl, hf, ⟨hr, hK⟩, hP⟩
      · exact ⟨here, _, rfl, trivial, trivial, hr⟩
  | .branch p c f B, h => ⟨here, _, rfl, trivial, trivial, by
      simp only [MFB.cnt] at h; split_ifs at h with e; · simp at h
      · exact e⟩

end Hole

/-! ## Openings typed, and the shift as a new last entry -/

/-- ⭐**Every opening's root has an entry**, as in every context's tree. -/
def Tree.OpenOK (L : Tree) : Prop := ∀ p ℓ, L.at p = some ℓ → ∀ y ∈ ℓ.opened, L.Typed y.rt

theorem VarSymb.move_fix {ν : Root → Name} : ∀ {v : VarSymb}, ν v.rt = v.rt.name →
    v.move (fun p => p) ν = v
  | .root r, h => by
      simp only [VarSymb.move]
      change ν r = r.name at h
      rw [h]
  | .step v s, h => by
      simp only [VarSymb.move]
      rw [VarSymb.move_fix (v := v) h]
      cases s <;> rfl

/-- A root with an entry at `q`, in a tree with `n` entries there, keeps its name. -/
theorem shiftN_typed {L : Tree} {q : Pos} {n : ℕ} {ℓ : Layer} (hℓ : L.at q = some ℓ)
    (hn : ℓ.entries.length ≤ n) {r : Root} (hr : L.Typed r) : shiftN q n r = r.name := by
  obtain ⟨rp, k | d⟩ := r
  · simp only [shiftN]
    rw [if_neg]
    rintro ⟨rfl, hk⟩
    obtain ⟨ex, hex⟩ := hr
    simp only [Tree.entry, hℓ, Option.bind_some] at hex
    have := (List.getElem?_eq_some_iff.mp hex).1
    omega
  · rfl

/-- ⭐**Room made at the end is a new last entry**, when the openings are typed. -/
theorem Tree.shift_eqv_addE {L : Tree} {q : Pos} {n : ℕ} {ℓ : Layer} (hℓ : L.at q = some ℓ)
    (hn : ℓ.entries.length = n) (hO : L.OpenOK) (e : Entry) :
    (L.shift q n e).Eqv (L.modify (Layer.addE e) q) := fun p => by
  have hop : ∀ ℓ', L.at p = some ℓ' →
      ℓ'.opened.map (VarSymb.move (fun p => p) (shiftN q n)) = ℓ'.opened := fun ℓ' h' =>
    (List.map_congr_left (g := id) fun y hy =>
      VarSymb.move_fix (shiftN_typed hℓ hn.le (hO p ℓ' h' y hy))).trans (List.map_id _)
  rw [Tree.at_shift, Tree.at_modify]
  by_cases hp : p = q
  · subst hp hn
    rw [if_pos rfl, hℓ]
    simp only [Option.map_some, Layer.shiftAt, Layer.addE, if_true,
      List.insertIdx_length_self, hop ℓ hℓ]
  · rw [if_neg hp]
    cases h' : L.at p with
    | none => rfl
    | some ℓ' =>
        simp only [Option.map_some, Layer.shiftAt, if_neg hp, hop ℓ' h']

/-- ⭐**A shifted multiformula is placed with the new last entry.** -/
theorem MFB.PlacedN.shift_addE {M : MFB σ} {L : Tree} {sd : ℕ} {q : Pos} {ℓ : Layer}
    (hℓ : L.at q = some ℓ) (hO : L.OpenOK) (e : Entry) (h : M.PlacedN L sd) :
    (M.shift q ℓ.entries.length e).PlacedN (L.modify (Layer.addE e) q) sd :=
  PlacedN.congr (Tree.shift_eqv_addE hℓ rfl hO e)
    (PlacedN.shift ⟨ℓ, hℓ⟩ (fun ℓ' h' => by rw [hℓ] at h'; cases h'; exact le_rfl) h)

/-- The count and the relation symbols survive the shift. -/
theorem MFB.cnt_shift {D : Pos → Prop} [DecidablePred D] {q : Pos} {n : ℕ} {e : Entry} :
    ∀ M : MFB σ, (M.shift q n e).cnt D = M.cnt D
  | .atom _ => rfl
  | .top => rfl
  | .bot => rfl
  | .and A B => by simp only [MFB.shift, MFB.cnt, MFB.cnt_shift A, MFB.cnt_shift B]
  | .or A B => by simp only [MFB.shift, MFB.cnt, MFB.cnt_shift A, MFB.cnt_shift B]
  | .bind _ _ _ _ B => by simp only [MFB.shift, MFB.cnt, MFB.cnt_shift B]; rfl
  | .opn _ _ B => by simp only [MFB.shift, MFB.cnt, MFB.cnt_shift B, VarSymb.pos_move]
  | .branch _ _ _ _ => rfl

theorem MFB.atoms_shift {q : Pos} {n : ℕ} {e : Entry} :
    ∀ M : MFB σ, (M.shift q n e).atoms = M.atoms.map fun x => x.shift q n e
  | .atom _ => rfl
  | .top => rfl
  | .bot => rfl
  | .and A B => by simp only [MFB.shift, MFB.atoms, MFB.atoms_shift A, MFB.atoms_shift B,
      List.map_append]
  | .or A B => by simp only [MFB.shift, MFB.atoms, MFB.atoms_shift A, MFB.atoms_shift B,
      List.map_append]
  | .bind _ _ _ _ B => by simp only [MFB.shift, MFB.atoms, MFB.atoms_shift B]
  | .opn _ _ B => by simp only [MFB.shift, MFB.atoms, MFB.atoms_shift B]
  | .branch _ _ _ B => by simp only [MFB.shift, MFB.atoms, MFB.atoms_shift B]

theorem MFB.occ_shift (r : σ.RelSyms) {q : Pos} {n : ℕ} {e : Entry} (M : MFB σ) :
    (M.shift q n e).Occ r ↔ M.Occ r := by
  simp only [MFB.Occ, Hyps.Occ, MFB.atoms_shift, List.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, ho⟩
    exact ⟨x, hx, (WFF.occ_move r _ x.2).mp ho⟩
  · rintro ⟨x, hx, ho⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (WFF.occ_move r _ x.2).mpr ho⟩

/-! ## Trees: changes at different places, growth, restriction -/

namespace Tree

theorem at_modify_ne {L : Tree} {f : Layer → Layer} {p q : Pos} (h : q ≠ p) :
    (L.modify f p).at q = L.at q := by rw [Tree.at_modify, if_neg h]

theorem at_add_ne {L : Tree} {c q : Pos} {b : Bool} (h : q ≠ c) : (L.add c b).at q = L.at q := by
  rw [Tree.at_add, if_neg h]

theorem Eqv.modify_comm (L : Tree) (f g : Layer → Layer) {p q : Pos} (h : p ≠ q) :
    ((L.modify f p).modify g q).Eqv ((L.modify g q).modify f p) := fun r => by
  by_cases h₁ : r = p
  · subst h₁
    have h₂ : r ≠ q := h
    simp only [Tree.at_modify, if_neg h₂, if_true]
  · by_cases h₂ : r = q
    · subst h₂
      simp only [Tree.at_modify, if_neg h₁, if_true]
    · simp only [Tree.at_modify, if_neg h₁, if_neg h₂]

theorem Eqv.add_modify (L : Tree) (g : Layer → Layer) {c q : Pos} (b : Bool) (h : c ≠ q) :
    ((L.add c b).modify g q).Eqv ((L.modify g q).add c b) := fun r => by
  by_cases h₁ : r = q
  · subst h₁
    have h₂ : r ≠ c := fun e => h e.symm
    simp only [Tree.at_modify, Tree.at_add, if_neg h₂, if_true]
  · simp only [Tree.at_modify, Tree.at_add, if_neg h₁]

/-- ⭐**A tree grown by openings only**: the same positions and entries. -/
structure Grow (L L' : Tree) : Prop where
  le : L.Le L'
  has : ∀ p, L'.Has p → L.Has p
  entries : ∀ p ℓ ℓ', L.at p = some ℓ → L'.at p = some ℓ' → ℓ.entries = ℓ'.entries

theorem Grow.refl (L : Tree) : L.Grow L :=
  ⟨Tree.Le.refl _, fun _ h => h, fun _ _ _ h h' => by rw [h] at h'; cases h'; rfl⟩

theorem Grow.modify {L L' : Tree} (h : L.Grow L') {f : Layer → Layer}
    (hf : ∀ ℓ ℓ' : Layer, ℓ.Le ℓ' → ℓ.entries = ℓ'.entries → (f ℓ).Le (f ℓ'))
    (hfr : ∀ ℓ, (f ℓ).frozen = ℓ.frozen)
    (he : ∀ ℓ ℓ' : Layer, ℓ.entries = ℓ'.entries → (f ℓ).entries = (f ℓ').entries) (p : Pos) :
    (L.modify f p).Grow (L'.modify f p) := by
  refine ⟨fun q a ha => ?_, fun q hq => (Tree.has_modify hfr).mpr (h.has q
    ((Tree.has_modify hfr).mp hq)), fun q ℓ ℓ' h₁ h₂ => ?_⟩
  · rw [Tree.at_modify] at ha ⊢
    split_ifs at ha ⊢ with e
    · subst e
      cases hl : L.at q with
      | none => rw [hl] at ha; cases ha
      | some a₀ =>
          rw [hl] at ha
          cases ha
          obtain ⟨b, hb, hab⟩ := h.le q a₀ hl
          exact ⟨f b, by rw [hb]; rfl, hf _ _ hab (h.entries q a₀ b hl hb)⟩
    · exact h.le q a ha
  rw [Tree.at_modify] at h₁ h₂
  split_ifs at h₁ h₂ with e
  · subst e
    cases ha : L.at q with
    | none => rw [ha] at h₁; cases h₁
    | some a =>
        cases hb : L'.at q with
        | none => rw [hb] at h₂; cases h₂
        | some b =>
            rw [ha] at h₁; rw [hb] at h₂; cases h₁; cases h₂
            exact he _ _ (h.entries q a b ha hb)
  · exact h.entries q ℓ ℓ' h₁ h₂

theorem Grow.add {L L' : Tree} (h : L.Grow L') (c : Pos) (hc : ¬ L.Has c) (b : Bool) :
    (L.add c b).Grow (L'.add c b) := by
  have hc' : ¬ L'.Has c := fun h' => hc (h.has c h')
  refine ⟨h.le.add c fun h => h, fun q hq => ?_, fun q ℓ ℓ' h₁ h₂ => ?_⟩
  · rcases Tree.has_add hq with rfl | hq
    · exact ⟨_, by rw [Tree.at_add, if_pos rfl]⟩
    · exact (Tree.le_add hc b).sk.has q (h.has q hq)
  · rw [Tree.at_add] at h₁ h₂
    split_ifs at h₁ h₂
    · cases h₁; cases h₂; rfl
    · exact h.entries q ℓ ℓ' h₁ h₂

theorem Grow.openF (L : Tree) (y : VarSymb) (p : Pos) : L.Grow (L.modify (Layer.openF y) p) :=
  ⟨Tree.le_modify fun ℓ _ => ℓ.le_openF y,
    fun _ h => (Tree.has_modify (f := Layer.openF y) fun _ => rfl).mp h,
    fun q ℓ ℓ' h₁ h₂ => by
      rw [Tree.at_modify] at h₂
      split_ifs at h₂ with e
      · subst e; rw [h₁] at h₂; cases h₂; rfl
      · rw [h₁] at h₂; cases h₂; rfl⟩

end Tree

/-- ⭐**Placement grows with openings.** -/
theorem MFB.PlacedN.grow : ∀ {M : MFB σ} {L L' : Tree} {sd : ℕ}, L.Grow L' → M.PlacedN L sd →
    M.PlacedN L' sd
  | .atom _, _, _, _, hG, h =>
      ⟨hG.le.sk.has _ h.1, h.2.1, h.2.2.1, fun p hp ℓ hℓ => by
        obtain ⟨ℓ₁, h₁, hl⟩ := h.2.2.2.1 p hp ℓ hℓ
        obtain ⟨ℓ₂, h₂, hl'⟩ := hG.le p ℓ₁ h₁
        exact ⟨ℓ₂, h₂, hl.trans hl'⟩, h.2.2.2.2⟩
  | .top, _, _, _, _, _ => trivial
  | .bot, _, _, _, _, _ => trivial
  | .and _ _, _, _, _, hG, h => ⟨PlacedN.grow hG h.1, PlacedN.grow hG h.2⟩
  | .or _ _, _, _, _, hG, h => ⟨PlacedN.grow hG h.1, PlacedN.grow hG h.2⟩
  | .bind r T _ _ _, _, _, _, hG, ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩ => by
      obtain ⟨ℓ', h₁', -⟩ := hG.le _ ℓ h₁
      have hG' := hG.modify (f := Layer.addE (.decl T))
        (fun a b h he => ⟨by simp only [Layer.addE, he]; exact List.prefix_refl _, h.slots,
          h.opened, h.frozen⟩) (fun _ => rfl)
        (fun a b h => by simp only [Layer.addE, h]) r.pos
      refine ⟨ℓ', h₁', by rw [h₂, hG.entries _ _ _ h₁ h₁'], h₃, fun p hp a ha => ?_,
        PlacedN.grow hG' h₅⟩
      obtain ⟨b, hb, hl⟩ := h₄ p hp a ha
      obtain ⟨c, hc, hl'⟩ := hG'.le p b hb
      exact ⟨c, hc, hl.trans hl'⟩
  | .opn y _ _, _, _, _, hG, h =>
      ⟨h.1.imp fun _ h => hG.le.wit h, PlacedN.grow (hG.modify (f := Layer.openF y)
        (fun _ _ h _ => h.openF y) (fun _ => rfl) (fun _ _ h => h) _) h.2⟩
  | .branch _ c b _, _, _, _, hG, h =>
      ⟨hG.le.sk.has _ h.1, fun h' => h.2.1 (hG.has _ h'), labels_mono h.2.2.1 hG.has,
        fun q hq => h.2.2.2.1 q (hG.has q hq), PlacedN.grow (hG.add c h.2.1 false) h.2.2.2.2⟩

section restrict

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐**Placement restricts to a smaller tree** that agrees away from `D`, for a multiformula away
    from `D` (`D` upward closed). -/
theorem MFB.PlacedN.restrict {D : Pos → Prop} (hD : ∀ a q : Pos, a <:+ q → D a → D q) :
    ∀ {M : MFB σ} {L L₁ : Tree} {sd : ℕ}, M.PlacedN L₁ sd → M.Away D →
      (∀ p, ¬ D p → L.at p = L₁.at p) → (∀ p, L.Has p → L₁.Has p) → M.PlacedN L sd
  | .atom x, _, _, _, h, hA, hag, _ =>
      ⟨by rw [Tree.Has, hag _ hA]; exact h.1, h.2.1, h.2.2.1, fun p hp ℓ hℓ => by
        rw [hag p fun hd => hA (hD p _ hp hd)]; exact h.2.2.2.1 p hp ℓ hℓ, h.2.2.2.2⟩
  | .top, _, _, _, _, _, _, _ => trivial
  | .bot, _, _, _, _, _, _, _ => trivial
  | .and _ _, _, _, _, h, hA, hag, hs =>
      ⟨PlacedN.restrict hD h.1 hA.1 hag hs, PlacedN.restrict hD h.2 hA.2 hag hs⟩
  | .or _ _, _, _, _, h, hA, hag, hs =>
      ⟨PlacedN.restrict hD h.1 hA.1 hag hs, PlacedN.restrict hD h.2 hA.2 hag hs⟩
  | .bind r T _ _ _, L, L₁, _, ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩, hA, hag, hs => by
      have hag' : ∀ p, ¬ D p → (L.modify (Layer.addE (.decl T)) r.pos).at p =
          (L₁.modify (Layer.addE (.decl T)) r.pos).at p := fun p hp => by
        simp only [Tree.at_modify, hag p hp, hag r.pos hA.1]
      refine ⟨ℓ, by rw [hag _ hA.1]; exact h₁, h₂, h₃, fun p hp a ha => ?_,
        PlacedN.restrict hD h₅ hA.2 hag' fun p hp =>
          (Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl).mpr
            (hs p ((Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl).mp hp))⟩
      rw [hag' p fun hd => hA.1 (hD p _ hp hd)]
      exact h₄ p hp a ha
  | .opn y _ _, L, L₁, _, h, hA, hag, hs => by
      obtain ⟨⟨X, hX⟩, hB'⟩ := h
      have hag' : ∀ p, ¬ D p → (L.modify (Layer.openF y) y.pos).at p =
          (L₁.modify (Layer.openF y) y.pos).at p := fun p hp => by
        simp only [Tree.at_modify, hag p hp, hag y.pos hA.1]
      exact ⟨⟨X, Tree.Wit.restrict hB h5 (F := y.pos)
          (fun p hp => hag p fun hd => hA.1 (hD p _ hp hd)) (List.suffix_refl _) hX⟩,
        PlacedN.restrict hD hB' hA.2 hag' fun p hp =>
          (Tree.has_modify (f := Layer.openF y) fun _ => rfl).mpr
            (hs p ((Tree.has_modify (f := Layer.openF y) fun _ => rfl).mp hp))⟩
  | .branch p c _ _, L, L₁, _, h, hA, hag, hs => by
      have hag' : ∀ q, ¬ D q → (L.add c false).at q = (L₁.add c false).at q := fun q hq => by
        simp only [Tree.at_add, hag q hq]
      exact ⟨by rw [Tree.Has, hag _ hA.1]; exact h.1, fun h' => h.2.1 (hs c h'),
        labels_mono h.2.2.1 hs,
        fun q hq => h.2.2.2.1 q (hs q hq), PlacedN.restrict hD h.2.2.2.2 hA.2.2 hag'
          fun q hq => by
            rcases Tree.has_add hq with rfl | hq
            · exact ⟨_, by rw [Tree.at_add, if_pos rfl]⟩
            · exact (Tree.le_add h.2.1 false).sk.has q (hs q hq)⟩

end restrict

/-! ## Openings typed, kept -/

namespace Tree.OpenOK

variable {L : Tree}

theorem addE (h : L.OpenOK) (d : Entry) (p : Pos) : (L.modify (Layer.addE d) p).OpenOK := by
  intro q ℓ hq y hy
  have hle : L.Le (L.modify (Layer.addE d) p) := Tree.le_modify fun ℓ _ => ℓ.le_addE d
  rw [Tree.at_modify] at hq
  split_ifs at hq with e
  · subst e
    cases hl : L.at q with
    | none => rw [hl] at hq; cases hq
    | some ℓ₀ =>
        rw [hl] at hq; cases hq
        exact hle.typed (h q ℓ₀ hl y hy)
  · exact hle.typed (h q ℓ hq y hy)

theorem openF (h : L.OpenOK) {y : VarSymb} (hy : L.Typed y.rt) :
    (L.modify (Layer.openF y) y.pos).OpenOK := by
  intro q ℓ hq z hz
  have hT : ∀ r, L.Typed r → (L.modify (Layer.openF y) y.pos).Typed r := fun r hr => by
    rwa [Tree.Typed, Tree.entry_openF]
  rw [Tree.at_modify] at hq
  split_ifs at hq with e
  · subst e
    cases hl : L.at y.pos with
    | none => rw [hl] at hq; cases hq
    | some ℓ₀ =>
        rw [hl] at hq; cases hq
        simp only [Layer.openF, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hT _ (h _ ℓ₀ hl z hz)
        · exact hT _ hy
  · exact hT _ (h q ℓ hq z hz)

theorem add (h : L.OpenOK) {c : Pos} (hc : ¬ L.Has c) (b : Bool) : (L.add c b).OpenOK := by
  intro q ℓ hq y hy
  rw [Tree.at_add] at hq
  split_ifs at hq
  · cases hq; cases hy
  · exact (Tree.le_add hc b).typed (h q ℓ hq y hy)

end Tree.OpenOK

theorem Tree.PathLe.le {L₀ L L' : Tree} {F : Pos} (h : L₀.PathLe L F) (hL : L.Le L') :
    L₀.PathLe L' F := fun p hp ℓ hℓ => by
  obtain ⟨ℓ₁, h₁, hl⟩ := h p hp ℓ hℓ
  obtain ⟨ℓ₂, h₂, hl'⟩ := hL p ℓ₁ h₁
  exact ⟨ℓ₂, h₂, hl.trans hl'⟩

/-- No root at index `n` of `q` in a tree with at most `n` entries there. -/
theorem Tree.not_typed_at {L : Tree} {q : Pos} {n : ℕ}
    (h : ∀ ℓ, L.at q = some ℓ → ℓ.entries.length ≤ n) : ¬ L.Typed ⟨q, .free n⟩ := by
  rintro ⟨ex, hex⟩
  simp only [Tree.entry] at hex
  cases hl : L.at q with
  | none => rw [hl] at hex; cases hex
  | some ℓ =>
      rw [hl] at hex
      simp only [Option.bind_some] at hex
      have := (List.getElem?_eq_some_iff.mp hex).1
      have := h ℓ hl
      omega

namespace Hole

/-- ⭐**The hole with its siblings shifted.** -/
def shiftSib (q : Pos) (n : ℕ) (e : Entry) : Hole σ → Hole σ
  | here => here
  | andL K B => andL (K.shiftSib q n e) (B.shift q n e)
  | andR A K => andR (A.shift q n e) (K.shiftSib q n e)
  | orL K B => orL (K.shiftSib q n e) (B.shift q n e)
  | orR A K => orR (A.shift q n e) (K.shiftSib q n e)
  | bind r T f e' K => bind r T f e' (K.shiftSib q n e)
  | opn y f K => opn y f (K.shiftSib q n e)
  | branch p c f K => branch p c f (K.shiftSib q n e)

variable {q : Pos} {n : ℕ} {e : Entry}

theorem shiftSib_flat : ∀ {K : Hole σ}, K.Flat → (K.shiftSib q n e).Flat
  | here, h => h
  | andL K _, h => shiftSib_flat (K := K) h
  | andR _ K, h => shiftSib_flat (K := K) h
  | orL K _, h => shiftSib_flat (K := K) h
  | orR _ K, h => shiftSib_flat (K := K) h
  | bind _ _ _ _ K, h => shiftSib_flat (K := K) h
  | opn _ _ K, h => shiftSib_flat (K := K) h
  | branch _ _ _ _, h => h

theorem shiftSib_pathIn {D : Pos → Prop} : ∀ {K : Hole σ}, K.PathIn D →
    (K.shiftSib q n e).PathIn D
  | here, h => h
  | andL K _, h => shiftSib_pathIn (K := K) h
  | andR _ K, h => shiftSib_pathIn (K := K) h
  | orL K _, h => shiftSib_pathIn (K := K) h
  | orR _ K, h => shiftSib_pathIn (K := K) h
  | bind _ _ _ _ K, h => ⟨h.1, shiftSib_pathIn (K := K) h.2⟩
  | opn _ _ K, h => ⟨h.1, shiftSib_pathIn (K := K) h.2⟩
  | branch _ _ _ K, h => ⟨h.1, shiftSib_pathIn (K := K) h.2⟩

theorem tr_shiftSib : ∀ (K : Hole σ) (L : Tree), (K.shiftSib q n e).tr L = K.tr L
  | here, _ => rfl
  | andL K _, L => tr_shiftSib K L
  | andR _ K, L => tr_shiftSib K L
  | orL K _, L => tr_shiftSib K L
  | orR _ K, L => tr_shiftSib K L
  | bind _ _ _ _ K, _ => tr_shiftSib K _
  | opn _ _ K, _ => tr_shiftSib K _
  | branch _ _ _ K, _ => tr_shiftSib K _

theorem cnt_shiftSib {D : Pos → Prop} [DecidablePred D] : ∀ (K : Hole σ) (N : MFB σ),
    ((K.shiftSib q n e).plug N).cnt D = (K.plug N).cnt D
  | here, _ => rfl
  | andL K B, N => by simp only [shiftSib, plug, MFB.cnt, cnt_shiftSib K N, MFB.cnt_shift]
  | andR A K, N => by simp only [shiftSib, plug, MFB.cnt, cnt_shiftSib K N, MFB.cnt_shift]
  | orL K B, N => by simp only [shiftSib, plug, MFB.cnt, cnt_shiftSib K N, MFB.cnt_shift]
  | orR A K, N => by simp only [shiftSib, plug, MFB.cnt, cnt_shiftSib K N, MFB.cnt_shift]
  | bind _ _ _ _ K, N => by simp only [shiftSib, plug, MFB.cnt, cnt_shiftSib K N]
  | opn _ _ K, N => by simp only [shiftSib, plug, MFB.cnt, cnt_shiftSib K N]
  | branch _ _ _ K, N => rfl

/-- A sibling has the relation symbol `r`. -/
def Occ (r : σ.RelSyms) : Hole σ → Prop
  | here => False
  | andL K B => K.Occ r ∨ B.Occ r
  | andR A K => A.Occ r ∨ K.Occ r
  | orL K B => K.Occ r ∨ B.Occ r
  | orR A K => A.Occ r ∨ K.Occ r
  | bind _ _ _ _ K => K.Occ r
  | opn _ _ K => K.Occ r
  | branch _ _ _ K => K.Occ r

theorem _root_.V13.MFB.occ_pair (r : σ.RelSyms) (A B : MFB σ) :
    Hyps.Occ r (A.atoms ++ B.atoms) ↔ A.Occ r ∨ B.Occ r := by
  simp only [MFB.Occ, Hyps.Occ, List.mem_append, or_and_right, exists_or]

theorem occ_plug (r : σ.RelSyms) : ∀ (K : Hole σ) (N : MFB σ),
    (K.plug N).Occ r ↔ K.Occ r ∨ N.Occ r
  | here, _ => by simp [plug, Occ]
  | andL K B, N => by
      change Hyps.Occ r ((K.plug N).atoms ++ B.atoms) ↔ _
      rw [MFB.occ_pair, occ_plug r K N]; simp only [Occ]; tauto
  | andR A K, N => by
      change Hyps.Occ r (A.atoms ++ (K.plug N).atoms) ↔ _
      rw [MFB.occ_pair, occ_plug r K N]; simp only [Occ]; tauto
  | orL K B, N => by
      change Hyps.Occ r ((K.plug N).atoms ++ B.atoms) ↔ _
      rw [MFB.occ_pair, occ_plug r K N]; simp only [Occ]; tauto
  | orR A K, N => by
      change Hyps.Occ r (A.atoms ++ (K.plug N).atoms) ↔ _
      rw [MFB.occ_pair, occ_plug r K N]; simp only [Occ]; tauto
  | bind _ _ _ _ K, N => occ_plug r K N
  | opn _ _ K, N => occ_plug r K N
  | branch _ _ _ K, N => occ_plug r K N

theorem occ_shiftSib (r : σ.RelSyms) : ∀ K : Hole σ, (K.shiftSib q n e).Occ r ↔ K.Occ r
  | here => Iff.rfl
  | andL K B => or_congr (occ_shiftSib r K) (MFB.occ_shift r B)
  | andR A K => or_congr (MFB.occ_shift r A) (occ_shiftSib r K)
  | orL K B => or_congr (occ_shiftSib r K) (MFB.occ_shift r B)
  | orR A K => or_congr (MFB.occ_shift r A) (occ_shiftSib r K)
  | bind _ _ _ _ K => occ_shiftSib r K
  | opn _ _ K => occ_shiftSib r K
  | branch _ _ _ K => occ_shiftSib r K

/-- Placement of the path depends only on the layers. -/
theorem Pl.congr {K : Hole σ} {L L' : Tree} {sd : ℕ} (hE : L.Eqv L') (h : K.Pl L sd) :
    K.Pl L' sd :=
  ((placedN_plug K L' sd .top).mp
    (MFB.PlacedN.congr hE ((placedN_plug K L sd .top).mpr ⟨h, trivial⟩))).1

theorem tr_congr : ∀ (K : Hole σ) {L L' : Tree}, L.Eqv L' → (K.tr L).Eqv (K.tr L')
  | here, _, _, h => h
  | andL K _, _, _, h => tr_congr K h
  | andR _ K, _, _, h => tr_congr K h
  | orL K _, _, _, h => tr_congr K h
  | orR _ K, _, _, h => tr_congr K h
  | bind _ _ _ _ K, _, _, h => tr_congr K (h.modify _ _)
  | opn _ _ K, _, _, h => tr_congr K (h.modify _ _)
  | branch _ _ _ K, _, _, h => tr_congr K (h.add _ _)

/-- ⭐**The tree at the hole commutes with a change away from the path.** -/
theorem tr_modify {D : Pos → Prop} (f : Layer → Layer) (hq : ¬ D q) : ∀ (K : Hole σ) (L : Tree),
    K.PathIn D → (K.tr (L.modify f q)).Eqv ((K.tr L).modify f q)
  | here, _, _ => Tree.Eqv.refl _
  | andL K _, L, h => tr_modify f hq K L h
  | andR _ K, L, h => tr_modify f hq K L h
  | orL K _, L, h => tr_modify f hq K L h
  | orR _ K, L, h => tr_modify f hq K L h
  | bind r T _ _ K, L, h =>
      (tr_congr K (Tree.Eqv.modify_comm L f (Layer.addE (.decl T))
        (fun e' : q = r.pos => hq (by rw [e']; exact h.1)))).trans (tr_modify f hq K _ h.2)
  | opn y _ K, L, h =>
      (tr_congr K (Tree.Eqv.modify_comm L f (Layer.openF y)
        (fun e' : q = y.pos => hq (by rw [e']; exact h.1)))).trans (tr_modify f hq K _ h.2)
  | branch _ c _ K, L, h =>
      (tr_congr K (Tree.Eqv.add_modify L f false
        (fun e' : c = q => hq (by rw [← e']; exact h.1))).symm).trans
        (tr_modify f hq K _ h.2)

/-- The tree at the hole agrees with the tree away from the path. -/
theorem tr_at {D : Pos → Prop} {p : Pos} (hp : ¬ D p) : ∀ (K : Hole σ) (L : Tree),
    K.PathIn D → (K.tr L).at p = L.at p
  | here, _, _ => rfl
  | andL K _, L, h => tr_at hp K L h
  | andR _ K, L, h => tr_at hp K L h
  | orL K _, L, h => tr_at hp K L h
  | orR _ K, L, h => tr_at hp K L h
  | bind _ _ _ _ K, _, h => (tr_at hp K _ h.2).trans
      (Tree.at_modify_ne fun e' => hp (by rw [e']; exact h.1))
  | opn _ _ K, _, h => (tr_at hp K _ h.2).trans
      (Tree.at_modify_ne fun e' => hp (by rw [e']; exact h.1))
  | branch _ _ _ K, _, h => (tr_at hp K _ h.2).trans
      (Tree.at_add_ne fun e' => hp (by rw [e']; exact h.1))

end Hole

/-! ## The shifted hole: alike under the new root, and placed -/

section shiftHole

variable {D : Pos → Prop} {q : Pos}

/-- ⭐**The shifted hole's placement**, on the tree with the new binder's entry. -/
theorem Hole.pl_shiftSib (T : VarType) (hq : ¬ D q) : ∀ (K : Hole σ) {L : Tree} {sd : ℕ}
    {ℓ : Layer}, K.PathIn D → K.Pl L sd → L.OpenOK → L.at q = some ℓ →
    (K.shiftSib q ℓ.entries.length (.decl T)).Pl (L.modify (Layer.addE (.decl T)) q) sd
  | .here, _, _, _, _, _, _, _ => trivial
  | .andL K _, _, _, _, hK, hP, hO, hℓ =>
      ⟨Hole.pl_shiftSib T hq K hK hP.1 hO hℓ, MFB.PlacedN.shift_addE hℓ hO _ hP.2⟩
  | .andR _ K, _, _, _, hK, hP, hO, hℓ =>
      ⟨MFB.PlacedN.shift_addE hℓ hO _ hP.1, Hole.pl_shiftSib T hq K hK hP.2 hO hℓ⟩
  | .orL K _, _, _, _, hK, hP, hO, hℓ =>
      ⟨Hole.pl_shiftSib T hq K hK hP.1 hO hℓ, MFB.PlacedN.shift_addE hℓ hO _ hP.2⟩
  | .orR _ K, _, _, _, hK, hP, hO, hℓ =>
      ⟨MFB.PlacedN.shift_addE hℓ hO _ hP.1, Hole.pl_shiftSib T hq K hK hP.2 hO hℓ⟩
  | .bind r T' _ _ K, L, _, _, hK, ⟨⟨ℓ', h₁, h₂, h₃, h₄⟩, hK'⟩, hO, hℓ => by
      have hne : r.pos ≠ q := fun e' => hq (e' ▸ hK.1)
      have hc := Tree.Eqv.modify_comm L (Layer.addE (.decl T')) (Layer.addE (.decl T)) hne
      refine ⟨⟨ℓ', by rw [Tree.at_modify_ne hne]; exact h₁, h₂, h₃,
        h₄.le ((Tree.le_modify fun ℓ _ => ℓ.le_addE _).trans hc.le)⟩, Hole.Pl.congr hc
          (Hole.pl_shiftSib T hq K hK.2 hK' (hO.addE _ _)
            (by rw [Tree.at_modify_ne (Ne.symm hne)]; exact hℓ))⟩
  | .opn y _ K, L, _, _, hK, ⟨⟨X, hX⟩, hK'⟩, hO, hℓ => by
      have hne : y.pos ≠ q := fun e' => hq (e' ▸ hK.1)
      have hc := Tree.Eqv.modify_comm L (Layer.openF y) (Layer.addE (.decl T)) hne
      exact ⟨⟨X, (Tree.le_modify fun ℓ _ => ℓ.le_addE _).wit hX⟩, Hole.Pl.congr hc
        (Hole.pl_shiftSib T hq K hK.2 hK' (hO.openF hX.typed)
          (by rw [Tree.at_modify_ne (Ne.symm hne)]; exact hℓ))⟩
  | .branch p c _ K, L, _, _, hK, ⟨⟨h₁, h₂, h₃, h₄⟩, hK'⟩, hO, hℓ => by
      have hne : c ≠ q := fun e' => hq (e' ▸ hK.1)
      have hm : ∀ q', (L.modify (Layer.addE (.decl T)) q).Has q' ↔ L.Has q' :=
        fun q' => Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl
      exact ⟨⟨(hm p).mpr h₁, fun h' => h₂ ((hm c).mp h'),
        labels_mono h₃ fun q' hq' => (hm q').mp hq', fun q' hq' => h₄ q' ((hm q').mp hq')⟩,
        Hole.Pl.congr (Tree.Eqv.add_modify L _ false hne)
          (Hole.pl_shiftSib T hq K hK.2 hK' (hO.add h₂ false)
            (by rw [Tree.at_add_ne (Ne.symm hne)]; exact hℓ))⟩

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐⭐**The shifted hole is alike under the new root** `⟨q, n⟩`, `n` the entries at `q`. -/
theorem Hole.corr_shift {n : ℕ} (e : Entry) (hq : ¬ D q) : ∀ (K : Hole σ) {L : Tree} {sd : ℕ},
    K.PathIn D → K.Pl L sd → (∀ ℓ, L.at q = some ℓ → ℓ.entries.length ≤ n) →
    Hole.Corr ⟨q, .free n⟩ K (K.shiftSib q n e)
  | .here, _, _, _, _, _ => .here
  | .andL K _, _, _, hK, hP, hn =>
      .andL (Hole.corr_shift e hq K hK hP.1 hn) (MFB.sibOK_shift hB h5 e hP.2 hn)
  | .andR _ K, _, _, hK, hP, hn =>
      .andR (Hole.corr_shift e hq K hK hP.2 hn) (MFB.sibOK_shift hB h5 e hP.1 hn)
  | .orL K _, _, _, hK, hP, hn =>
      .orL (Hole.corr_shift e hq K hK hP.1 hn) (MFB.sibOK_shift hB h5 e hP.2 hn)
  | .orR _ K, _, _, hK, hP, hn =>
      .orR (Hole.corr_shift e hq K hK hP.2 hn) (MFB.sibOK_shift hB h5 e hP.1 hn)
  | .bind r T _ e' K, L, _, hK, ⟨⟨ℓ, h₁, h₂, h₃, h₄⟩, hK'⟩, hn => by
      have hne : r.pos ≠ q := fun e'' => hq (e'' ▸ hK.1)
      have hn' : ∀ ℓ, (L.modify (Layer.addE (.decl T)) r.pos).at q = some ℓ →
          ℓ.entries.length ≤ n := fun ℓ h => hn ℓ (by rwa [Tree.at_modify_ne (Ne.symm hne)] at h)
      refine .bind (Hole.corr_shift e hq K hK.2 hK' hn') (fun e'' => hne (by rw [← e''])) ?_
      intro Mdl η o
      refine sat_agreeP hB h5 e'.2 ⟨fun _ _ _ => rfl, fun r' hr' ht => ?_⟩
      simp only [Env.set]
      rw [if_neg]
      rintro rfl
      rw [h₃] at hr'
      have ht' := (h₄ q hr').typed ht
      rw [Tree.Typed, Tree.entry_agree (L := L) (Tree.at_modify_ne (Ne.symm hne))] at ht'
      exact Tree.not_typed_at hn ht'
  | .opn y _ K, L, _, hK, ⟨⟨X, hX⟩, hK'⟩, hn => by
      have hne : y.pos ≠ q := fun e'' => hq (e'' ▸ hK.1)
      refine .opn (Hole.corr_shift e hq K hK.2 hK' fun ℓ h => hn ℓ
        (by rwa [Tree.at_modify_ne (Ne.symm hne)] at h)) fun Mdl η o => ?_
      exact Env.get_set_ne fun e'' => Tree.not_typed_at hn (e'' ▸ hX.typed)
  | .branch _ c _ K, L, _, hK, ⟨⟨_, h₂, _, _⟩, hK'⟩, hn => by
      have hne : c ≠ q := fun e'' => hq (e'' ▸ hK.1)
      exact .branch (Hole.corr_shift e hq K hK.2 hK' fun ℓ h => hn ℓ
        (by rwa [Tree.at_add_ne (Ne.symm hne)] at h)) (Ne.symm hne)

end shiftHole

/-! ## For the recursion -/

namespace MFB.Sand

theorem and {A A' B B' : MFB σ} (hA : A.Sand A') (hB : B.Sand B') :
    (MFB.and A B).Sand (MFB.and A' B') :=
  ((hA.plug (.andL .here B)).trans (hB.plug (.andR A' .here)))

theorem or {A A' B B' : MFB σ} (hA : A.Sand A') (hB : B.Sand B') :
    (MFB.or A B).Sand (MFB.or A' B') :=
  ((hA.plug (.orL .here B)).trans (hB.plug (.orR A' .here)))

end MFB.Sand

namespace Hole

/-- The siblings are local. -/
def Loc : Hole σ → Prop
  | here => True
  | andL K B => K.Loc ∧ B.Loc
  | andR A K => A.Loc ∧ K.Loc
  | orL K B => K.Loc ∧ B.Loc
  | orR A K => A.Loc ∧ K.Loc
  | bind _ _ _ _ K => K.Loc
  | opn _ _ K => K.Loc
  | branch _ _ _ _ => False

theorem loc_plug : ∀ (K : Hole σ), K.Flat → ∀ N : MFB σ, (K.plug N).Loc ↔ K.Loc ∧ N.Loc
  | here, _, _ => by simp [plug, Loc]
  | andL K _, hf, N => by simp only [plug, MFB.Loc, Loc, loc_plug K hf N]; tauto
  | andR _ K, hf, N => by simp only [plug, MFB.Loc, Loc, loc_plug K hf N]; tauto
  | orL K _, hf, N => by simp only [plug, MFB.Loc, Loc, loc_plug K hf N]; tauto
  | orR _ K, hf, N => by simp only [plug, MFB.Loc, Loc, loc_plug K hf N]; tauto
  | bind _ _ _ _ K, hf, N => loc_plug K hf N
  | opn _ _ K, hf, N => loc_plug K hf N

theorem has_tr : ∀ (K : Hole σ) {L : Tree} {p : Pos}, L.Has p → (K.tr L).Has p
  | here, _, _, h => h
  | andL K _, _, _, h => has_tr K h
  | andR _ K, _, _, h => has_tr K h
  | orL K _, _, _, h => has_tr K h
  | orR _ K, _, _, h => has_tr K h
  | bind _ T _ _ K, _, _, h =>
      has_tr K ((Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl).mpr h)
  | opn y _ K, _, _, h => has_tr K ((Tree.has_modify (f := Layer.openF y) fun _ => rfl).mpr h)
  | branch _ c _ K, _, p, h => has_tr K (by
      by_cases e : p = c
      · exact ⟨_, by rw [Tree.at_add, if_pos e]⟩
      · obtain ⟨ℓ, hℓ⟩ := h; exact ⟨ℓ, by rw [Tree.at_add, if_neg e]; exact hℓ⟩)

theorem Pl.grow {K : Hole σ} {L L' : Tree} {sd : ℕ} (hG : L.Grow L') (h : K.Pl L sd) :
    K.Pl L' sd :=
  ((placedN_plug K L' sd .top).mp
    (MFB.PlacedN.grow hG ((placedN_plug K L sd .top).mpr ⟨h, trivial⟩))).1

end Hole

theorem MFB.loc_shift {q : Pos} {n : ℕ} {e : Entry} : ∀ M : MFB σ, (M.shift q n e).Loc ↔ M.Loc
  | .atom _ => Iff.rfl
  | .top => Iff.rfl
  | .bot => Iff.rfl
  | .and A B => and_congr (loc_shift A) (loc_shift B)
  | .or A B => and_congr (loc_shift A) (loc_shift B)
  | .bind _ _ _ _ B => loc_shift B
  | .opn _ _ B => loc_shift B
  | .branch _ _ _ B => by simp only [MFB.shift, MFB.Loc, MFB.cnt_shift, loc_shift B]

theorem Hole.loc_shiftSib {q : Pos} {n : ℕ} {e : Entry} : ∀ K : Hole σ,
    (K.shiftSib q n e).Loc ↔ K.Loc
  | .here => Iff.rfl
  | .andL K B => and_congr (loc_shiftSib K) (MFB.loc_shift B)
  | .andR A K => and_congr (MFB.loc_shift A) (loc_shiftSib K)
  | .orL K B => and_congr (loc_shiftSib K) (MFB.loc_shift B)
  | .orR A K => and_congr (MFB.loc_shift A) (loc_shiftSib K)
  | .bind _ _ _ _ K => loc_shiftSib K
  | .opn _ _ K => loc_shiftSib K
  | .branch _ _ _ _ => Iff.rfl

/-- ⭐**A local multiformula within `a`'s subtree is away from any `D` disjoint from it.** -/
theorem MFB.away_of_loc {D : Pos → Prop} : ∀ (M : MFB σ) {L : Tree} {sd : ℕ} {a : Pos},
    M.PlacedN L sd → M.Loc → M.cnt (Sub a) = 0 → (∀ p, a <:+ p → ¬ D p) → M.Away D
  | .atom _, _, _, _, _, _, h0, hD => by
      simp only [MFB.cnt] at h0; split_ifs at h0 with e
      · exact hD _ e
  | .top, _, _, _, _, _, _, _ => trivial
  | .bot, _, _, _, _, _, _, _ => trivial
  | .and A B, _, _, _, hP, hL, h0, hD => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      exact ⟨away_of_loc A hP.1 hL.1 h0.1 hD, away_of_loc B hP.2 hL.2 h0.2 hD⟩
  | .or A B, _, _, _, hP, hL, h0, hD => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      exact ⟨away_of_loc A hP.1 hL.1 h0.1 hD, away_of_loc B hP.2 hL.2 h0.2 hD⟩
  | .bind r _ _ _ B, _, _, _, ⟨_, _, _, _, _, hP⟩, hL, h0, hD => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      split_ifs at h0 with e
      · exact ⟨hD _ e, away_of_loc B hP hL h0.2 hD⟩
      · simp at h0
  | .opn y _ B, _, _, _, hP, hL, h0, hD => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      split_ifs at h0 with e
      · exact ⟨hD _ e, away_of_loc B hP.2 hL h0.2 hD⟩
      · simp at h0
  | .branch p c _ B, _, _, a, hP, hL, h0, hD => by
      simp only [MFB.cnt] at h0
      split_ifs at h0 with e
      obtain ⟨b, rfl, -⟩ := hP.2.2.1
      have hc : a <:+ b :: p := e.trans (List.suffix_cons _ _)
      exact ⟨hD _ e, hD _ hc, away_of_loc B hP.2.2.2.2 hL.2 hL.1
        fun q hq => hD q (hc.trans hq)⟩

/-! ## Pulling every piece out of a branch -/

theorem MFB.cnt_pos_of_out {D : Pos → Prop} [DecidablePred D] : ∀ {P : MFB σ}, P.Out D →
    0 < P.cnt D
  | .atom _, h => by simp only [MFB.cnt, if_neg h]; omega
  | .top, h => h.elim
  | .bot, h => h.elim
  | .and _ _, h => h.elim
  | .or _ _, h => h.elim
  | .bind _ _ _ _ _, h => by simp only [MFB.cnt, if_neg h]; omega
  | .opn _ _ _, h => by simp only [MFB.cnt, if_neg h]; omega
  | .branch _ _ _ _, h => by simp only [MFB.cnt, if_neg h]; omega

theorem Tree.PathLe.congrAt {L₀ L L' : Tree} {F : Pos} (h : L₀.PathLe L F)
    (hag : ∀ a, a <:+ F → L.at a = L'.at a) : L₀.PathLe L' F := fun a ha ℓ hℓ => by
  rw [← hag a ha]; exact h a ha ℓ hℓ

/-- ⭐**What pulling every piece out of a branch gives**: a local multiformula between the branch's
    readings, placed on the same tree, with no new relation symbols. -/
def PullOK (p c : Pos) (f : Bool) (B : MFB σ) : Prop :=
  ∀ {L : Tree} {sd : ℕ}, (MFB.branch p c f B).PlacedN L sd → L.OpenOK →
    ∃ N : MFB σ, (MFB.branch p c f B).Sand N ∧ N.PlacedN L sd ∧ N.Loc ∧ ∀ r, N.Occ r → B.Occ r

theorem pull_base (p c : Pos) (f : Bool) (B : MFB σ) (h0 : B.cnt (MFB.Sub c) = 0)
    (hL : B.Loc) : PullOK p c f B :=
  fun hP _ => ⟨_, MFB.Sand.refl _, hP, ⟨h0, hL⟩, fun _ h => h⟩

section pull

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐⭐**One step**: an outermost piece away from `c` comes out by its template; what is left in
    the branches has fewer such pieces. -/
theorem pull_step (p c : Pos) (f : Bool) (B : MFB σ) (hB0 : 0 < B.cnt (MFB.Sub c))
    (hL : B.Loc)
    (ih : ∀ B' : MFB σ, B'.cnt (MFB.Sub c) < B.cnt (MFB.Sub c) → B'.Loc → PullOK p c f B') :
    PullOK p c f B := by
  obtain ⟨K, P, rfl, hf, hK, hOut⟩ := Hole.decomp B hB0
  obtain ⟨hKL, hPL⟩ := (Hole.loc_plug K hf P).mp hL
  have hcnt := Hole.cnt_plug K hf hK P
  have hP0 := MFB.cnt_pos_of_out hOut
  intro L sd hPl hO
  have hPl₀ := hPl
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hPl
  obtain ⟨hKP, hPP⟩ := (Hole.placedN_plug K _ sd P).mp h₅
  have hD : ∀ a q : Pos, a <:+ q → MFB.Sub c a → MFB.Sub c q := fun _ _ h h' => h'.trans h
  have hfill : ∀ N : MFB σ, N.PlacedN (K.tr (L.add c false)) sd →
      (MFB.branch p c f (K.plug N)).PlacedN L sd :=
    fun N hN => ⟨h₁, h₂, h₃, h₄, (Hole.placedN_plug K _ sd N).mpr ⟨hKP, hN⟩⟩
  have hKb : (Hole.branch p c f K).PathIn (MFB.Sub c) := ⟨List.suffix_refl c, hK⟩
  have hag : ∀ a, ¬ MFB.Sub c a → L.at a = (K.tr (L.add c false)).at a := fun a ha =>
    ((Hole.tr_at ha K _ hK).trans
      (Tree.at_add_ne fun e => ha (by rw [e]))).symm
  have hs : ∀ a, L.Has a → (K.tr (L.add c false)).Has a := fun a ha =>
    Hole.has_tr K ((Tree.le_add h₂ false).sk.has a ha)
  have hcH : (K.tr (L.add c false)).Has c := Hole.has_tr K ⟨_, by rw [Tree.at_add, if_pos rfl]⟩
  have hbt : (K.plug .bot).cnt (MFB.Sub c) = (K.plug .top).cnt (MFB.Sub c) := by
    rw [Hole.cnt_plug K hf hK .bot]; simp only [MFB.cnt, Nat.add_zero]
  obtain ⟨Nt, hSt, hPt, hLt, hOt⟩ := ih _ (by omega)
    ((Hole.loc_plug K hf .top).mpr ⟨hKL, trivial⟩) (hfill .top trivial) hO
  obtain ⟨Nb, hSb, hPb, hLb, hOb⟩ := ih _ (by omega)
    ((Hole.loc_plug K hf .bot).mpr ⟨hKL, trivial⟩) (hfill .bot trivial) hO
  have occK : ∀ (N : MFB σ) (r : σ.RelSyms), (K.plug N).Occ r → N.Occ r ∨ (K.plug P).Occ r :=
    fun N r h => by rw [Hole.occ_plug] at h ⊢; tauto
  have occT : ∀ r, Nt.Occ r → (K.plug P).Occ r := fun r h =>
    ((occK _ r (hOt r h)).resolve_left fun h' => by simp [MFB.Occ, Hyps.Occ, MFB.atoms] at h')
  have occB : ∀ r, Nb.Occ r → (K.plug P).Occ r := fun r h =>
    ((occK _ r (hOb r h)).resolve_left fun h' => by simp [MFB.Occ, Hyps.Occ, MFB.atoms] at h')
  -- a closed piece
  have closed : P.Away (MFB.Sub c) → ∃ N : MFB σ, (MFB.branch p c f (K.plug P)).Sand N ∧
      N.PlacedN L sd ∧ N.Loc ∧ ∀ r, N.Occ r → (K.plug P).Occ r := fun hA =>
    ⟨.or (.and P Nt) Nb, (sand_closed hB h5 hD hKb hPP hA).trans
      (MFB.Sand.or (MFB.Sand.and (.refl _) hSt) hSb),
      ⟨⟨MFB.PlacedN.restrict hB h5 hD hPP hA hag hs, hPt⟩, hPb⟩, ⟨⟨hPL, hLt⟩, hLb⟩,
      fun r h => by
        rcases (MFB.occ_pair r _ _).mp h with h | h
        · rcases (MFB.occ_pair r _ _).mp h with h | h
          · exact (Hole.occ_plug r K P).mpr (Or.inr h)
          · exact occT r h
        · exact occB r h⟩
  cases P with
  | top => exact hOut.elim
  | bot => exact hOut.elim
  | and _ _ => exact hOut.elim
  | or _ _ => exact hOut.elim
  | atom x => exact closed hOut
  | branch p' c' f' B' =>
      have hc' : ¬ MFB.Sub c c' := fun hcc => by
        obtain ⟨b', rfl, -⟩ := hPP.2.2.1
        rcases List.suffix_cons_iff.mp hcc with e | e
        · exact hPP.2.1 (e ▸ hcH)
        · exact hOut e
      exact closed ⟨hOut, hc', MFB.away_of_loc B' hPP.2.2.2.2 hPL.2 hPL.1 fun q h₁' h₂' => by
        rcases List.suffix_or_suffix_of_suffix h₁' h₂' with h | h
        · exact hPP.2.2.2.1 c hcH h
        · exact hc' h⟩
  | bind x T b e D' =>
      obtain ⟨ℓ, hℓ, hn, he, heP, hD'⟩ := hPP
      have hxD : ¬ MFB.Sub c x.pos := hOut
      have hLx : L.at x.pos = some ℓ := (hag _ hxD).trans hℓ
      obtain ⟨q, nm⟩ := x
      dsimp only at hn he heP hD' hxD hLx
      subst hn
      have hcq : c ≠ q := fun e' => hxD (by rw [e'])
      have hC := Hole.corr_shift hB h5 (n := ℓ.entries.length) (.decl T) hxD
        (Hole.branch p c f K) hKb ((Hole.placedN_plug (Hole.branch p c f K) L sd _).mp hPl₀).1
        (fun ℓ' h' => by rw [hLx] at h'; cases h'; exact le_rfl)
      set K' := K.shiftSib q ℓ.entries.length (.decl T)
      have hcnt' : (K'.plug D').cnt (MFB.Sub c) < (K.plug (.bind ⟨q, .free ℓ.entries.length⟩
          T b e D')).cnt (MFB.Sub c) := by
        rw [Hole.cnt_shiftSib, Hole.cnt_plug K hf hK D', hcnt]
        simp only [MFB.cnt, if_neg hxD]; omega
      have hL' : (K'.plug D').Loc :=
        (Hole.loc_plug K' (Hole.shiftSib_flat hf) D').mpr ⟨(Hole.loc_shiftSib K).mpr hKL, hPL⟩
      have hm : ∀ q', (L.modify (Layer.addE (.decl T)) q).Has q' ↔ L.Has q' :=
        fun q' => Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl
      have hPl' : (MFB.branch p c f (K'.plug D')).PlacedN
          (L.modify (Layer.addE (.decl T)) q) sd := by
        refine ⟨(hm p).mpr h₁, fun h => h₂ ((hm c).mp h),
          labels_mono h₃ fun q' hq' => (hm q').mp hq', fun q' hq' => h₄ q' ((hm q').mp hq'),
          (Hole.placedN_plug K' _ sd D').mpr ⟨?_, ?_⟩⟩
        · exact Hole.Pl.congr (Tree.Eqv.add_modify L _ false hcq)
            (Hole.pl_shiftSib T hxD K hK hKP (hO.add h₂ false)
              (by rw [Tree.at_add_ne (Ne.symm hcq)]; exact hLx))
        · rw [Hole.tr_shiftSib]
          exact MFB.PlacedN.congr ((Hole.tr_modify (Layer.addE (.decl T)) hxD K _ hK).symm.trans
            (Hole.tr_congr K (Tree.Eqv.add_modify L _ false hcq))) hD'
      obtain ⟨ND, hSD, hPD, hLD, hOD⟩ := ih _ hcnt' hL' hPl' (hO.addE _ _)
      have heP' : e.1.tree.PathLe (L.modify (Layer.addE (.decl T)) q) q :=
        heP.congrAt fun a ha => by
          have ha' : ¬ MFB.Sub c a := fun h => hxD (hD _ _ ha h)
          simp only [Tree.at_modify, ← hag a ha', ← hag q hxD]
      have occD : ∀ r, ND.Occ r → (K.plug (.bind ⟨q, .free ℓ.entries.length⟩ T b e D')).Occ r :=
        fun r h => by
          have := (Hole.occ_plug r K' D').mp (hOD r h)
          rw [Hole.occ_shiftSib] at this
          exact (Hole.occ_plug r K _).mpr this
      cases b
      · refine ⟨.and Nt (.bind ⟨q, .free ℓ.entries.length⟩ T false e ND),
          (sand_bind_second hB h5 hD hKb hC he hxD D').trans
            (MFB.Sand.and hSt (hSD.plug (.bind _ T false e .here))),
          ⟨hPt, ℓ, hLx, rfl, he, heP', hPD⟩, ⟨hLt, hLD⟩, fun r h => ?_⟩
        rcases (MFB.occ_pair r _ _).mp h with h | h
        · exact occT r h
        · exact occD r h
      · refine ⟨.or Nb (.bind ⟨q, .free ℓ.entries.length⟩ T true e ND),
          (sand_bind_first hB h5 hD hKb hC he hxD D').trans
            (MFB.Sand.or hSb (hSD.plug (.bind _ T true e .here))),
          ⟨hPb, ℓ, hLx, rfl, he, heP', hPD⟩, ⟨hLb, hLD⟩, fun r h => ?_⟩
        rcases (MFB.occ_pair r _ _).mp h with h | h
        · exact occB r h
        · exact occD r h
  | opn y b D' =>
      obtain ⟨⟨X, hX⟩, hD''⟩ := hPP
      have hyD : ¬ MFB.Sub c y.pos := hOut
      have hcy : c ≠ y.pos := fun e' => hyD (by rw [← e'])
      have hXL : L.Wit y X := Tree.Wit.restrict hB h5 (F := y.pos)
        (fun a ha => hag a fun h => hyD (hD _ _ ha h)) (List.suffix_refl _) hX
      have hcnt' : (K.plug D').cnt (MFB.Sub c) < (K.plug (.opn y b D')).cnt (MFB.Sub c) := by
        rw [Hole.cnt_plug K hf hK D', hcnt]
        simp only [MFB.cnt, if_neg hyD]; omega
      have hL' : (K.plug D').Loc := (Hole.loc_plug K hf D').mpr ⟨hKL, hPL⟩
      have hm : ∀ q', (L.modify (Layer.openF y) y.pos).Has q' ↔ L.Has q' :=
        fun q' => Tree.has_modify (f := Layer.openF y) fun _ => rfl
      have hPl' : (MFB.branch p c f (K.plug D')).PlacedN (L.modify (Layer.openF y) y.pos) sd :=
        ⟨(hm p).mpr h₁, fun h => h₂ ((hm c).mp h),
          labels_mono h₃ fun q' hq' => (hm q').mp hq', fun q' hq' => h₄ q' ((hm q').mp hq'),
          (Hole.placedN_plug K _ sd D').mpr ⟨Hole.Pl.congr (Tree.Eqv.add_modify L _ false hcy)
            (Hole.Pl.grow (Tree.Grow.openF (L.add c false) y y.pos) hKP),
            MFB.PlacedN.congr ((Hole.tr_modify (Layer.openF y) hyD K _ hK).symm.trans
              (Hole.tr_congr K (Tree.Eqv.add_modify L _ false hcy))) hD''⟩⟩
      obtain ⟨ND, hSD, hPD, hLD, hOD⟩ := ih _ hcnt' hL' hPl' (hO.openF hXL.typed)
      have occD : ∀ r, ND.Occ r → (K.plug (.opn y b D')).Occ r := fun r h => by
        have := (Hole.occ_plug r K D').mp (hOD r h)
        exact (Hole.occ_plug r K _).mpr this
      cases b
      · refine ⟨.and Nt (.opn y false ND),
          (sand_opn_second hB h5 hD hKb hX hyD D').trans
            (MFB.Sand.and hSt (hSD.plug (.opn y false .here))),
          ⟨hPt, ⟨X, hXL⟩, hPD⟩, ⟨hLt, hLD⟩, fun r h => ?_⟩
        rcases (MFB.occ_pair r _ _).mp h with h | h
        · exact occT r h
        · exact occD r h
      · refine ⟨.or Nb (.opn y true ND),
          (sand_opn_first hB h5 hD hKb hX hyD D').trans
            (MFB.Sand.or hSb (hSD.plug (.opn y true .here))),
          ⟨hPb, ⟨X, hXL⟩, hPD⟩, ⟨hLb, hLD⟩, fun r h => ?_⟩
        rcases (MFB.occ_pair r _ _).mp h with h | h
        · exact occB r h
        · exact occD r h

/-- ⭐⭐**Every piece away from `c` comes out of the branch.** -/
theorem pullAll (p c : Pos) (f : Bool) : ∀ (m : ℕ) (B : MFB σ), B.cnt (MFB.Sub c) ≤ m →
    B.Loc → PullOK p c f B
  | 0, B, hm, hL => pull_base p c f B (by omega) hL
  | m + 1, B, hm, hL => by
      by_cases h0 : B.cnt (MFB.Sub c) = 0
      · exact pull_base p c f B h0 hL
      · exact pull_step hB h5 p c f B (by omega) hL fun B' h' hL' =>
          pullAll p c f m B' (by omega) hL'

/-- ⭐⭐⭐**The normal form** (K, D, T, 4): every placed multiformula has a local one between its
    readings, placed on the same tree, with no new relation symbols. -/
theorem MFB.normal : ∀ (M : MFB σ) {L : Tree} {sd : ℕ}, M.PlacedN L sd → L.OpenOK →
    ∃ N : MFB σ, M.Sand N ∧ N.PlacedN L sd ∧ N.Loc ∧ ∀ r, N.Occ r → M.Occ r
  | .atom x, _, _, h, _ => ⟨_, .refl _, h, trivial, fun _ h => h⟩
  | .top, _, _, h, _ => ⟨_, .refl _, h, trivial, fun _ h => h⟩
  | .bot, _, _, h, _ => ⟨_, .refl _, h, trivial, fun _ h => h⟩
  | .and A B, _, _, h, hO => by
      obtain ⟨NA, sA, pA, lA, oA⟩ := MFB.normal A h.1 hO
      obtain ⟨NB, sB, pB, lB, oB⟩ := MFB.normal B h.2 hO
      refine ⟨.and NA NB, sA.and sB, ⟨pA, pB⟩, ⟨lA, lB⟩, fun r h => ?_⟩
      rcases (MFB.occ_pair r _ _).mp h with h | h
      · exact (MFB.occ_pair r _ _).mpr (.inl (oA r h))
      · exact (MFB.occ_pair r _ _).mpr (.inr (oB r h))
  | .or A B, _, _, h, hO => by
      obtain ⟨NA, sA, pA, lA, oA⟩ := MFB.normal A h.1 hO
      obtain ⟨NB, sB, pB, lB, oB⟩ := MFB.normal B h.2 hO
      refine ⟨.or NA NB, sA.or sB, ⟨pA, pB⟩, ⟨lA, lB⟩, fun r h => ?_⟩
      rcases (MFB.occ_pair r _ _).mp h with h | h
      · exact (MFB.occ_pair r _ _).mpr (.inl (oA r h))
      · exact (MFB.occ_pair r _ _).mpr (.inr (oB r h))
  | .bind r T f e B, _, _, ⟨ℓ, h₁, h₂, h₃, h₄, h₅⟩, hO => by
      obtain ⟨N, sN, pN, lN, oN⟩ := MFB.normal B h₅ (hO.addE _ _)
      exact ⟨.bind r T f e N, sN.plug (.bind r T f e .here), ⟨ℓ, h₁, h₂, h₃, h₄, pN⟩, lN, oN⟩
  | .opn y f B, _, _, ⟨⟨X, hX⟩, h⟩, hO => by
      obtain ⟨N, sN, pN, lN, oN⟩ := MFB.normal B h (hO.openF hX.typed)
      exact ⟨.opn y f N, sN.plug (.opn y f .here), ⟨⟨X, hX⟩, pN⟩, lN, oN⟩
  | .branch p c f B, _, _, ⟨h₁, h₂, h₃, h₄, h₅⟩, hO => by
      obtain ⟨N, sN, pN, lN, oN⟩ := MFB.normal B h₅ (hO.add h₂ false)
      obtain ⟨N', sN', pN', lN', oN'⟩ := pullAll hB h5 p c f _ N le_rfl lN
        ⟨h₁, h₂, h₃, h₄, pN⟩ hO
      exact ⟨N', (sN.plug (.branch p c f .here)).trans sN', pN', lN', fun r h => oN r (oN' r h)⟩

end pull

end V13
