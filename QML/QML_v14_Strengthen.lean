import QML.QML_v14_Full
import QML.QML_v14_MoveComp
import QML.QML_v14_EqHLaws

/-!
# QML v14 — strengthening: removing a region nothing mentions

`docs/v14-plan.md` §7.2p, route (3) (a spike first, now the linear trees' base).  A **region**
`R` (a set of positions of the tree, closed upwards) is removed: `Tree.Shrink R L L'` says `L'` is
`L` without it, every other layer kept as it is.  Without B and 5 every move goes up, so a move
between kept positions passes only through kept ones, and what is typed or well formed in `L` and
mentions only kept positions is so in `L'`.  Terms whose addresses, `@`-targets and content types
avoid `R` (`Term.Within`) are rebuilt over the smaller view (`Term.shrink`).

Metatheory: classical where convenient; not part of the proof library.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Moves go up without B and 5 -/

/-- ⭐**Without B and 5 a move goes up**: its target extends its source. -/
theorem Tree.Arrow.suffix (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) {L : Tree} :
    ∀ {p q : Pos}, L.Arrow p q → p <:+ q := by
  intro p q h
  induction h with
  | up _ _ => exact List.suffix_cons _ _
  | refl _ _ => exact List.suffix_refl _
  | symm hB' _ _ _ => exact absurd (hB ▸ hB') (by decide)
  | trans _ _ _ i₁ i₂ => exact i₁.trans i₂
  | eucl h5' _ _ _ _ _ => exact absurd (h5 ▸ h5') (by decide)

/-! ## Skeletons: the positions alone -/

/-- ⭐**A tree's skeleton**: its positions, each layer emptied but for its frozenness.  Moves and
    well-formed types look only at positions, and a skeleton is good for free. -/
def Tree.skel (L : Tree) : Tree := L.map fun q => (q.1, Layer.new q.2.frozen)

theorem Tree.at_skel : ∀ (L : Tree) (p : Pos),
    Tree.at (Tree.skel L) p = Option.map (fun ℓ => Layer.new ℓ.frozen) (Tree.at L p)
  | [], _ => rfl
  | (q, ℓ) :: L, p => by
      change (if p = q then some (Layer.new ℓ.frozen) else Tree.at (Tree.skel L) p) =
        Option.map _ (if p = q then some ℓ else Tree.at L p)
      split_ifs
      · rfl
      · exact Tree.at_skel L p

theorem Tree.skel_sk (L : Tree) : L.skel.Sk L ∧ L.Sk L.skel := by
  refine ⟨⟨fun p ⟨ℓ, h⟩ => ?_, fun p ⟨ℓ, h, hf⟩ => ?_⟩,
    ⟨fun p ⟨ℓ, h⟩ => ?_, fun p ⟨ℓ, h, hf⟩ => ?_⟩⟩
  · rw [Tree.at_skel] at h
    obtain ⟨ℓ₀, h₀, -⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ℓ₀, h₀⟩
  · rw [Tree.at_skel] at h
    obtain ⟨ℓ₀, h₀, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ℓ₀, h₀, hf⟩
  · exact ⟨Layer.new ℓ.frozen, by rw [Tree.at_skel, h]; rfl⟩
  · exact ⟨Layer.new ℓ.frozen, by rw [Tree.at_skel, h]; rfl, hf⟩

/-- ⭐**A skeleton is good** when its positions are numbered below `bd` and closed under parents. -/
theorem Tree.skel_good {L : Tree} {bd : ℕ} (boxes : ∀ p, L.Has p → ∀ d ∈ p, d < bd)
    (root : L.Has []) (parent : ∀ b p, L.Has (b :: p) → L.Has p) : L.skel.Good bd where
  boxes p hp := boxes p ((Tree.skel_sk L).1.has p hp)
  opened p ℓ hℓ y hy := by
    rw [Tree.at_skel] at hℓ
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp hℓ
    cases hy
  supp r T hr := by
    obtain ⟨p, n⟩ := r
    cases n <;> simp only [Tree.entry, Tree.at_skel] at hr <;>
      cases h : L.at p <;> rw [h] at hr <;> cases hr
  wf r T hr := by
    obtain ⟨p, n⟩ := r
    cases n <;> simp only [Tree.entry, Tree.at_skel] at hr <;>
      cases h : L.at p <;> rw [h] at hr <;> cases hr
  root := (Tree.skel_sk L).2.has _ root
  parent b p hp := (Tree.skel_sk L).2.has _ (parent b p ((Tree.skel_sk L).1.has _ hp))

/-! ## Removing a region: positions -/

/-- ⭐**`L'` has `L`'s positions outside the region `R`**, which is closed upwards and rooted
    in `L` (each of its positions extends one of `L`'s in it). -/
structure Tree.PosShrink (R : Pos → Prop) (L L' : Tree) : Prop where
  has : ∀ p, L'.Has p ↔ L.Has p ∧ ¬ R p
  free : ∀ p, L.Free p → ¬ R p → L'.Free p
  up : ∀ b p, R p → R (b :: p)
  rooted : ∀ p, R p → ∃ q, L.Has q ∧ R q ∧ q <:+ p

namespace Tree.PosShrink

variable {R : Pos → Prop} {L L' : Tree}

/-- The region is closed under extension. -/
theorem up_suffix (h : Tree.PosShrink R L L') {p q : Pos} (hp : R p) (hq : p <:+ q) : R q := by
  obtain ⟨l, rfl⟩ := hq
  induction l with
  | nil => exact hp
  | cons b l ih => exact h.up b _ ih

/-- A new branch of a kept position is outside the region. -/
theorem not_child (h : Tree.PosShrink R L L') {b : ℕ} {p : Pos} (hp : ¬ R p)
    (hc : ¬ L.Has (b :: p)) : ¬ R (b :: p) := fun e => by
  obtain ⟨q, hq, hR, hs⟩ := h.rooted _ e
  rcases List.suffix_cons_iff.mp hs with rfl | hs
  · exact hc hq
  · exact hp (h.up_suffix hR hs)

/-- ⭐**A move between kept positions is a move of the smaller tree.** -/
theorem arrow (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (h : Tree.PosShrink R L L') : ∀ {p q : Pos}, L.Arrow p q → ¬ R q → L'.Arrow p q := by
  intro p q ha
  induction ha with
  | up hp hbp =>
      intro hR
      have hR' : ¬ R _ := fun e => hR (h.up _ _ e)
      exact .up ((h.has _).mpr ⟨hp, hR'⟩) ((h.has _).mpr ⟨hbp, hR⟩)
  | refl hT hp => intro hR; exact .refl hT ((h.has _).mpr ⟨hp, hR⟩)
  | symm hB' _ _ _ => exact absurd (hB ▸ hB') (by decide)
  | trans h4 a₁ a₂ i₁ i₂ =>
      intro hR
      exact .trans h4 (i₁ fun e => hR (h.up_suffix e (a₂.suffix hB h5))) (i₂ hR)
  | eucl h5' _ _ _ _ _ => exact absurd (h5 ▸ h5') (by decide)

/-- A new position outside the region, added to both trees. -/
theorem add (h : Tree.PosShrink R L L') {c : Pos} (hc : ¬ L.Has c) (hcR : ¬ R c) (f : Bool) :
    Tree.PosShrink R (L.add c f) (L'.add c f) where
  has p := by
    constructor
    · intro hp
      rcases Tree.has_add hp with rfl | hp
      · exact ⟨⟨_, if_pos rfl⟩, hcR⟩
      · exact ⟨(Tree.le_add hc f).sk.has _ ((h.has p).mp hp).1, ((h.has p).mp hp).2⟩
    · rintro ⟨hp, hR⟩
      rcases Tree.has_add hp with rfl | hp
      · exact ⟨_, if_pos rfl⟩
      · by_cases e : p = c
        · exact ⟨_, by rw [Tree.at_add, if_pos e]⟩
        · obtain ⟨ℓ, hℓ⟩ := (h.has p).mpr ⟨hp, hR⟩
          exact ⟨ℓ, by rw [Tree.at_add, if_neg e]; exact hℓ⟩
  free p hp hR := by
    obtain ⟨ℓ, hℓ, hf⟩ := hp
    rw [Tree.at_add] at hℓ
    by_cases e : p = c
    · rw [if_pos e] at hℓ
      cases hℓ
      exact ⟨_, by rw [Tree.at_add, if_pos e], hf⟩
    · rw [if_neg e] at hℓ
      obtain ⟨ℓ', h', hf'⟩ := h.free p ⟨ℓ, hℓ, hf⟩ hR
      exact ⟨ℓ', by rw [Tree.at_add, if_neg e]; exact h', hf'⟩
  up := h.up
  rooted p hp := (h.rooted p hp).imp fun _ ⟨hq, hR, hs⟩ => ⟨(Tree.le_add hc f).sk.has _ hq, hR, hs⟩

/-- The same positions with layers emptied. -/
theorem skel (h : Tree.PosShrink R L L') : Tree.PosShrink R L L'.skel where
  has p := ⟨fun hp => (h.has p).mp ((Tree.skel_sk L').1.has p hp),
    fun hp => (Tree.skel_sk L').2.has p ((h.has p).mpr hp)⟩
  free p hp hR := (Tree.skel_sk L').2.free p (h.free p hp hR)
  up := h.up
  rooted := h.rooted

/-- The smaller tree's skeleton is good. -/
theorem skel_good (h : Tree.PosShrink R L L') {bd : ℕ} (hg : L.Good bd) (h0 : ¬ R []) :
    L'.skel.Good bd :=
  Tree.skel_good (fun p hp => hg.boxes p ((h.has p).mp hp).1) ((h.has []).mpr ⟨hg.root, h0⟩)
    fun b p hp => (h.has p).mpr ⟨hg.parent b p ((h.has _).mp hp).1,
      fun e => ((h.has _).mp hp).2 (h.up b p e)⟩

end Tree.PosShrink

/-! ## Removing a region -/

/-- ⭐**`L'` is `L` without the region `R`**: closed upwards, within `L`, every other layer kept. -/
structure Tree.Shrink (R : Pos → Prop) (L L' : Tree) : Prop where
  keep : ∀ p, ¬ R p → L'.at p = L.at p
  drop : ∀ p, R p → L'.at p = none
  up : ∀ b p, R p → R (b :: p)
  rooted : ∀ p, R p → ∃ q, L.Has q ∧ R q ∧ q <:+ p

namespace Tree.Shrink

variable {R : Pos → Prop} {L L' : Tree}

theorem has' (h : Tree.Shrink R L L') {p : Pos} (hp : L'.Has p) : L.Has p ∧ ¬ R p := by
  by_cases hR : R p
  · obtain ⟨_, e⟩ := hp
    rw [h.drop p hR] at e
    cases e
  · rw [Tree.Has, h.keep p hR] at hp
    exact ⟨hp, hR⟩

/-- ⭐**The positions alone.** -/
theorem pos (h : Tree.Shrink R L L') : Tree.PosShrink R L L' where
  has p := ⟨h.has', fun ⟨hp, hR⟩ => by rw [Tree.Has, h.keep p hR]; exact hp⟩
  free p hp hR := by rw [Tree.Free, h.keep p hR]; exact hp
  up := h.up
  rooted := h.rooted

theorem entry (h : Tree.Shrink R L L') {r : Root} {T : Ty} (hr : L.entry r = some T)
    (hR : ¬ R r.pos) : L'.entry r = some T := by
  obtain ⟨p, n⟩ := r
  cases n <;> simp only [Tree.entry] at hr ⊢ <;> rw [h.keep p hR] <;> exact hr

theorem opened (h : Tree.Shrink R L L') {y : Addr} (hy : L.Opened y) (hR : ¬ R y.pos) :
    L'.Opened y := by
  rw [Tree.Opened, h.keep _ hR]; exact hy

end Tree.Shrink

/-- Avoiding the region: positions outside it. -/
abbrev Avoid (R : Pos → Prop) : Pos → Prop := fun p => ¬ R p

namespace Tree.Shrink

variable {R : Pos → Prop} {L L' : Tree}

/-- ⭐**An address avoiding the region keeps its type.** -/
theorem ref (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) (h : Tree.Shrink R L L') :
    ∀ {v : Addr} {T : Ty}, L.Ref v T → v.Supp (Avoid R) (fun r => Avoid R r.pos) → L'.Ref v T
  | .root _, _, hv, hs => h.entry hv hs
  | .step _ .fst, _, ⟨B, hv⟩, hs => ⟨B, h.ref hB h5 hv hs.1⟩
  | .step _ .snd, _, ⟨A, hv⟩, hs => ⟨A, h.ref hB h5 hv hs.1⟩
  | .step _ (.app _), _, ⟨B, hv, ha, e⟩, hs =>
    ⟨B, h.ref hB h5 hv hs.1, h.pos.arrow hB h5 ha hs.2, e⟩
  | .step v (.at u), T, hv, hs => h.ref hB h5 (v := v) (T := .at (.free u) T) hv hs.1
  | .step _ (.dia _), _, ⟨A, hv, ha, e, ho⟩, hs =>
      ⟨A, h.ref hB h5 hv hs.1, h.pos.arrow hB h5 ha hs.2, e, h.opened ho hs.2⟩

theorem wit (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) (h : Tree.Shrink R L L') :
    ∀ {y : Addr} {X : Ty}, L.Wit y X → y.Supp (Avoid R) (fun r => Avoid R r.pos) → L'.Wit y X
  | .step _ (.dia _), _, ⟨A, hv, ha, e⟩, hs =>
    ⟨A, h.ref hB h5 hv hs.1, h.pos.arrow hB h5 ha hs.2, e⟩
  | .root _, _, hy, _ => hy.elim
  | .step _ .fst, _, hy, _ => hy.elim
  | .step _ .snd, _, hy, _ => hy.elim
  | .step _ (.app _), _, hy, _ => hy.elim
  | .step _ (.at _), _, hy, _ => hy.elim

/-- A new layer outside the region, added to both trees. -/
theorem add (h : Tree.Shrink R L L') {c : Pos} (hc : ¬ L.Has c) (hcR : ¬ R c) (f : Bool) :
    Tree.Shrink R (L.add c f) (L'.add c f) where
  keep p hp := by
    rw [Tree.at_add, Tree.at_add]
    split_ifs
    · rfl
    · exact h.keep p hp
  drop p hp := by
    rw [Tree.at_add, if_neg (fun e : p = c => hcR (e ▸ hp))]
    exact h.drop p hp
  up := h.up
  rooted p hp := (h.rooted p hp).imp fun _ ⟨hq, hR, hs⟩ => ⟨(Tree.le_add hc f).sk.has _ hq, hR, hs⟩

/-- A layer outside the region changed in both trees. -/
theorem modify (h : Tree.Shrink R L L') {c : Pos} (hc : ¬ R c) (g : Layer → Layer) :
    Tree.Shrink R (L.modify g c) (L'.modify g c) where
  keep p hp := by
    rw [Tree.at_modify, Tree.at_modify, h.keep c hc, h.keep p hp]
  drop p hp := by
    rw [Tree.at_modify, if_neg (fun e : p = c => hc (e ▸ hp))]
    exact h.drop p hp
  up := h.up
  rooted p hp := (h.rooted p hp).imp fun _ ⟨hq, hR, hs⟩ => ⟨Tree.has_modify_iff.mpr hq, hR, hs⟩

end Tree.Shrink

/-! ## Types -/

/-- Types mention no roots: their support's root part is any. -/
theorem Ty.Supp.anyQ {P : Pos → Prop} {Q Q' : Root → Prop} :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → A.Supp P Q' k
  | _, .base, _ => trivial
  | _, .unit, _ => trivial
  | _, .prod _ _, h => ⟨Ty.Supp.anyQ h.1, Ty.Supp.anyQ h.2⟩
  | _, .nu _, h => Ty.Supp.anyQ (k := _ + 1) h
  | _, .at _ _, h => ⟨h.1, Ty.Supp.anyQ h.2⟩
  | _, .dia _, h => Ty.Supp.anyQ (k := _ + 1) h

/-- Two supports at once. -/
theorem Ty.Supp.and {P P' : Pos → Prop} {Q Q' : Root → Prop} :
    ∀ {k : ℕ} {A : Ty}, A.Supp P Q k → A.Supp P' Q' k → A.Supp (fun q => P q ∧ P' q) Q k
  | _, .base, _, _ => trivial
  | _, .unit, _, _ => trivial
  | _, .prod _ _, h, h' => ⟨Ty.Supp.and h.1 h'.1, Ty.Supp.and h.2 h'.2⟩
  | _, .nu _, h, h' => Ty.Supp.and (k := _ + 1) h h'
  | _, .at w _, h, h' => by
      refine ⟨?_, Ty.Supp.and h.2 h'.2⟩
      cases w with
      | free _ => exact ⟨h.1, h'.1⟩
      | bnd _ => exact h.1
  | _, .dia _, h, h' => Ty.Supp.and (k := _ + 1) h h'

/-- ⭐**A well-formed type avoiding the region is well formed in the smaller tree.** -/
theorem Tree.WfTy.shrink (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) {L : Tree}
    {p : Pos} {A : Ty} (hA : L.WfTy p A) :
    ∀ {R : Pos → Prop} {L' : Tree} {bd : ℕ}, Tree.PosShrink R L L' → L.Good bd → L'.Good bd →
      L.Has p → ¬ R p → A.Supp (Avoid R) (fun _ => True) 0 → L'.WfTy p A := by
  induction hA with
  | base => intros; exact .base
  | unit => intros; exact .unit
  | prod _ _ ih₁ ih₂ =>
      intro _ _ _ h hg hg' hp hR hs
      exact .prod (ih₁ h hg hg' hp hR hs.1) (ih₂ h hg hg' hp hR hs.2)
  | @nu L p B hB' ih =>
      intro R L' bd h hg hg' hp hR hs
      have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
      have hcR : ¬ R (bd :: p) := h.not_child hR hc
      have hsL : B.Supp L.Has L.HasRoot 1 := (Tree.WfTy.nu hB').supp hg hp
      refine Tree.WfTy.nu_of_bd hg' ((h.has _).mpr ⟨hp, hR⟩)
        (Ty.Supp.anyQ (Ty.Supp.mono (P := fun q => L.Has q ∧ Avoid R q)
          (fun q hq => (h.has q).mpr hq) (fun _ _ => trivial) (Nat.le_refl _)
          (Ty.Supp.and hsL hs))) fun f => ?_
      exact ih bd (hg.freshB (Nat.le_refl _)) f (h.add hc hcR f) (hg.addB hp (Nat.le_refl _) f)
        (hg'.addB ((h.has _).mpr ⟨hp, hR⟩) (Nat.le_refl _) f) ((Tree.le_add hc f).sk.has _ hp) hR
        (Ty.Supp.inst hcR (Nat.le_refl 0) hs)
  | «at» ha _ ih =>
      intro _ _ _ h hg hg' _ _ hs
      exact .at (h.arrow hB h5 ha hs.1) (ih h hg hg' (Tree.Arrow.has ha).2 hs.1 hs.2)
  | @dia L p A hA' ih =>
      intro R L' bd h hg hg' hp hR hs
      have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
      have hcR : ¬ R (bd :: p) := h.not_child hR hc
      have hsL : A.Supp L.Has L.HasRoot 1 := (Tree.WfTy.dia hA').supp hg hp
      refine Tree.WfTy.dia_of_bd hg' ((h.has _).mpr ⟨hp, hR⟩)
        (Ty.Supp.anyQ (Ty.Supp.mono (P := fun q => L.Has q ∧ Avoid R q)
          (fun q hq => (h.has q).mpr hq) (fun _ _ => trivial) (Nat.le_refl _)
          (Ty.Supp.and hsL hs))) fun f => ?_
      exact ih bd (hg.freshB (Nat.le_refl _)) f (h.add hc hcR f) (hg.addB hp (Nat.le_refl _) f)
        (hg'.addB ((h.has _).mpr ⟨hp, hR⟩) (Nat.le_refl _) f) ⟨Layer.new f, if_pos rfl⟩ hcR
        (Ty.Supp.inst hcR (Nat.le_refl 0) hs)

/-- ⭐**The same, the smaller tree's goodness not needed**: through its skeleton. -/
theorem Tree.WfTy.shrink' (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) {L : Tree}
    {p : Pos} {A : Ty} (hA : L.WfTy p A) {R : Pos → Prop} {L' : Tree} {bd : ℕ}
    (h : Tree.PosShrink R L L') (hg : L.Good bd) (hp : L.Has p) (hR : ¬ R p)
    (hs : A.Supp (Avoid R) (fun _ => True) 0) : L'.WfTy p A :=
  (hA.shrink hB h5 h.skel hg (h.skel_good hg fun e => hR (h.up_suffix e List.nil_suffix))
    hp hR hs).of_sk (Tree.skel_sk L').1

/-! ## The smaller tree is good -/

/-- ⭐**The smaller tree is good** when its layers' entries and openings avoid the region. -/
theorem Tree.Good.shrink (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) {R : Pos → Prop}
    {L L' : Tree} {bd : ℕ} (hg : L.Good bd) (h : Tree.Shrink R L L') (h0 : ¬ R [])
    (hent : ∀ r T, ¬ R r.pos → L.entry r = some T → T.Supp (Avoid R) (fun _ => True) 0)
    (hop : ∀ p ℓ, ¬ R p → L.at p = some ℓ → ∀ y ∈ ℓ.opened,
      y.Supp (Avoid R) (fun r => Avoid R r.pos)) : L'.Good bd where
  boxes p hp := hg.boxes p (h.has' hp).1
  opened p ℓ hℓ y hy := by
    have hR : ¬ R p := (h.has' ⟨ℓ, hℓ⟩).2
    rw [h.keep p hR] at hℓ
    obtain ⟨e, X, hX⟩ := hg.opened p ℓ hℓ y hy
    exact ⟨e, X, h.wit hB h5 hX (hop p ℓ hR hℓ y hy)⟩
  supp r T hr := by
    have hR : ¬ R r.pos := (h.has' (Tree.HasRoot.has ⟨T, hr⟩)).2
    have hrL : L.entry r = some T := by
      obtain ⟨p, n⟩ := r
      cases n <;> simp only [Tree.entry] at hr ⊢ <;> rw [← h.keep p hR] <;> exact hr
    exact Ty.Supp.anyQ (Ty.Supp.mono (P := fun q => L.Has q ∧ Avoid R q)
      (fun q hq => (h.pos.has q).mpr hq) (fun _ _ => trivial) (Nat.le_refl _)
      (Ty.Supp.and (hg.supp r T hrL) (hent r T hR hrL)))
  wf r T hr := by
    have hR : ¬ R r.pos := (h.has' (Tree.HasRoot.has ⟨T, hr⟩)).2
    have hrL : L.entry r = some T := by
      obtain ⟨p, n⟩ := r
      cases n <;> simp only [Tree.entry] at hr ⊢ <;> rw [← h.keep p hR] <;> exact hr
    exact (hg.wf r T hrL).shrink' hB h5 h.pos hg (Tree.HasRoot.has ⟨T, hrL⟩) hR
      (hent r T hR hrL)
  root := (h.pos.has []).mpr ⟨hg.root, h0⟩
  parent b p hp := (h.pos.has p).mpr ⟨hg.parent b p (h.has' hp).1,
    fun e => (h.has' hp).2 (h.up b p e)⟩

/-! ## Views -/

/-- ⭐**`V'` is `V` without the region**: same next branch and focus. -/
structure View.Shrink (R : Pos → Prop) (V V' : View) : Prop where
  tree : Tree.Shrink R V.tree V'.tree
  bd : V'.bd = V.bd
  focus : V'.focus = V.focus

namespace View.Shrink

variable {R : Pos → Prop} {V V' : View}

theorem c (h : V.Shrink R V') : V'.c = V.c := by
  simp only [View.c, View.newAt, h.bd, h.focus]

theorem child (h : V.Shrink R V') : V.child.Shrink R V'.child where
  tree := by
    change Tree.Shrink R (V.tree.add V.c true) (V'.tree.add V'.c true)
    rw [h.c]
    exact h.tree.add (V.not_has_bd _)
      (h.tree.pos.not_child (h.tree.has' (h.focus ▸ V'.here)).2 (V.not_has_bd _)) true
  bd := by simp only [View.child, View.addChild, h.bd]
  focus := h.focus

theorem «at» (h : V.Shrink R V') {t t' : Pos} (e : t' = t) (ht : V.tree.Has t)
    (ht' : V'.tree.Has t') : (V.at t ht).Shrink R (V'.at t' ht') :=
  ⟨h.tree, h.bd, e⟩

theorem openW (h : V.Shrink R V') {y y' : Addr} (e : y' = y) (hR : ¬ R y.pos)
    (hy : ∃ X, V.tree.Wit y X) (hy' : ∃ X, V'.tree.Wit y' X) :
    (V.openW y hy).Shrink R (V'.openW y' hy') := by
  subst e
  exact ⟨h.tree.modify hR _, h.bd, h.focus⟩

theorem ty (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) (h : V.Shrink R V')
    {v : Addr} {T : V14.Ty} (hv : V.Ty v T) (hs : v.Supp (Avoid R) (fun r => Avoid R r.pos)) :
    V'.Ty v T :=
  ⟨hv.1.trans h.focus.symm, h.tree.ref hB h5 hv.2 hs⟩

end View.Shrink

/-! ## Terms -/

mutual
  /-- Applications whose terms avoid the region. -/
  def Func.Within (R : Pos → Prop) : {V : View} → {n : ℕ} → Func σ V n → Prop
    | _, _, .F _ => True
    | _, _, .eval f t => Func.Within R f ∧ Term.Within R t

  /-- ⭐**A term avoiding the region**: its addresses, `@`-targets and content types. -/
  def Term.Within (R : Pos → Prop) : {V : View} → {T : Ty} → Term σ V T → Prop
    | _, _, .var v _ => v.Supp (Avoid R) (fun r => Avoid R r.pos)
    | _, _, .func f => Func.Within R f
    | _, _, .unit => True
    | _, _, .pair t s => Term.Within R t ∧ Term.Within R s
    | _, _, .nutm t => Term.Within R t
    | _, _, .atm t _ u => ¬ R t ∧ Term.Within R u
    | _, _, .diatm (A := A) x _ _ u =>
        x.Supp (Avoid R) (fun r => Avoid R r.pos) ∧ A.Supp (Avoid R) (fun _ => True) 0 ∧
          Term.Within R u
end

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)

mutual
  /-- Applications rebuilt over the smaller view. -/
  def Func.shrink {R : Pos → Prop} : {V V' : View} → V.Shrink R V' → {n : ℕ} →
      (f : Func σ V n) → Func.Within R f → Func σ V' n
    | _, _, _, _, .F f, _ => .F f
    | _, _, h, _, .eval f t, hw => .eval (Func.shrink h f hw.1) (Term.shrink h t hw.2)

  /-- ⭐**A term avoiding the region, rebuilt over the smaller view.** -/
  def Term.shrink {R : Pos → Prop} : {V V' : View} → V.Shrink R V' → {T : Ty} →
      (t : Term σ V T) → Term.Within R t → Term σ V' T
    | _, _, h, _, .var v hv, hw => .var v (h.ty hB h5 hv hw)
    | _, _, h, _, .func f, hw => .func (Func.shrink h f hw)
    | _, _, _, _, .unit, _ => .unit
    | _, _, h, _, .pair t s, hw => .pair (Term.shrink h t hw.1) (Term.shrink h s hw.2)
    | V, V', h, _, .nutm (B := B) t, hw =>
        have e : Ty.nu (B.abst 0 V'.c) = Ty.nu (B.abst 0 V.c) := by rw [h.c]
        e ▸ .nutm (Term.shrink h.child t hw)
    | _, _, h, _, .atm t ha u, hw =>
        have ha' : _ := h.focus ▸ h.tree.pos.arrow hB h5 ha hw.1
        .atm t ha' (Term.shrink (h.at rfl ha.has.2 ha'.has.2) u hw.2)
    | V, V', h, _, .diatm (A := A) x hx hA u, hw =>
        have hx' : ∃ X, V'.Ty x (.dia X) := hx.elim fun X hX => ⟨X, h.ty hB h5 hX hw.1⟩
        have hcR : ¬ R V.c := h.tree.pos.not_child (h.tree.has' (h.focus ▸ V'.here)).2
          (V.not_has_bd _)
        have hA' : V'.child.tree.WfTy V'.c A := by
          rw [h.c]
          exact hA.shrink' hB h5 h.child.tree.pos V.child.good V.child_has_c hcR hw.2.1
        have hm : (V.diaBody x hx).Shrink R (V'.diaBody x hx') :=
          (h.child.at h.c V.child_has_c V'.child_has_c).openW (y := V.contC x)
            (by simp only [View.contC, h.c]) hcR _ _
        have e : Ty.dia (A.abst 0 V'.c) = Ty.dia (A.abst 0 V.c) := by rw [h.c]
        e ▸ .diatm x hx' hA' (Term.shrink hm u hw.2.2)
end

/-! ## Contexts and formulas -/

/-- ⭐**`Γ'` is `Γ` without the region**, with the same next bound name. -/
structure Ctx.Shrink (R : Pos → Prop) (Γ Γ' : Ctx) : Prop where
  view : Γ.toView.Shrink R Γ'.toView
  sd : Γ'.sd = Γ.sd

namespace Ctx.Shrink

variable {R : Pos → Prop} {Γ Γ' : Ctx}

theorem nu (h : Γ.Shrink R Γ') (m : Pos) (hm : Γ.tree.Has m) (hm' : Γ'.tree.Has m) :
    (Γ.nu m hm).Shrink R (Γ'.nu m hm') where
  view := by
    refine ⟨?_, by simp only [Ctx.nu, View.addChild, h.view.bd], h.view.focus⟩
    change Tree.Shrink R (Γ.tree.add (Γ.bd :: m) false) (Γ'.tree.add (Γ'.bd :: m) false)
    rw [h.view.bd]
    exact h.view.tree.add (Γ.toView.not_has_bd _)
      (h.view.tree.pos.not_child ((h.view.tree.pos.has m).mp hm').2 (Γ.toView.not_has_bd _)) false
  sd := by
    change (Γ'.tree.add (Γ'.bd :: m) false).nextSlot = (Γ.tree.add (Γ.bd :: m) false).nextSlot
    exact h.sd

theorem goto (h : Γ.Shrink R Γ') (t : Pos) (ha : Γ.tree.Arrow Γ.focus t)
    (ha' : Γ'.tree.Arrow Γ'.focus t) : (Γ.goto t ha).Shrink R (Γ'.goto t ha') :=
  ⟨h.view.at rfl _ _, h.sd⟩

theorem openW (h : Γ.Shrink R Γ') {y : Addr} (hR : ¬ R y.pos) (hy : ∃ X, Γ.tree.Wit y X)
    (hy' : ∃ X, Γ'.tree.Wit y X) : (Γ.openW y hy).Shrink R (Γ'.openW y hy') where
  view := h.view.openW rfl hR hy hy'
  sd := by
    change (Γ'.tree.openW y).nextSlot = (Γ.tree.openW y).nextSlot
    rw [Tree.nextSlot_openW, Tree.nextSlot_openW]
    exact h.sd

theorem bind (h : Γ.Shrink R Γ') (T : Ty) (hT : Γ.toView.WfTy T) (hT' : Γ'.toView.WfTy T) :
    (Γ.bind T hT).Shrink R (Γ'.bind T hT') where
  view := by
    have hR : ¬ R Γ.focus := (h.view.tree.has' (h.view.focus ▸ Γ'.here)).2
    refine ⟨?_, h.view.bd, h.view.focus⟩
    change Tree.Shrink R (Γ.tree.modify (Layer.bindF Γ.sd T) Γ.focus)
      (Γ'.tree.modify (Layer.bindF Γ'.sd T) Γ'.focus)
    rw [h.sd, h.view.focus]
    exact h.view.tree.modify hR _
  sd := by
    change (Γ'.tree.modify (Layer.bindF Γ'.sd T) Γ'.focus).nextSlot =
      (Γ.tree.modify (Layer.bindF Γ.sd T) Γ.focus).nextSlot
    rw [Tree.nextSlot_bind _ _ _ _ Γ'.here, Tree.nextSlot_bind _ _ _ _ Γ.here]
    exact congrArg₂ max (congrArg (· + 1) h.sd) h.sd

end Ctx.Shrink

/-- Relations whose terms avoid the region. -/
def Rel.Within (R : Pos → Prop) : {V : View} → {n : ℕ} → Rel σ V n → Prop
  | _, _, .R _ => True
  | _, _, .eval ρ t => Rel.Within R ρ ∧ Term.Within R t

/-- ⭐**A formula avoiding the region**: its terms, quantified types, `ν`- and `goto`-places
    and opened contents. -/
def WFF.Within (R : Pos → Prop) : {Γ : Ctx} → WFF σ Γ → Prop
  | _, .atom ρ => Rel.Within R ρ
  | _, .eq s t => Term.Within R s ∧ Term.Within R t
  | _, .top => True
  | _, .bot => True
  | _, .and φ ψ => WFF.Within R φ ∧ WFF.Within R ψ
  | _, .or φ ψ => WFF.Within R φ ∧ WFF.Within R ψ
  | _, .imp φ ψ => WFF.Within R φ ∧ WFF.Within R ψ
  | _, .all T _ φ => T.Supp (Avoid R) (fun _ => True) 0 ∧ WFF.Within R φ
  | _, .ex T _ φ => T.Supp (Avoid R) (fun _ => True) 0 ∧ WFF.Within R φ
  | _, .nu m _ φ => ¬ R m ∧ WFF.Within R φ
  | _, .goto t _ φ => ¬ R t ∧ WFF.Within R φ
  | _, .opn y _ φ => y.Supp (Avoid R) (fun r => Avoid R r.pos) ∧ WFF.Within R φ

/-- Relations rebuilt over the smaller view. -/
def Rel.shrink {R : Pos → Prop} {V V' : View} (h : V.Shrink R V') :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.Within R ρ → Rel σ V' n
  | _, .R r, _ => .R r
  | _, .eval ρ t, hw =>
      have hw' : Rel.Within R ρ ∧ Term.Within R t := by simp only [Rel.Within] at hw; exact hw
      .eval (Rel.shrink h ρ hw'.1) (Term.shrink hB h5 h t hw'.2)

/-- ⭐**A formula avoiding the region, rebuilt over the smaller context.** -/
def WFF.shrink {R : Pos → Prop} : {Γ Γ' : Ctx} → Γ.Shrink R Γ' → (φ : WFF σ Γ) →
    WFF.Within R φ → WFF σ Γ'
  | _, _, h, .atom ρ, hw => .atom (Rel.shrink hB h5 h.view ρ hw)
  | _, _, h, .eq s t, hw => .eq (Term.shrink hB h5 h.view s hw.1) (Term.shrink hB h5 h.view t hw.2)
  | _, _, _, .top, _ => .top
  | _, _, _, .bot, _ => .bot
  | _, _, h, .and φ ψ, hw => .and (WFF.shrink h φ hw.1) (WFF.shrink h ψ hw.2)
  | _, _, h, .or φ ψ, hw => .or (WFF.shrink h φ hw.1) (WFF.shrink h ψ hw.2)
  | _, _, h, .imp φ ψ, hw => .imp (WFF.shrink h φ hw.1) (WFF.shrink h ψ hw.2)
  | Γ, Γ', h, .all T hT φ, hw =>
      have hT' : Γ'.toView.WfTy T := by
        have hR : ¬ R Γ.focus := (h.view.tree.has' (h.view.focus ▸ Γ'.here)).2
        change Γ'.tree.WfTy Γ'.focus T
        rw [h.view.focus]
        exact hT.shrink' hB h5 h.view.tree.pos Γ.good Γ.here hR hw.1
      .all T hT' (WFF.shrink (h.bind T hT hT') φ hw.2)
  | Γ, Γ', h, .ex T hT φ, hw =>
      have hT' : Γ'.toView.WfTy T := by
        have hR : ¬ R Γ.focus := (h.view.tree.has' (h.view.focus ▸ Γ'.here)).2
        change Γ'.tree.WfTy Γ'.focus T
        rw [h.view.focus]
        exact hT.shrink' hB h5 h.view.tree.pos Γ.good Γ.here hR hw.1
      .ex T hT' (WFF.shrink (h.bind T hT hT') φ hw.2)
  | _, _, h, .nu m hm φ, hw =>
      have hm' := (h.view.tree.pos.has m).mpr ⟨hm, hw.1⟩
      .nu m hm' (WFF.shrink (h.nu m hm hm') φ hw.2)
  | _, _, h, .goto t ha φ, hw =>
      have ha' : _ := h.view.focus ▸ h.view.tree.pos.arrow hB h5 ha hw.1
      .goto t ha' (WFF.shrink (h.goto t ha ha') φ hw.2)
  | _, _, h, .opn y hy φ, hw =>
      have hy' : ∃ X, _ := hy.elim fun X hX => ⟨X, h.view.tree.wit hB h5 hX hw.1⟩
      .opn y hy' (WFF.shrink (h.openW (Addr.Supp.pos (fun _ h => h) hw.1 rfl) hy hy') φ hw.2)

/-! ## Shrinking undone by weakening -/

theorem upd_fix {ρ : Pos → Pos} (hρ : ∀ q, ρ q = q) {a b : Pos} (e : b = a) :
    ∀ q, upd ρ a b q = q := by
  intro q
  unfold upd
  split
  · subst_vars; rfl
  · exact hρ q

mutual
  /-- Weakening a shrunk application gives it back. -/
  theorem Func.move_shrink {R : Pos → Prop} : {V V' : View} → (h : V.Shrink R V') → {n : ℕ} →
      (f : Func σ V n) → (hw : Func.Within R f) → {W : View} → {ρ : Pos → Pos} →
      (∀ q, ρ q = q) → (hm : V'.Moves ρ W (fun r => r.name)) → W = V →
      HEq (Func.move hm (Func.shrink hB h5 h f hw)) f
    | _, _, _, _, .F _, _, W, _, _, _, eW => by subst W; rfl
    | _, _, h, _, .eval f t, hw, W, ρ, hρ, hm, eW =>
        have h1 := Func.move_shrink h f hw.1 hρ hm eW
        have h2 := Term.move_shrink h t hw.2 hρ hm eW
        by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          rw [Func.shrink, Func.move, eq_of_heq h1, eq_of_heq h2]

  /-- ⭐**Weakening a shrunk term gives it back.** -/
  theorem Term.move_shrink {R : Pos → Prop} : {V V' : View} → (h : V.Shrink R V') → {T : Ty} →
      (t : Term σ V T) → (hw : Term.Within R t) → {W : View} → {ρ : Pos → Pos} →
      (∀ q, ρ q = q) → (hm : V'.Moves ρ W (fun r => r.name)) → W = V →
      HEq (Term.move hm (Term.shrink hB h5 h t hw)) t
    | _, _, h, _, .var v hv, hw, W, ρ, hρ, hm, eW => by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [Term.shrink, Term.move]
        exact heq_of_eq (Term.var_congr (Addr.move_id v) _ _)
    | _, _, h, _, .func f, hw, W, ρ, hρ, hm, eW =>
        have h1 := Func.move_shrink h f hw hρ hm eW
        by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          rw [Term.shrink, Term.move, eq_of_heq h1]
    | _, _, _, _, .unit, _, W, _, _, _, eW => by subst W; rfl
    | _, _, h, _, .pair t s, hw, W, ρ, hρ, hm, eW =>
        have h1 := Term.move_shrink h t hw.1 hρ hm eW
        have h2 := Term.move_shrink h s hw.2 hρ hm eW
        by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          rw [Term.shrink, Term.move]
          exact Term.pair_heq (Ty.move_id _) (Ty.move_id _) h1 h2
    | V, V', h, _, .nutm (B := B) t, hw, W, ρ, hρ, hm, eW =>
        have ih := Term.move_shrink h.child t hw (upd_fix hρ (by subst W; exact h.c.symm)) hm.child
          (congrArg View.child eW)
        by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          have e : upd (fun q => q) V'.c V.c = fun q => q := by rw [h.c]; exact upd_id_self _
          rw [Term.shrink]
          refine (Term.move_heq hm (by rw [h.c]) (Term.cast_heq _ _)).trans ?_
          rw [Term.move]
          exact (Term.cast_heq _ _).trans (Term.nutm_heq (by rw [e, Ty.move_id]) ih)
    | V, V', h, _, .atm t ha u, hw, W, ρ, hρ, hm, eW =>
        have ht' : V'.tree.Has t := (h.tree.pos.has t).mpr ⟨ha.has.2, hw.1⟩
        have ht'' : W.tree.Has (ρ t) := by subst W; rw [hρ t]; exact ha.has.2
        have ih := Term.move_shrink (h.at rfl ha.has.2 ht') u hw.2 hρ (hm.at t ht' ht'')
          (by subst W; exact View.at_congr (hρ t) _ _)
        by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          rw [Term.shrink, Term.move]
          exact Term.atm_heq rfl (Ty.move_id _) _ _ ih
    | V, V', h, _, .diatm (A := A) x hx hA u, hw, W, ρ, hρ, hm, eW =>
        have hx' : ∃ X, V'.Ty x (.dia X) := hx.elim fun X hX => ⟨X, h.ty hB h5 hX hw.1⟩
        have hcR : ¬ R V.c := h.tree.pos.not_child (h.tree.has' (h.focus ▸ V'.here)).2
          (V.not_has_bd _)
        have hm0 : (V.diaBody x hx).Shrink R (V'.diaBody x hx') :=
          (h.child.at h.c V.child_has_c V'.child_has_c).openW (y := V.contC x)
            (by simp only [View.contC, h.c]) hcR _ _
        have hx'' : ∃ X, W.Ty (x.move ρ (fun r => r.name)) (.dia X) :=
          hx'.elim fun _ hX => ⟨_, hm.ty hX⟩
        have hm1 : (V'.diaBody x hx').Moves (upd ρ V'.c W.c)
            (W.diaBody (x.move ρ (fun r => r.name)) hx'') (fun r => r.name) :=
          (hm.child.at' V'.c V'.child_has_c (upd_self _ _ _) W.child_has_c).openW' _ _
            (hx'.elim fun _ hX => hm.contC_move hX) _
        have ih := Term.move_shrink hm0 u hw.2.2 (upd_fix hρ (by subst W; exact h.c.symm)) hm1
          (by
            subst W
            obtain rfl : ρ = fun q => q := funext hρ
            exact View.diaBody_congr (Addr.move_id x) _ _)
        by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          have e : upd (fun q => q) V'.c V.c = fun q => q := by rw [h.c]; exact upd_id_self _
          rw [Term.shrink]
          refine (Term.move_heq hm (by rw [h.c]) (Term.cast_heq _ _)).trans ?_
          rw [Term.move]
          exact (Term.cast_heq _ _).trans
            (Term.diatm_heq (Addr.move_id x) (by rw [e, Ty.move_id]) _ _ _ _ ih)
end

theorem WFF.all_heq' {Γ Γ' : Ctx} (e : Γ = Γ') {T T' : Ty} (eT : T = T')
    (hT : Γ.toView.WfTy T) (hT' : Γ'.toView.WfTy T') {φ : WFF σ (Γ.bind T hT)}
    {φ' : WFF σ (Γ'.bind T' hT')} (h : HEq φ φ') : HEq (WFF.all T hT φ) (WFF.all T' hT' φ') := by
  subst e eT
  cases h
  rfl

theorem WFF.ex_heq' {Γ Γ' : Ctx} (e : Γ = Γ') {T T' : Ty} (eT : T = T')
    (hT : Γ.toView.WfTy T) (hT' : Γ'.toView.WfTy T') {φ : WFF σ (Γ.bind T hT)}
    {φ' : WFF σ (Γ'.bind T' hT')} (h : HEq φ φ') : HEq (WFF.ex T hT φ) (WFF.ex T' hT' φ') := by
  subst e eT
  cases h
  rfl

/-- Weakening a shrunk relation application gives it back. -/
theorem Rel.move_shrink {R : Pos → Prop} {V V' : View} (h : V.Shrink R V') :
    {n : ℕ} → (r : Rel σ V n) → (hw : Rel.Within R r) → {W : View} → {ρ : Pos → Pos} →
    (∀ q, ρ q = q) → (hm : V'.Moves ρ W (fun r => r.name)) → W = V →
    HEq (Rel.move hm (Rel.shrink hB h5 h r hw)) r
  | _, .R _, _, W, _, _, _, eW => by subst W; rfl
  | _, .eval r t, hw, W, ρ, hρ, hm, eW =>
      have hw' : Rel.Within R r ∧ Term.Within R t := by simp only [Rel.Within] at hw; exact hw
      have h1 := Rel.move_shrink h r hw'.1 hρ hm eW
      have h2 := Term.move_shrink hB h5 h t hw'.2 hρ hm eW
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [Rel.shrink, Rel.move, eq_of_heq h1, eq_of_heq h2]

/-- ⭐**Weakening a shrunk formula gives it back.** -/
theorem WFF.move_shrink {R : Pos → Prop} : {Γ Γ' : Ctx} → (h : Γ.Shrink R Γ') →
    (φ : WFF σ Γ) → (hw : WFF.Within R φ) → {W : Ctx} → {ρ : Pos → Pos} →
    (∀ q, ρ q = q) → (hm : Γ'.Moves ρ W (fun r => r.name)) → W = Γ →
    HEq (WFF.move hm (WFF.shrink hB h5 h φ hw)) φ
  | _, _, h, .atom r, hw, W, ρ, hρ, hm, eW =>
      have h1 := Rel.move_shrink hB h5 h.view r hw hρ hm.view (congrArg Ctx.toView eW)
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move, eq_of_heq h1]
  | _, _, h, .eq s t, hw, W, ρ, hρ, hm, eW =>
      have h1 := Term.move_shrink hB h5 h.view s hw.1 hρ hm.view (congrArg Ctx.toView eW)
      have h2 := Term.move_shrink hB h5 h.view t hw.2 hρ hm.view (congrArg Ctx.toView eW)
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move, eq_of_heq h1, eq_of_heq h2]
  | _, _, _, .top, _, W, _, _, _, eW => by subst W; rfl
  | _, _, _, .bot, _, W, _, _, _, eW => by subst W; rfl
  | _, _, h, .and φ ψ, hw, W, ρ, hρ, hm, eW =>
      have h1 := WFF.move_shrink h φ hw.1 hρ hm eW
      have h2 := WFF.move_shrink h ψ hw.2 hρ hm eW
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move, eq_of_heq h1, eq_of_heq h2]
  | _, _, h, .or φ ψ, hw, W, ρ, hρ, hm, eW =>
      have h1 := WFF.move_shrink h φ hw.1 hρ hm eW
      have h2 := WFF.move_shrink h ψ hw.2 hρ hm eW
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move, eq_of_heq h1, eq_of_heq h2]
  | _, _, h, .imp φ ψ, hw, W, ρ, hρ, hm, eW =>
      have h1 := WFF.move_shrink h φ hw.1 hρ hm eW
      have h2 := WFF.move_shrink h ψ hw.2 hρ hm eW
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move, eq_of_heq h1, eq_of_heq h2]
  | Γ, Γ', h, .all T hT φ, hw, W, ρ, hρ, hm, eW =>
      have hT' : Γ'.toView.WfTy T := by
        have hR : ¬ R Γ.focus := (h.view.tree.has' (h.view.focus ▸ Γ'.here)).2
        change Γ'.tree.WfTy Γ'.focus T
        rw [h.view.focus]
        exact hT.shrink' hB h5 h.view.tree.pos Γ.good Γ.here hR hw.1
      have hT'' : W.toView.WfTy (T.move ρ (fun r => r.name)) := by
        have := hT'.move hm.view.tree Γ'.good W.good Γ'.here
        rw [← hm.view.focus] at this
        exact this
      have ih := WFF.move_shrink (h.bind T hT hT') φ hw.2 hρ (hm.bind T hT' hT'')
        (by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          exact Ctx.bind_congr (Ty.move_id T) _ _)
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move]
        exact WFF.all_heq' rfl (Ty.move_id T) _ _ ih
  | Γ, Γ', h, .ex T hT φ, hw, W, ρ, hρ, hm, eW =>
      have hT' : Γ'.toView.WfTy T := by
        have hR : ¬ R Γ.focus := (h.view.tree.has' (h.view.focus ▸ Γ'.here)).2
        change Γ'.tree.WfTy Γ'.focus T
        rw [h.view.focus]
        exact hT.shrink' hB h5 h.view.tree.pos Γ.good Γ.here hR hw.1
      have hT'' : W.toView.WfTy (T.move ρ (fun r => r.name)) := by
        have := hT'.move hm.view.tree Γ'.good W.good Γ'.here
        rw [← hm.view.focus] at this
        exact this
      have ih := WFF.move_shrink (h.bind T hT hT') φ hw.2 hρ (hm.bind T hT' hT'')
        (by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          exact Ctx.bind_congr (Ty.move_id T) _ _)
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move]
        exact WFF.ex_heq' rfl (Ty.move_id T) _ _ ih
  | Γ, Γ', h, .nu m hm φ, hw, W, ρ, hρ, hmv, eW =>
      have hm' : Γ'.tree.Has m := (h.view.tree.pos.has m).mpr ⟨hm, hw.1⟩
      have ih := WFF.move_shrink (h.nu m hm hm') φ hw.2
        (upd_fix hρ (by subst W; rw [hρ m]; simp only [Ctx.newAt, View.newAt, h.view.bd]))
        (hmv.nu m hm')
        (by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          rfl)
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move]
        exact heq_of_eq (congrArg (WFF.nu m hm) (eq_of_heq ih))
  | Γ, Γ', h, .goto t ha φ, hw, W, ρ, hρ, hmv, eW =>
      have ha' : Γ'.tree.Arrow Γ'.focus t :=
        h.view.focus ▸ h.view.tree.pos.arrow hB h5 ha hw.1
      have ha'' : W.tree.Arrow W.focus (ρ t) := hmv.view.focus ▸ hmv.view.tree.arrow ha'
      have ih := WFF.move_shrink (h.goto t ha ha') φ hw.2 hρ (hmv.goto t ha' ha'')
        (by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          rfl)
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move]
        exact heq_of_eq (congrArg (WFF.goto t ha) (eq_of_heq ih))
  | Γ, Γ', h, .opn y hy φ, hw, W, ρ, hρ, hmv, eW =>
      have hy' : ∃ X, Γ'.tree.Wit y X := hy.elim fun X hX => ⟨X, h.view.tree.wit hB h5 hX hw.1⟩
      have hy'' : ∃ X, W.tree.Wit (y.move ρ (fun r => r.name)) X :=
        hy'.elim fun _ hX => ⟨_, hmv.view.tree.wit hX⟩
      have ih := WFF.move_shrink (h.openW (Addr.Supp.pos (fun _ h => h) hw.1 rfl) hy hy') φ
        hw.2 hρ (hmv.openW y hy' hy'')
        (by
          subst W
          obtain rfl : ρ = fun q => q := funext hρ
          exact Ctx.openW_congr' rfl (Addr.move_id y) _ _)
      by
        subst W
        obtain rfl : ρ = fun q => q := funext hρ
        rw [WFF.shrink, WFF.move]
        exact WFF.opn_heq rfl (Addr.move_id y) _ _ ih

/-- Non-vacuity: removing the branch `[1]` from a two-branch tree (the region is not forced
    empty). -/
example : Tree.Shrink (fun p => [1] <:+ p)
    [([1], Layer.new false), ([0], Layer.new false), ([], Layer.new false)]
    [([0], Layer.new false), ([], Layer.new false)] where
  keep p hp := by
    have h1 : p ≠ [1] := fun e => hp (e ▸ List.suffix_refl _)
    simp only [Tree.at, if_neg h1]
  drop p hp := by
    have h0 : p ≠ [0] := by rintro rfl; exact absurd hp (by decide)
    have h2 : p ≠ [] := by rintro rfl; exact absurd hp (by decide)
    simp only [Tree.at, if_neg h0, if_neg h2]
  up b p hp := hp.trans (List.suffix_cons _ _)
  rooted p hp := ⟨[1], ⟨_, rfl⟩, List.suffix_refl _, hp⟩

end V14
