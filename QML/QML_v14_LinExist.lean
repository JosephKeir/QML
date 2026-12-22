import QML.QML_v14_LinUnpack

/-!
# QML v14 — linear trees: a packing of the sequent exists (Stage B)

A sequent over a linear tree has a packing at its root (`docs/v14-plan.md` §7.2p, Stage B): the
root's packed context is the tree's root layer alone, and going up the path each place's packing
is built in stages — its entries in the tree's order (`∀`), then its openings in the tree's order
(`□⁰`), then the body, whose leaves are the place's hypotheses and whose box for the child is the
child's packing.  Three restrictions on the tree make the stages reach the tree's layers:

* `Tree.SlotsAtRoot`: bound slots only at the root (a child's packed layer starts empty);
* `Tree.Incr`: branch numbers increase along the path (a box is `□` with the next branch set to
  the child's number);
* `Tree.OpenOrd`: a place's openings come in dependency order (each is a possible content once
  the ones before it are opened).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The restrictions -/

/-- ⭐**Bound slots only at the root.** -/
def Tree.SlotsAtRoot (L : Tree) : Prop := ∀ e ∈ L, e.1 ≠ [] → e.2.slots = []

/-- ⭐**Branch numbers increase along the path.** -/
def Tree.Incr (L : Tree) : Prop := ∀ c q, L.Has (c :: q) → ∀ d ∈ q, d < c

/-- A layer with only its first `k` openings. -/
def Layer.takeO (k : ℕ) (ℓ : Layer) : Layer := { ℓ with opened := ℓ.opened.take k }

/-- ⭐**Openings in dependency order**: each opening of a place off the root is a possible
    content of the tree with only the openings before it at the place. -/
def Tree.OpenOrd (L : Tree) : Prop :=
  ∀ q ℓ, q ≠ [] → L.at q = some ℓ → ∀ k (hk : k < ℓ.opened.length),
    ∃ X, (L.modify (Layer.takeO k) q).Wit ℓ.opened[k] X

/-! ## Small facts -/

theorem Tree.mem_of_at : ∀ {L : Tree} {p : Pos} {ℓ : Layer}, L.at p = some ℓ → (p, ℓ) ∈ L
  | [], _, _, h => by cases h
  | (q, ℓ') :: L, p, ℓ, h => by
      simp only [Tree.at] at h
      split_ifs at h with e
      · cases h; subst e; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Tree.mem_of_at h)

theorem Tree.entry_modify_same {L : Tree} {f : Layer → Layer}
    (hf : ∀ ℓ, (f ℓ).entries = ℓ.entries ∧ (f ℓ).slots = ℓ.slots) (q : Pos) (r : Root) :
    (L.modify f q).entry r = L.entry r := by
  obtain ⟨p, n⟩ := r
  cases n <;> simp only [Tree.entry] <;> rw [Tree.at_modify] <;> split_ifs with e <;>
    first | rfl | (subst e; cases L.at p <;> simp [hf])

theorem forall₂_of_exists {α β : Type*} {R : α → β → Prop} :
    ∀ {l : List β}, (∀ b ∈ l, ∃ a, R a b) → ∃ l' : List α, List.Forall₂ R l' l
  | [], _ => ⟨[], .nil⟩
  | b :: l, h => by
      obtain ⟨a, ha⟩ := h b List.mem_cons_self
      obtain ⟨l', hl'⟩ := forall₂_of_exists fun c hc => h c (List.mem_cons_of_mem _ hc)
      exact ⟨a :: l', .cons ha hl'⟩

theorem Tree.exists_len_bound : ∀ L : Tree, ∃ n, ∀ r, L.Has r → r.length ≤ n
  | [] => ⟨0, fun _ ⟨_, h⟩ => by cases h⟩
  | (q, ℓ) :: L => by
      obtain ⟨n, hn⟩ := Tree.exists_len_bound L
      refine ⟨max q.length n, fun r ⟨ℓ', h⟩ => ?_⟩
      simp only [Tree.at] at h
      split_ifs at h with e
      · subst e; exact Nat.le_max_left _ _
      · exact (hn r ⟨ℓ', h⟩).trans (Nat.le_max_right _ _)

/-! ## The stages -/

section Exist

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

variable {C : Ctx} {Δ Θ : List (Hyp σ)}

/-- What a place's packing needs of its children: a packing from the start of each child's
    stages. -/
def ChildOK (C : Ctx) (Δ Θ : List (Hyp σ)) (q : Pos) : Prop :=
  ∀ c, C.tree.Has (c :: q) → ∀ P' : Ctx, PathOK C P' → P'.focus = c :: q →
    P'.tree.at P'.focus = some (Layer.new false) → ∃ ψ, Packs C Δ Θ P' ψ

omit hB h5 in
/-- A packed context is good for a child's branch number. -/
theorem PathOK.good_kid {P : Ctx} (hP : PathOK C P) (hI : C.tree.Incr) {c : ℕ}
    (hc : C.tree.Has (c :: P.focus)) : P.tree.Good c :=
  { P.good with boxes := fun p hp d hd => hI c P.focus hc d ((hP.top p hp).subset hd) }

/-- ⭐**What the packing's construction needs of a sequent**: hypotheses in its tree, stacked
    roots and strips, and the three restrictions. -/
structure ExOK (C : Ctx) (Δ Θ : List (Hyp σ)) : Prop where
  roots : C.tree.StkRoots
  inΔ : HypsIn Δ C
  inΘ : HypsIn Θ C
  stkΔ : ∀ x ∈ Δ, x.strip.2.Stk
  stkΘ : ∀ x ∈ Θ, x.strip.2.Stk
  incr : C.tree.Incr
  ord : C.tree.OpenOrd
  slots : C.tree.SlotsAtRoot

/-- ⭐**The body exists** once the place's layer is the tree's. -/
theorem Packs.exists_body (E : ExOK C Δ Θ) {P : Ctx} (hP : PathOK C P)
    (hl : P.tree.at P.focus = C.tree.at P.focus) (ih : ChildOK C Δ Θ P.focus) :
    ∃ ψ, Packs C Δ Θ P ψ := by
  have leaves : ∀ {E' : List (Hyp σ)}, HypsIn E' C → (∀ x ∈ E', x.strip.2.Stk) →
      ∃ ls, List.Forall₂ (Emb C P) ls (Hyps.at E' P.focus) := fun hE hsE =>
    forall₂_of_exists fun x hx => by
      obtain ⟨z, hz, rfl, hf⟩ := Hyps.mem_at_inv hx
      exact Emb.exists_of_stk hB h5 hP hl E.roots (WFF.strip_in z.2 (hE z hz)) hf (hsE z hz)
  obtain ⟨ls, hls⟩ := leaves E.inΔ E.stkΔ
  obtain ⟨rs, hrs⟩ := leaves E.inΘ E.stkΘ
  have boxes : ∀ cs : List ℕ, (∀ c ∈ cs, C.tree.Has (c :: P.focus)) →
      ∃ bs, Boxes C Δ Θ P cs bs := by
    intro cs
    induction cs with
    | nil => exact fun _ => ⟨[], .nil⟩
    | cons c cs ihc =>
        intro hcs
        have hc := hcs c List.mem_cons_self
        have hb := hP.good_kid E.incr hc
        obtain ⟨ψ, hψ⟩ := ih c hc _ (hP.boxCtx hl c hb) rfl (by
          change (P.tree.add (c :: P.focus) false).at (c :: P.focus) = _
          rw [Tree.at_add, if_pos rfl])
        obtain ⟨bs, hbs⟩ := ihc fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
        exact ⟨_, .cons hb hψ hbs⟩
  obtain ⟨bs, hbs⟩ := boxes _ fun c hc => Tree.mem_kids.mp hc
  exact ⟨_, .body hl hls hrs hbs⟩

omit hB h5 in
theorem Layer.takeO_length (ℓ : Layer) : ℓ.takeO ℓ.opened.length = ℓ := by
  cases ℓ; simp [Layer.takeO]

omit hB h5 in
/-- ⭐**The tree with a place's openings cut to the first `k`, cut down to the path**, is a
    packed context's at that stage. -/
theorem PathOK.shrinkO {P : Ctx} (hP : PathOK C P) {ℓC : Layer}
    (e2 : C.tree.at P.focus = some ℓC) {k : ℕ} (e1 : P.tree.at P.focus = some (ℓC.takeO k)) :
    Tree.Shrink (OffPath C P.focus) (C.tree.modify (Layer.takeO k) P.focus) P.tree where
  keep p hp := by
    rw [Tree.at_modify]
    by_cases e : p = P.focus
    · subst e; rw [if_pos rfl, e2, e1]; rfl
    · rw [if_neg e]
      by_cases hPp : P.tree.Has p
      · exact hP.agree p hPp e
      · have hC : ¬ C.tree.Has p := fun hC =>
          hp ⟨p, hC, fun hs => hPp (hP.has_iff.mpr hs), List.suffix_refl _⟩
        rw [Option.eq_none_iff_forall_ne_some.mpr fun ℓ e => hPp ⟨ℓ, e⟩,
          Option.eq_none_iff_forall_ne_some.mpr fun ℓ e => hC ⟨ℓ, e⟩]
  drop p hp := Option.eq_none_iff_forall_ne_some.mpr fun ℓ e =>
    not_offPath (hP.top p ⟨ℓ, e⟩) hp
  up := (offPath_region C P.focus).up
  rooted p hp := ((offPath_region C P.focus).rooted p hp).imp fun _ ⟨h1, h2, h3⟩ =>
    ⟨Tree.has_modify_iff.mpr h1, h2, h3⟩

/-- ⭐**The next opening is a possible content of the packed context**, from the dependency
    order. -/
theorem PathOK.wit_open (E : ExOK C Δ Θ) {P : Ctx} (hP : PathOK C P) (h0 : P.focus ≠ [])
    {ℓC : Layer} (e2 : C.tree.at P.focus = some ℓC) {k : ℕ} (hk : k < ℓC.opened.length)
    (e1 : P.tree.at P.focus = some (ℓC.takeO k)) : ∃ X, P.tree.Wit ℓC.opened[k] X := by
  obtain ⟨X, hX⟩ := E.ord _ ℓC h0 e2 k hk
  have hS' : (C.tree.modify (Layer.takeO k) P.focus).StkRoots := fun r T hr =>
    E.roots r T (by rwa [Tree.entry_modify_same (f := Layer.takeO k) (fun _ => ⟨rfl, rfl⟩)] at hr)
  have hpos : ℓC.opened[k].pos = P.focus :=
    (C.good.opened _ ℓC e2 _ (List.getElem_mem hk)).1
  have hs := Addr.chain_wit hB h5 hS' hX
  rw [hpos] at hs
  exact ⟨X, (hP.shrinkO e2 e1).wit hB h5 hX
    (Addr.Supp.avoid (offPath_region C P.focus) (not_offPath (List.suffix_refl _)) hs)⟩

/-- ⭐**The openings' stages**: from the first `k` of the place's openings on. -/
theorem Packs.exists_opn (E : ExOK C Δ Θ) {ℓC : Layer} :
    ∀ (m k : ℕ) {P : Ctx}, PathOK C P → P.focus ≠ [] → C.tree.at P.focus = some ℓC →
      ℓC.opened.length = k + m → P.tree.at P.focus = some (ℓC.takeO k) →
      ChildOK C Δ Θ P.focus → ∃ ψ, Packs C Δ Θ P ψ
  | 0, k, P, hP, _, e2, hm, e1, ih => by
      rw [show k = ℓC.opened.length by omega, Layer.takeO_length] at e1
      exact Packs.exists_body hB h5 E hP (e1.trans e2.symm) ih
  | m + 1, k, P, hP, h0, e2, hm, e1, ih => by
      have hk : k < ℓC.opened.length := by omega
      have hy := hP.wit_open hB h5 E h0 e2 hk e1
      have hpos : ℓC.opened[k].pos = P.focus :=
        (C.good.opened _ ℓC e2 _ (List.getElem_mem hk)).1
      have hP' := hP.openW hy hpos
      have e1' : (P.openW _ hy).tree.at (P.openW _ hy).focus = some (ℓC.takeO (k + 1)) := by
        change (P.tree.modify (Layer.openF _) _).at P.focus = _
        rw [hpos, Tree.at_modify, if_pos rfl, e1, Option.map_some]
        simp only [Layer.takeO, Layer.openF, List.take_add_one, List.getElem?_eq_getElem hk,
          Option.toList_some]
      obtain ⟨ψ, hψ⟩ := Packs.exists_opn E m (k + 1) hP' h0 e2 (by omega) e1' ih
      exact ⟨_, .opn hpos hψ⟩

/-- A layer with only its first `j` entries and no openings. -/
def Layer.takeE (j : ℕ) (ℓ : Layer) : Layer :=
  { ℓ with entries := ℓ.entries.take j, opened := [] }

/-- ⭐**The entries' stages**: from the first `j` of the place's entries on. -/
theorem Packs.exists_ent (E : ExOK C Δ Θ) {ℓC : Layer} :
    ∀ (m j : ℕ) {P : Ctx}, PathOK C P → P.focus ≠ [] → C.tree.at P.focus = some ℓC →
      ℓC.entries.length = j + m → P.tree.at P.focus = some (ℓC.takeE j) →
      ChildOK C Δ Θ P.focus → ∃ ψ, Packs C Δ Θ P ψ
  | 0, j, P, hP, h0, e2, hm, e1, ih => by
      rw [show j = ℓC.entries.length by omega] at e1
      refine Packs.exists_opn hB h5 E ℓC.opened.length 0 hP h0 e2 (by omega) ?_ ih
      rw [e1]
      cases ℓC
      simp [Layer.takeE, Layer.takeO]
  | m + 1, j, P, hP, h0, e2, hm, e1, ih => by
      have hj : j < ℓC.entries.length := by omega
      have hT : ℓC.entries[j].Stk := E.roots ⟨P.focus, .free j⟩ _ (by
        simp only [Tree.entry, e2, Option.bind_some, List.getElem?_eq_getElem hj])
      have hw : P.toView.WfTy ℓC.entries[j] := hT.wfTy P.here
      have hP' := hP.addEntry _ hw
      have e1' : (P.addEntry _ hw).tree.at (P.addEntry _ hw).focus =
          some (ℓC.takeE (j + 1)) := by
        change (P.tree.modify (Layer.addE _) P.focus).at P.focus = _
        rw [Tree.at_modify, if_pos rfl, e1, Option.map_some]
        simp only [Layer.takeE, Layer.addE, List.take_add_one, List.getElem?_eq_getElem hj,
          Option.toList_some]
      obtain ⟨ψ, hψ⟩ := Packs.exists_ent E m (j + 1) hP' h0 e2 (by omega) e1' ih
      obtain ⟨χ, rfl⟩ := WFF.abstract ψ
      exact ⟨_, .ent hψ⟩

/-- ⭐⭐**Every child has a packing from the start of its stages**, by the height left above the
    place. -/
theorem ChildOK.of_height (E : ExOK C Δ Θ) : ∀ (n : ℕ) (q : Pos),
    (∀ r, C.tree.Has r → r.length ≤ n + q.length) → ChildOK C Δ Θ q
  | 0, q, hn, c, hc, _, _, _, _ => by
      have := hn _ hc
      simp only [List.length_cons] at this
      omega
  | n + 1, q, hn, c, hc, P', hP', hf, e1 => by
      obtain ⟨ℓC, e2⟩ := hc
      have hsl : ℓC.slots = [] := E.slots _ (Tree.mem_of_at e2) (List.cons_ne_nil _ _)
      obtain ⟨ℓ', e', hfr⟩ := C.thawed _ ⟨ℓC, e2⟩
      rw [e2] at e'
      obtain rfl := Option.some.inj e'
      have ih := ChildOK.of_height E n (c :: q) (fun r hr => by
        have := hn r hr
        simp only [List.length_cons]
        omega)
      rw [← hf] at e2 ih
      refine Packs.exists_ent hB h5 E ℓC.entries.length 0 hP'
        (by rw [hf]; exact List.cons_ne_nil _ _) e2 (by omega) ?_ ih
      rw [e1]
      cases ℓC
      simp_all [Layer.takeE, Layer.new]

/-- ⭐**The tree's root part**: its entries at the root position. -/
def Tree.rootPart (L : Tree) : Tree := L.filter fun e => e.1 = []

omit hB h5 in
theorem Tree.at_rootPart : ∀ (L : Tree) (p : Pos),
    L.rootPart.at p = if p = [] then L.at p else none
  | [], p => by split_ifs <;> rfl
  | (q, ℓ) :: L, p => by
      have ih := Tree.at_rootPart L p
      unfold Tree.rootPart at ih ⊢
      by_cases hq : q = []
      · subst hq
        rw [List.filter_cons_of_pos (by simp)]
        simp only [Tree.at]
        split_ifs with e <;> simp_all
      · rw [List.filter_cons_of_neg (by simpa using hq), ih]
        simp only [Tree.at]
        split_ifs with e e' <;> first | rfl | (subst e; exact absurd e'.symm hq)

omit hB h5 in
theorem Tree.nextSlot_rootPart : ∀ {L : Tree}, L.SlotsAtRoot →
    Tree.nextSlot (Tree.rootPart L) = L.nextSlot
  | [], _ => rfl
  | (q, ℓ) :: L, h => by
      have ih := Tree.nextSlot_rootPart (L := L) fun e he => h e (List.mem_cons_of_mem _ he)
      unfold Tree.rootPart at ih ⊢
      by_cases hq : q = []
      · subst hq
        rw [List.filter_cons_of_pos (by simp)]
        simp only [Tree.nextSlot]
        rw [ih]
      · rw [List.filter_cons_of_neg (by simpa using hq), ih]
        simp only [Tree.nextSlot]
        rw [h _ List.mem_cons_self hq]
        rfl

/-- ⭐**The tree cut down to its root.** -/
theorem Tree.shrink_rootPart (C : Ctx) :
    Tree.Shrink (OffPath C []) C.tree C.tree.rootPart where
  keep p hp := by
    rw [Tree.at_rootPart]
    split_ifs with e
    · rfl
    · exact (Option.eq_none_iff_forall_ne_some.mpr fun ℓ h' =>
        hp ⟨p, ⟨ℓ, h'⟩, fun hs => e (List.suffix_nil.mp hs), List.suffix_refl _⟩).symm
  drop p hp := by
    rw [Tree.at_rootPart]
    split_ifs with e
    · subst e; exact absurd hp (not_offPath (List.suffix_refl _))
    · rfl
  up := (offPath_region C []).up
  rooted := (offPath_region C []).rooted

/-- The root part is good. -/
theorem Tree.good_rootPart (E : ExOK C Δ Θ) : C.tree.rootPart.Good C.bd :=
  Tree.Good.shrink hB h5 C.good (Tree.shrink_rootPart hB h5 C)
    (not_offPath (List.suffix_refl _)) (fun r T _ hr => (E.roots r T hr).supp _ _ 0)
    (fun p ℓ hp hℓ y hy => by
      obtain ⟨e, X, hX⟩ := C.good.opened p ℓ hℓ y hy
      have hs := Addr.chain_wit hB h5 E.roots hX
      rw [e] at hs
      exact Addr.Supp.avoid (offPath_region C []) hp hs)

omit hB h5 in
theorem Tree.rootPart_has {L : Tree} {p : Pos} (h : L.rootPart.Has p) :
    p = [] := by
  obtain ⟨ℓ, h⟩ := h
  rw [Tree.at_rootPart] at h
  split_ifs at h with e
  · exact e

/-- ⭐**The root's packed context**: the tree's root layer alone, focused there. -/
def Ctx.rootCtx (C : Ctx) (hg : C.tree.rootPart.Good C.bd) : Ctx where
  tree := C.tree.rootPart
  bd := C.bd
  focus := []
  good := hg
  here := by
    obtain ⟨ℓ, h⟩ := C.good.root
    exact ⟨ℓ, by rw [Tree.at_rootPart, if_pos rfl]; exact h⟩
  thawed := fun p hp => by
    obtain rfl := Tree.rootPart_has hp
    obtain ⟨ℓ, h, hf⟩ := C.thawed [] C.good.root
    exact ⟨ℓ, by rw [Tree.at_rootPart, if_pos rfl]; exact h, hf⟩

omit hB h5 in
theorem Ctx.rootCtx_at (C : Ctx) (hg : C.tree.rootPart.Good C.bd) :
    (C.rootCtx hg).tree.at [] = C.tree.at [] := by
  change C.tree.rootPart.at [] = _
  rw [Tree.at_rootPart, if_pos rfl]

omit hB h5 in
/-- The root's packed context is on the path. -/
theorem PathOK.rootCtx (C : Ctx) (hg : C.tree.rootPart.Good C.bd)
    (hs : C.tree.SlotsAtRoot) : PathOK C (C.rootCtx hg) where
  lin := Tree.linear_of_root fun _ h => Tree.rootPart_has h
  top q h := by rw [Tree.rootPart_has h]; exact List.suffix_refl _
  agree q h hne := absurd (Tree.rootPart_has h) hne
  sd := Tree.nextSlot_rootPart hs

/-- ⭐⭐**A packing of the sequent at its root exists.** -/
theorem Packs.exists_root (E : ExOK C Δ Θ) :
    ∃ ψ, Packs C Δ Θ (C.rootCtx (Tree.good_rootPart hB h5 E)) ψ := by
  obtain ⟨n, hn⟩ := Tree.exists_len_bound C.tree
  exact Packs.exists_body hB h5 E (PathOK.rootCtx C _ E.slots) (Ctx.rootCtx_at C _)
    (ChildOK.of_height hB h5 E n [] fun r hr => by simpa using hn r hr)

end Exist

/-! ## Stage B -/

section Main

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false) (hN : NoLaws)
include hB h5 hN

/-- ⭐⭐⭐**Linear proofs, Stage B**: for the weak systems without B and 5, a stacked conclusion
    from hypotheses at places of a linear tree (strips stacked, roots stacked; bound slots only at
    the root, branch numbers increasing along the path, openings in dependency order) has a proof
    all of whose contexts are linear. -/
theorem Proof.Raw.linear_tree {Γ : Ctx} {Δ : List (Hyp σ)} {φ : WFF σ Γ}
    (hL : Γ.tree.Linear) (hS : Γ.tree.StkRoots) (hR : Γ.tree.SlotsAtRoot) (hI : Γ.tree.Incr)
    (hO : Γ.tree.OpenOrd) (hΔ : HypsIn Δ Γ) (hsΔ : ∀ x ∈ Δ, x.strip.2.Stk) (hφ : φ.Stk)
    (p : Proof.Raw σ Γ Δ φ) : LinPr Γ Δ φ := by
  have hΘ : HypsIn [⟨Γ, φ⟩] Γ := fun x hx => by
    obtain rfl := List.mem_singleton.mp hx; exact Ctx.In.refl Γ
  have hsΘ : ∀ x ∈ [(⟨Γ, φ⟩ : Hyp σ)], (Hyp.strip x).2.Stk := fun x hx => by
    obtain rfl := List.mem_singleton.mp hx; exact WFF.stk_strip hφ
  obtain ⟨d⟩ := Proof.Raw.toDer p hΔ
  obtain ⟨d⟩ := Der.Raw.cutElim d hΔ hΘ
  have E : ExOK Γ Δ [⟨Γ, φ⟩] := ⟨hS, hΔ, hΘ, hsΔ, hsΘ, hI, hO, hR⟩
  have hc := Der.Raw.claim hB h5 hN d ⟨hΔ, hΘ, hS, hsΔ, hsΘ⟩
  obtain ⟨ψ, hpk⟩ := Packs.exists_root hB h5 E
  have hP := PathOK.rootCtx Γ (Tree.good_rootPart hB h5 E) hR
  have h0 := hc _ ψ hpk hP rfl
  obtain ⟨ℓ, e⟩ := Γ.good.root
  have e1 : (Γ.rootCtx (Tree.good_rootPart hB h5 E)).tree.at [] = some ℓ :=
    (Ctx.rootCtx_at Γ _).trans e
  have ι := hP.inc_stage e1 e (Layer.Le.refl ℓ)
  have hin : HypsIn (⟨Γ, φ.neg⟩ :: Δ) Γ := hΔ.cons (Ctx.In.refl Γ)
  have h1 := LinPr.addHyps (H' := ⟨Γ, φ.neg⟩ :: Δ) (fun _ h => by cases h)
    (fun _ h => by cases h) (LinPr.weakTo (Γ' := Γ.atP [] ⟨ℓ, e⟩) hL ι (fun _ h => by cases h) h0)
  have h2 := Packs.unpack hL hΔ hφ hpk hP ⟨ℓ, e⟩ ι hin (fun x hx => List.mem_cons_of_mem _ hx)
    List.mem_cons_self h1
  have h3 := LinPr.bot_elim (Γ := Γ) (Γ' := Γ.atP [] ⟨ℓ, e⟩) rfl φ h2
  exact LinPr.byCases φ (LinPr.hyp hL List.mem_cons_self) h3

/-- ⭐⭐⭐**Linear proofs, Stage B, public form**: hypotheses at places of a linear tree. -/
theorem Proof.linear_tree {Γ : Ctx} {H : List (HypAt σ Γ)} {φ : WFF σ Γ}
    (hL : Γ.tree.Linear) (hS : Γ.tree.StkRoots) (hR : Γ.tree.SlotsAtRoot) (hI : Γ.tree.Incr)
    (hO : Γ.tree.OpenOrd) (hH : ∀ x ∈ H, x.fml.Stk) (hφ : φ.Stk) (p : Proof σ Γ H φ) :
    LinPr Γ (H.map HypAt.toHyp) φ :=
  Proof.Raw.linear_tree hB h5 hN hL hS hR hI hO (HypsIn.toHyp H) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact WFF.stk_strip (hH y hy)) hφ p

end Main

end V14
