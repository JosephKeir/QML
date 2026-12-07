import QML.QML_v13_TreeNorm
import QML.QML_v13_Completeness

/-!
# QML v13 — tree interpolants: the conversion and Craig at one node (K, D, T, 4)

Spec §5.20, milestone 1, step 4 (f).  A local multiformula (`MFB.Loc`), placed on the tree of a
context with one node and no bound slots, is one formula there:
* an atom is lowered to the path of its focus (`Ctx.pathOf`, `WFF.lower` by `pathSupp`): what lies
  beside the path, closed branches, is dropped; with no slots the path keeps the slot counter;
* a branch converts at a context whose branch counter is the branch's own label
  (`Ctx.withBd`), moved back by `Ctx.Inc`: no map of positions is needed;
* binders bind the next entry and openings open witnesses of the focus, as in `MFB.conv`.

⭐`craigOne`: Craig at a context with one node and no slots, for every cut-free derivation, in K,
D, T and 4 with strong T and D.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The path of a place -/

/-- The layers on the ancestors of `F`. -/
def Tree.path (L : Tree) (F : Pos) : Tree := L.filter fun a => decide (a.1 <:+ F)

theorem Tree.at_path : ∀ (L : Tree) (F p : Pos),
    (L.path F).at p = if p <:+ F then L.at p else none
  | [], _, p => by simp [Tree.path, Tree.at]
  | (q, ℓ) :: L, F, p => by
      by_cases hq : q <:+ F
      · have : Tree.path ((q, ℓ) :: L) F = (q, ℓ) :: Tree.path L F := by
          simp [Tree.path, hq]
        rw [this]
        simp only [Tree.at]
        rw [Tree.at_path L F p]
        by_cases e : p = q
        · subst e; simp [hq]
        · simp [e]
      · have : Tree.path ((q, ℓ) :: L) F = Tree.path L F := by
          simp [Tree.path, hq]
        rw [this, Tree.at_path L F p]
        simp only [Tree.at]
        by_cases hp : p <:+ F
        · have e : p ≠ q := fun e => hq (e ▸ hp)
          simp [hp, e]
        · simp [hp]

theorem Tree.nextSlot_eq_zero : ∀ {L : Tree}, L.nextSlot = 0 → ∀ a ∈ L, a.2.slots = []
  | (q, ℓ) :: L, h, a, ha => by
      simp only [Tree.nextSlot] at h
      have h₁ : ℓ.slots = [] := by
        cases hs : ℓ.slots with
        | nil => rfl
        | cons s ss =>
            have := Layer.lt_slotTop (Tree.nextSlot L) (ss := ℓ.slots) (s := s)
              (by rw [hs]; exact List.mem_cons_self)
            omega
      have h₂ : Tree.nextSlot L = 0 := by
        have := Layer.le_slotTop ℓ.slots (Tree.nextSlot L); omega
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h₁
      · exact Tree.nextSlot_eq_zero h₂ a ha

theorem Tree.nextSlot_of_slots : ∀ {L : Tree}, (∀ a ∈ L, a.2.slots = []) → L.nextSlot = 0
  | [], _ => rfl
  | (q, ℓ) :: L, h => by
      simp only [Tree.nextSlot]
      rw [h _ List.mem_cons_self,
        Tree.nextSlot_of_slots fun a ha => h a (List.mem_cons_of_mem _ ha)]
      rfl

section path

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)

/-- ⭐**A context cut down to the ancestors of its focus**, with no route. -/
def Ctx.pathOf (Γ : Ctx) : Ctx where
  tree := Γ.tree.path Γ.focus
  bd := Γ.bd
  focus := Γ.focus
  good := ⟨fun p hp d hd => Γ.good.boxes p (by
      obtain ⟨ℓ, h⟩ := hp
      rw [Tree.at_path] at h
      split_ifs at h
      exact ⟨ℓ, h⟩) d hd, fun p ℓ hp y hy => by
      rw [Tree.at_path] at hp
      split_ifs at hp with hpF
      obtain ⟨hpos, X, hX⟩ := Γ.good.opened p ℓ hp y hy
      exact ⟨hpos, X, Tree.Wit.restrict hB h5 (F := p) (fun a ha => by
        rw [Tree.at_path, if_pos (ha.trans hpF)]) (by rw [hpos]) hX⟩⟩
  here := ⟨_, by rw [Tree.at_path, if_pos (List.suffix_refl _)]; exact Γ.here.choose_spec⟩
  past := []
  walk := trivial
  thawed := fun p hp => by
    obtain ⟨ℓ, h⟩ := hp
    rw [Tree.at_path] at h
    split_ifs at h with hpF
    obtain ⟨ℓ', h', hf⟩ := Γ.thawed p ⟨ℓ, h⟩
    exact ⟨ℓ', by rw [Tree.at_path, if_pos hpF]; exact h', hf⟩

theorem Ctx.pathOf_tree_le (Γ : Ctx) : (Γ.pathOf hB h5).tree.Le Γ.tree := fun p ℓ hp => by
  change (Γ.tree.path Γ.focus).at p = _ at hp
  rw [Tree.at_path] at hp
  split_ifs at hp
  exact ⟨ℓ, hp, Layer.Le.refl ℓ⟩

theorem Ctx.pathOf_le (Γ : Ctx) (h0 : Γ.sd = 0) : (Γ.pathOf hB h5).Le Γ :=
  ⟨⟨Γ.pathOf_tree_le hB h5, rfl, rfl⟩, by
    change Tree.nextSlot (Γ.tree.path Γ.focus) = Γ.sd
    rw [h0]
    exact Tree.nextSlot_of_slots fun a ha =>
      Tree.nextSlot_eq_zero h0 a (List.mem_filter.mp ha).1, List.nil_prefix⟩

/-- ⭐**A formula without `⇑` lowered to its focus's path** (K, D, T, 4, no slots). -/
def WFF.toPath {Γ : Ctx} (φ : WFF σ Γ) (hu : φ.UpFree) (h0 : Γ.sd = 0) :
    WFF σ (Γ.pathOf hB h5) :=
  WFF.lower (Γ.pathOf_le hB h5 h0) φ ((pathSupp hB h5).wff_low φ hu
    ⟨(Γ.pathOf_le hB h5 h0).view, fun p hp => by
      change (Γ.tree.path Γ.focus).at p = _
      rw [Tree.at_path, if_pos hp]⟩ (Γ.pathOf_le hB h5 h0).sd)

theorem WFF.mono_toPath {Γ : Ctx} (φ : WFF σ Γ) (hu : φ.UpFree) (h0 : Γ.sd = 0) :
    (φ.toPath hB h5 hu h0).mono (Γ.pathOf_le hB h5 h0) = φ :=
  WFF.mono_lower _ φ _

end path

/-! ## Another branch counter -/

/-- The same context, its branch counter `b` (above every label of the tree). -/
def Ctx.withBd (Γ : Ctx) (b : ℕ) (hb : ∀ q, Γ.tree.Has q → ∀ d ∈ q, d < b) : Ctx where
  tree := Γ.tree
  bd := b
  focus := Γ.focus
  good := ⟨hb, Γ.good.opened⟩
  here := Γ.here
  past := Γ.past
  walk := Γ.walk
  thawed := Γ.thawed

theorem Ctx.withBd_inc (Γ : Ctx) (b : ℕ) (hb : ∀ q, Γ.tree.Has q → ∀ d ∈ q, d < b) :
    (Γ.withBd b hb).Inc Γ := ⟨⟨Tree.Le.refl _, rfl⟩, rfl, List.prefix_refl _⟩

/-! ## Readable at a context -/

namespace MFB

/-- ⭐**Readable at `Y`**: atoms at the focus, without `⇑`, their path within `Y`'s tree, no
    slots; binders binding the next entry; openings of witnesses of the focus; branches new
    children of the focus, labelled above the tree. -/
def FS : MFB σ → Ctx → Prop
  | atom x, Y => x.1.focus = Y.focus ∧ x.1.past = [] ∧ x.1.sd = 0 ∧ Y.sd = 0 ∧ x.2.UpFree ∧
      x.1.tree.PathLe Y.tree x.1.focus
  | top, _ => True
  | bot, _ => True
  | and A B, Y => A.FS Y ∧ B.FS Y
  | or A B, Y => A.FS Y ∧ B.FS Y
  | bind r T _ _ B, Y => r = Y.toView.newRoot ∧ B.FS (Y.addEntry (.decl T))
  | opn y _ B, Y => ∃ hy : ∃ X, Y.Wit y X, B.FS (Y.openW y hy)
  | branch p c _ B, Y => p = Y.focus ∧ c = c.headD 0 :: p ∧
      ∃ hb : (∀ q, Y.tree.Has q → ∀ d ∈ q, d < c.headD 0), B.FS (Y.withBd (c.headD 0) hb).push

section conv

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)

/-- An atom's path is within `Y`, at `Y`'s place. -/
theorem FS.inc {x : Hyp σ} {Y : Ctx} (h : (atom x).FS Y) : (x.1.pathOf hB h5).Inc Y :=
  ⟨⟨fun p ℓ hp => by
      change (x.1.tree.path x.1.focus).at p = _ at hp
      rw [Tree.at_path] at hp
      split_ifs at hp with hpF
      exact h.2.2.2.2.2 p hpF ℓ hp, h.1⟩,
    (show Tree.nextSlot (x.1.tree.path x.1.focus) = Y.sd by
      rw [h.2.2.2.1]
      exact Tree.nextSlot_of_slots fun a ha =>
        Tree.nextSlot_eq_zero h.2.2.1 a (List.mem_filter.mp ha).1), List.nil_prefix⟩

/-- ⭐**The local multiformula as one formula at `Y`.** -/
noncomputable def convN : (M : MFB σ) → (Y : Ctx) → M.FS Y → WFF σ Y
  | atom x, _, h => (x.2.toPath hB h5 h.2.2.2.2.1 h.2.2.1).move (FS.inc hB h5 h).moves
  | top, _, _ => .top
  | bot, _, _ => .bot
  | and A B, Y, h => .and (A.convN Y h.1) (B.convN Y h.2)
  | or A B, Y, h => .or (A.convN Y h.1) (B.convN Y h.2)
  | bind _ T true _ B, _, h => .ex T (B.convN _ h.2).abstractFresh
  | bind _ T false _ B, _, h => .all T (B.convN _ h.2).abstractFresh
  | opn y true B, Y, h => .optx y h.1 (B.convN (Y.openW y h.1) h.2)
  | opn y false B, Y, h =>
      .imp (.optx y h.1 .top) (.optx y h.1 (B.convN (Y.openW y h.1) h.2))
  | branch _ _ true B, Y, h =>
      (WFF.dia (B.convN _ h.2.2.choose_spec)).move (Y.withBd_inc _ h.2.2.choose).moves
  | branch _ _ false B, Y, h =>
      (WFF.box (B.convN _ h.2.2.choose_spec)).move (Y.withBd_inc _ h.2.2.choose).moves

/-- ⭐⭐**The formula reads as the plain reading**, on an environment fitting the tree. -/
theorem sat_convN {Mdl : Model.{0} σ} : ∀ (M : MFB σ) (Y : Ctx) (h : M.FS Y) (η : Env Mdl),
    η.Fits Y.tree → (sat η (M.convN hB h5 Y h) ↔ M.satP η)
  | atom x, Y, h, η, _ => by
      simp only [convN, satP]
      rw [sat_move]
      change sat η _ ↔ _
      rw [← sat_mono _ (x.1.pathOf_le hB h5 h.2.2.1) η, WFF.mono_toPath]
  | top, _, _, _, _ => Iff.rfl
  | bot, _, _, _, _ => Iff.rfl
  | and A B, Y, h, η, hη => and_congr (sat_convN A Y h.1 η hη) (sat_convN B Y h.2 η hη)
  | or A B, Y, h, η, hη => or_congr (sat_convN A Y h.1 η hη) (sat_convN B Y h.2 η hη)
  | bind r T true _ B, Y, h, η, hη => by
      obtain ⟨rfl, hB'⟩ := h
      simp only [convN, satP]
      rw [sat_ex_abstractFresh _ hη]
      exact exists_congr fun o => sat_convN B _ hB' _ (hη.addEntry o)
  | bind r T false _ B, Y, h, η, hη => by
      obtain ⟨rfl, hB'⟩ := h
      simp only [convN, satP]
      rw [sat_all_abstractFresh _ hη]
      exact forall_congr' fun o => sat_convN B _ hB' _ (hη.addEntry o)
  | opn y true B, Y, ⟨hy, hB'⟩, η, hη => by
      simp only [convN, satP, sat]
      exact ⟨fun h => ⟨h.1, (sat_convN B _ hB' η (hη.openW hy h.1)).mp h.2⟩,
        fun h => ⟨h.1, (sat_convN B _ hB' η (hη.openW hy h.1)).mpr h.2⟩⟩
  | opn y false B, Y, ⟨hy, hB'⟩, η, hη => by
      simp only [convN, satP, sat]
      exact ⟨fun h hs => (sat_convN B _ hB' η (hη.openW hy hs)).mp (h ⟨hs, trivial⟩).2,
        fun h hs => ⟨hs.1, (sat_convN B _ hB' η (hη.openW hy hs.1)).mpr (h hs.1)⟩⟩
  | branch p c true B, Y, h, η, hη => by
      obtain ⟨hp, hcb, hb, hB'⟩ := h
      subst hp
      set Y' := Y.withBd (c.headD 0) hb
      have hc : c = Y'.new := hcb
      have ih : ∀ v, Mdl.frame.R (η.world Y.focus) v →
          (sat (η.push Y'.new v) (B.convN hB h5 Y'.push hB') ↔ B.satP (η.push Y'.new v)) :=
        fun v hv => sat_convN B _ hB' _ (hη.push (V := Y'.toView) false hv)
      simp only [convN, satP]
      rw [sat_move]
      change sat η (WFF.dia _) ↔ _
      simp only [sat]
      constructor
      · intro h'
        by_contra hn
        exact h' fun v hv hs => hn ⟨v, hv, by rw [hc]; exact (ih v hv).mp hs⟩
      · rintro ⟨v, hv, hs⟩ h'
        exact h' v hv ((ih v hv).mpr (by rw [hc] at hs; exact hs))
  | branch p c false B, Y, h, η, hη => by
      obtain ⟨hp, hcb, hb, hB'⟩ := h
      subst hp
      set Y' := Y.withBd (c.headD 0) hb
      have hc : c = Y'.new := hcb
      simp only [convN, satP]
      rw [sat_move]
      change sat η (WFF.box _) ↔ _
      simp only [sat]
      refine forall_congr' fun v => forall_congr' fun hv => ?_
      have := sat_convN B _ hB' _ (hη.push (V := Y'.toView) false hv)
      constructor
      · intro h'; rw [hc]; exact this.mp h'
      · intro h'; rw [hc] at h'; exact this.mpr h'

/-- The formula uses only the hypotheses' relation symbols. -/
theorem occ_convN (r : σ.RelSyms) : ∀ (M : MFB σ) (Y : Ctx) (h : M.FS Y),
    (M.convN hB h5 Y h).Occ r → M.Occ r
  | atom x, _, h, ho => ⟨x, List.mem_singleton_self _, by
      have := (WFF.occ_move r _ _).mp ho
      rwa [← WFF.occ_mono r (x.1.pathOf_le hB h5 h.2.2.1), WFF.mono_toPath] at this⟩
  | top, _, _, ho => ho.elim
  | bot, _, _, ho => ho.elim
  | and A B, Y, h, ho => by
      rcases ho with ho | ho
      · exact (MFB.occ_pair r A B).mpr (.inl (occ_convN r A Y h.1 ho))
      · exact (MFB.occ_pair r A B).mpr (.inr (occ_convN r B Y h.2 ho))
  | or A B, Y, h, ho => by
      rcases ho with ho | ho
      · exact (MFB.occ_pair r A B).mpr (.inl (occ_convN r A Y h.1 ho))
      · exact (MFB.occ_pair r A B).mpr (.inr (occ_convN r B Y h.2 ho))
  | bind _ T true _ B, _, h, ho => occ_convN r B _ h.2 ((WFF.occ_subst r _ _ _).mp ho)
  | bind _ T false _ B, _, h, ho => occ_convN r B _ h.2 ((WFF.occ_subst r _ _ _).mp ho)
  | opn _ true B, _, h, ho => occ_convN r B _ h.2 ho
  | opn _ false B, _, h, ho => by
      rcases ho with ho | ho
      · exact ho.elim
      · exact occ_convN r B _ h.2 ho
  | branch _ _ true B, _, h, ho => by
      rcases (WFF.occ_move r _ _).mp ho with ((ho | ho) | ho)
      · exact occ_convN r B _ _ ho
      · exact ho.elim
      · exact ho.elim
  | branch _ _ false B, _, h, ho => occ_convN r B _ _ ((WFF.occ_move r _ _).mp ho)

end conv

end MFB

/-! ## From the normal form to a formula -/

/-- Two positions each a suffix of the other are equal. -/
theorem pos_antisymm {a b : Pos} (h : a <:+ b) (h' : b <:+ a) : a = b :=
  h.eq_of_length (Nat.le_antisymm h.length_le h'.length_le)

/-- ⭐**Pieces of a placed multiformula are on its tree**: none outside a set containing it. -/
theorem MFB.cnt_zero_of_placed {D : Pos → Prop} [DecidablePred D] :
    ∀ (M : MFB σ) {L : Tree} {sd : ℕ}, M.PlacedN L sd → (∀ q, L.Has q → D q) → M.cnt D = 0
  | .atom _, _, _, hP, hD => by simp only [MFB.cnt, if_pos (hD _ hP.1)]
  | .top, _, _, _, _ => rfl
  | .bot, _, _, _, _ => rfl
  | .and A B, _, _, hP, hD => by
      simp only [MFB.cnt, cnt_zero_of_placed A hP.1 hD, cnt_zero_of_placed B hP.2 hD]
  | .or A B, _, _, hP, hD => by
      simp only [MFB.cnt, cnt_zero_of_placed A hP.1 hD, cnt_zero_of_placed B hP.2 hD]
  | .bind r T _ _ B, _, _, ⟨ℓ, hℓ, _, _, _, hB⟩, hD => by
      simp only [MFB.cnt, if_pos (hD _ ⟨ℓ, hℓ⟩), cnt_zero_of_placed B hB fun q hq =>
        hD q ((Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl).mp hq)]
  | .opn y _ B, _, _, ⟨⟨X, hX⟩, hB⟩, hD => by
      simp only [MFB.cnt, if_pos (hD _ hX.all.pos), cnt_zero_of_placed B hB fun q hq =>
        hD q ((Tree.has_modify (f := Layer.openF y) fun _ => rfl).mp hq)]
  | .branch _ _ _ _, _, _, hP, hD => by simp only [MFB.cnt, if_pos (hD _ hP.1)]

/-- ⭐⭐**A local multiformula placed on a context's tree is readable there**, when every place of
    the tree is an ancestor of the focus and there are no slots. -/
theorem MFB.toFS : ∀ (M : MFB σ) {Y : Ctx}, M.PlacedN Y.tree Y.sd → M.Loc →
    M.cnt (MFB.Sub Y.focus) = 0 → (∀ q, Y.tree.Has q → q <:+ Y.focus) → Y.sd = 0 → M.FS Y
  | .atom x, Y, hP, _, h0, hY, hz => by
      simp only [MFB.cnt] at h0
      split_ifs at h0 with hs
      exact ⟨pos_antisymm (hY _ hP.1) hs, hP.2.2.1, hP.2.1.trans hz, hz, hP.2.2.2.2,
        hP.2.2.2.1⟩
  | .top, _, _, _, _, _, _ => trivial
  | .bot, _, _, _, _, _, _ => trivial
  | .and A B, _, hP, hL, h0, hY, hz => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      exact ⟨toFS A hP.1 hL.1 h0.1 hY hz, toFS B hP.2 hL.2 h0.2 hY hz⟩
  | .or A B, _, hP, hL, h0, hY, hz => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      exact ⟨toFS A hP.1 hL.1 h0.1 hY hz, toFS B hP.2 hL.2 h0.2 hY hz⟩
  | .bind ⟨rp, rn⟩ T _ _ B, Y, ⟨ℓ, hℓ, hn, _, _, hB⟩, hL, h0, hY, hz => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      split_ifs at h0 with hs
      · dsimp only at hℓ hn hs hB
        have hp : rp = Y.focus := pos_antisymm (hY _ ⟨ℓ, hℓ⟩) hs
        subst hp
        refine ⟨by simp only [View.newRoot, View.nextName_eq hℓ, hn], toFS B ?_ hL h0.2
          (fun q hq => hY q ((Tree.has_modify (f := Layer.addE (.decl T)) fun _ => rfl).mp hq))
          (by rw [Ctx.sd_addEntry]; exact hz)⟩
        rw [Ctx.sd_addEntry]; exact hB
      · simp at h0
  | .opn y _ B, Y, ⟨⟨X, hX⟩, hB⟩, hL, h0, hY, hz => by
      simp only [MFB.cnt, Nat.add_eq_zero_iff] at h0
      split_ifs at h0 with hs
      · have hp : y.pos = Y.focus := pos_antisymm (hY _ hX.all.pos) hs
        refine ⟨⟨X, hp, hX⟩, toFS B ?_ hL h0.2 (fun q hq => hY q
          ((Tree.has_modify (f := Layer.openF y) fun _ => rfl).mp hq))
          (by rw [Ctx.sd_openW]; exact hz)⟩
        rw [Ctx.sd_openW]
        change B.PlacedN (Y.tree.modify (Layer.openF y) Y.focus) Y.sd
        rw [← hp]; exact hB
      · simp at h0
  | .branch p c _ B, Y, ⟨h₁, _, ⟨b, hcb, hlab⟩, _, hB⟩, hL, h0, hY, hz => by
      simp only [MFB.cnt] at h0
      split_ifs at h0 with hs
      have hp : p = Y.focus := pos_antisymm (hY _ h₁) hs
      subst hp hcb
      exact ⟨rfl, rfl, hlab, toFS B hB hL.2 hL.1 (fun q hq => by
        rcases Tree.has_add hq with rfl | hq
        · exact List.suffix_refl _
        · exact (hY q hq).trans (List.suffix_cons _ _)) hz⟩

/-- A context's openings are typed. -/
theorem Ctx.openOK (Γ : Ctx) : Γ.tree.OpenOK := fun p ℓ h y hy =>
  (Γ.good.opened p ℓ h y hy).2.elim fun _ hX => hX.typed

/-- ⭐⭐⭐**Craig at one node** (K, D, T, 4, with strong T and D): a cut-free derivation at a
    context with one node and no slots, its formulas binding here (`BHyps`: no `∀ⁱ`/`∃ⁱ` at an
    earlier walk node), split in two, has an interpolant **formula** there, with the common relation
    symbols. -/
theorem craigOne (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (h4s : ModalSys.FourStrong = false) (h4w : ModalSys.FourStrongW = false) {C : Ctx}
    (h1 : ∀ q, C.tree.Has q → q = C.focus) (h0 : C.sd = 0)
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d : Der σ false C Δ Θ) (hΔ : HypsIn Δ C)
    (hΘ : HypsIn Θ C) (hbΔ : BHyps Δ) (hbΘ : BHyps Θ) (sΔ : Δ ⊆ Δ₁ ++ Δ₂) (sΘ : Θ ⊆ Θ₁ ++ Θ₂)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) :
    ∃ χ : WFF σ C, (∀ r, χ.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)) ∧
      (∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
        SomeSat η Θ₁ ∨ sat η χ) ∧
      (∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → sat η χ →
        SomeSat η Θ₂) := by
  obtain ⟨I, hP⟩ :=
    Der.tstmt (w := false) d hΔ hΘ (fun _ => ⟨hbΔ, hbΘ⟩) Δ₁ Θ₁ Δ₂ Θ₂ sΔ sΘ h₁ h₂
  obtain ⟨N, hS, hPN, hL, hO⟩ :=
    MFB.normal hB h5 I.M (MFB.Placed.toN hB h5 h4s h4w hP) C.openOK
  have hFS : N.FS C := MFB.toFS N hPN hL
    (MFB.cnt_zero_of_placed N hPN fun q hq => by rw [h1 q hq])
    (fun q hq => by rw [h1 q hq]) h0
  exact ⟨N.convN hB h5 C hFS, fun r ho => I.occ r (hO r (MFB.occ_convN hB h5 r N C hFS ho)),
    fun Mdl η hη hΔ => (I.right Mdl η hη hΔ).imp_right fun hM =>
      (MFB.sat_convN hB h5 N C hFS η hη).mpr (MFB.satL_P N η ((hS Mdl η).1 hM)),
    fun Mdl η hη hΔ hχ => I.left Mdl η hη hΔ
      ((hS Mdl η).2 (MFB.satP_R N η ((MFB.sat_convN hB h5 N C hFS η hη).mp hχ)))⟩

/-- World languages qualify: one node, no slots. -/
theorem craigOne_root (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (h4s : ModalSys.FourStrong = false) (h4w : ModalSys.FourStrongW = false) (n : List Entry)
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d : Der σ false (Ctx.root n) Δ Θ)
    (hΔ : HypsIn Δ (Ctx.root n)) (hΘ : HypsIn Θ (Ctx.root n)) (hbΔ : BHyps Δ) (hbΘ : BHyps Θ)
    (sΔ : Δ ⊆ Δ₁ ++ Δ₂)
    (sΘ : Θ ⊆ Θ₁ ++ Θ₂) (h₁ : HypsIn (Δ₁ ++ Θ₁) (Ctx.root n))
    (h₂ : HypsIn (Δ₂ ++ Θ₂) (Ctx.root n)) :
    ∃ χ : WFF σ (Ctx.root n), (∀ r, χ.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)) ∧
      (∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits (Ctx.root n).tree → AllSat η Δ₁ →
        SomeSat η Θ₁ ∨ sat η χ) ∧
      (∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits (Ctx.root n).tree → AllSat η Δ₂ → sat η χ →
        SomeSat η Θ₂) :=
  craigOne hB h5 h4s h4w (fun q ⟨ℓ, hq⟩ => by
      change (if q = [] then some _ else none) = some ℓ at hq
      split_ifs at hq with e
      · exact e) rfl d hΔ hΘ hbΔ hbΘ sΔ sΘ h₁ h₂

variable [Countable σ.FuncSyms] [Countable σ.RelSyms]

/-- ⭐⭐⭐**Craig interpolation in natural deduction at one node** (K, D, T, 4, with strong T and
    D; every type): from `⊢ φ → ψ` at a context with one node and no slots, `φ` and `ψ` binding
    here, a formula `χ` there with `⊢ φ → χ` and `⊢ χ → ψ`, every relation symbol of `χ` in both. -/
theorem craigOneND (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
    (h4s : ModalSys.FourStrong = false) (h4w : ModalSys.FourStrongW = false) {C : Ctx}
    (h1 : ∀ q, C.tree.Has q → q = C.focus) (h0 : C.sd = 0) {φ ψ : WFF σ C}
    (hφb : φ.BindsHere) (hψb : ψ.BindsHere) (p : Proof σ C [] (φ.imp ψ)) :
    ∃ χ : WFF σ C, Nonempty (Proof σ C [] (φ.imp χ)) ∧ Nonempty (Proof σ C [] (χ.imp ψ)) ∧
      ∀ r, χ.Occ r → φ.Occ r ∧ ψ.Occ r := by
  have hC : C.In C := Ctx.In.refl _
  have hφ : HypsIn [⟨C, φ⟩] C := Der.HypsIn.cons hC fun _ h => by cases h
  have hψ : HypsIn [⟨C, ψ⟩] C := Der.HypsIn.cons hC fun _ h => by cases h
  obtain ⟨d⟩ := Der.nd_iff.mp ⟨p⟩
  obtain ⟨d'⟩ := Der.impElim d
  obtain ⟨d''⟩ := Der.cutElim d' hφ hψ
  obtain ⟨χ, hocc, hR, hL⟩ := craigOne hB h5 h4s h4w h1 h0 (Δ₁ := [⟨C, φ⟩]) (Θ₁ := [])
    (Δ₂ := []) (Θ₂ := [⟨C, ψ⟩]) d'' hφ hψ
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hφb)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hψb) (by simp) (by simp)
    (by simpa using hφ)
    (by simpa using hψ)
  refine ⟨χ, proves_iff.mpr fun M η hη hs => ?_, proves_iff.mpr fun M η hη hs => ?_,
    fun r ho => ?_⟩
  · rcases hR M η hη (fun x hx => by
        rw [List.mem_singleton.mp hx]; exact hs) with ⟨_, h, _⟩ | h
    · cases h
    · exact h
  · obtain ⟨x, hx, h⟩ := hL M η hη (fun _ h => by cases h) hs
    rw [List.mem_singleton.mp hx] at h
    exact h
  · obtain ⟨⟨x, hx, h₁⟩, ⟨y, hy, h₂⟩⟩ := hocc r ho
    simp only [List.append_nil, List.nil_append, List.mem_singleton] at hx hy
    subst hx hy
    exact ⟨h₁, h₂⟩

end V13
