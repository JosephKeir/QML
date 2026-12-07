import QML.QML_v13_SeqReread

/-!
# QML v13 — cut admissibility for tree sequents

Spec §5.19, step 4.  A cut on a hypothesis `x` between cut-free derivations is admissible
(`Der.cutAdm`): by induction on `x`'s size, then on the sum of the heights.  The cut is stated with
inclusions of lists (`x` may stand anywhere in the premises, and the conclusion's lists may be
larger), so weakening and exchange are built in.  When the left derivation's last rule does not
act on `x` on the right, the cut goes up into its premises (`permR`); when it does and the right
derivation's last rule does not act on `x` on the left, it goes up there (`permL`); when both act
on `x`, it is replaced by cuts on smaller formulas.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Inclusions up to the cut hypothesis -/

/-- Every hypothesis of `L` is `x` or in `L'`. -/
def SubX (x : Hyp σ) (L L' : List (Hyp σ)) : Prop := ∀ y ∈ L, y = x ∨ y ∈ L'

namespace SubX

variable {x : Hyp σ} {L L' : List (Hyp σ)}

theorem cons (h : SubX x L L') (a : Hyp σ) : SubX x (a :: L) (a :: L') := fun y hy => by
  rcases List.mem_cons.mp hy with rfl | hy
  · exact .inr List.mem_cons_self
  · exact (h y hy).imp id (List.mem_cons_of_mem _)

theorem of_sub (h : L ⊆ L') : SubX x L L' := fun _ hy => .inr (h hy)

theorem mono {L'' : List (Hyp σ)} (h : SubX x L L') (h' : L' ⊆ L'') : SubX x L L'' :=
  fun y hy => (h y hy).imp id fun hy => h' hy

theorem hypsIn {C : Ctx} (h : SubX x L L') (hx : x.1.In C) (hL : HypsIn L' C) : HypsIn L C :=
  fun y hy => (h y hy).elim (fun e => e ▸ hx) (hL y)

theorem mem {y : Hyp σ} (h : SubX x L L') (hy : y ∈ L) (hne : y ≠ x) : y ∈ L' :=
  (h y hy).resolve_left hne

theorem head : SubX x (x :: L) L := fun _ hz => List.mem_cons.mp hz

theorem head' {a : Hyp σ} : SubX x (x :: L) (a :: L) := head.mono (List.subset_cons_self _ _)

end SubX

/-! ## The rule's own hypothesis on each side -/

/-- The hypothesis a derivation's last rule acts on, on the right. -/
def Der.lastR {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der σ k C Δ Θ → Option (Hyp σ)
  | _, _, _, .ax (y := y) _ _ _ _ => some y
  | _, _, _, .topR (Γ := Γ) _ => some ⟨Γ, .top⟩
  | _, _, _, .andR (Γ := Γ) (φ := φ) (ψ := ψ) _ _ _ => some ⟨Γ, φ.and ψ⟩
  | _, _, _, .orR (Γ := Γ) (φ := φ) (ψ := ψ) _ _ => some ⟨Γ, φ.or ψ⟩
  | _, _, _, .impR (Γ := Γ) (φ := φ) (ψ := ψ) _ _ => some ⟨Γ, φ.imp ψ⟩
  | _, _, _, .allR (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) _ _ _ =>
      some ⟨Γ, .allAt i hi T φ⟩
  | _, _, _, .exR (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) _ _ _ _ =>
      some ⟨Γ, .exAt i hi T φ⟩
  | _, _, _, .boxR (Γ := Γ) (φ := φ) _ _ _ => some ⟨Γ, .box φ⟩
  | _, _, _, @Der.upR _ _ _ _ Γ _ _ hh φ _ _ => some ⟨Γ, .up hh φ⟩
  | _, _, _, .optR (Γ := Γ) (y := y) (hy := hy) (φ := φ) _ _ _ _ _ => some ⟨Γ, .optx y hy φ⟩
  | _, _, _, _ => none

/-- The hypothesis a derivation's last rule acts on, on the left. -/
def Der.lastL {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der σ k C Δ Θ → Option (Hyp σ)
  | _, _, _, .ax (x := x) _ _ _ _ => some x
  | _, _, _, .botL (Γ := Γ) _ => some ⟨Γ, .bot⟩
  | _, _, _, .andL (Γ := Γ) (φ := φ) (ψ := ψ) _ _ => some ⟨Γ, φ.and ψ⟩
  | _, _, _, .orL (Γ := Γ) (φ := φ) (ψ := ψ) _ _ _ => some ⟨Γ, φ.or ψ⟩
  | _, _, _, .impL (Γ := Γ) (φ := φ) (ψ := ψ) _ _ _ => some ⟨Γ, φ.imp ψ⟩
  | _, _, _, .allL (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) _ _ _ _ =>
      some ⟨Γ, .allAt i hi T φ⟩
  | _, _, _, .exL (Γ := Γ) (i := i) (hi := hi) (T := T) (φ := φ) _ _ _ =>
      some ⟨Γ, .exAt i hi T φ⟩
  | _, _, _, .boxL (Γ := Γ) (φ := φ) _ _ _ _ => some ⟨Γ, .box φ⟩
  | _, _, _, @Der.upL _ _ _ _ Γ _ _ hh φ _ _ => some ⟨Γ, .up hh φ⟩
  | _, _, _, .optL (Γ := Γ) (y := y) (hy := hy) (φ := φ) _ _ _ _ => some ⟨Γ, .optx y hy φ⟩
  | _, _, _, _ => none

/-! ## Atoms stay atoms along `≈` -/

theorem WFF.isAtom_move_iff {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (h : Γ.Moves ρ Γ' ν)
    (φ : WFF σ Γ) : (φ.move h).IsAtom ↔ φ.IsAtom := by
  cases φ <;> exact Iff.rfl

theorem Hyp.Ext.isAtom {C : Ctx} {x y : Hyp σ} (E : Hyp.Ext C x y) : x.2.IsAtom ↔ y.2.IsAtom := by
  have e := congrArg WFF.IsAtom E.eq
  simp only [WFF.wk, WFF.isAtom_move_iff] at e
  exact e.to_iff

theorem Hyp.Equiv.isAtom {C : Ctx} : ∀ {x y : Hyp σ}, Hyp.Equiv C x y → (x.2.IsAtom ↔ y.2.IsAtom)
  | _, _, .ext E => E.isAtom
  | _, _, .symm e => (Hyp.Equiv.isAtom e).symm
  | _, _, .trans e₁ e₂ => (Hyp.Equiv.isAtom e₁).trans (Hyp.Equiv.isAtom e₂)

/-! ## The fresh root, instantiated -/

/-- The fresh root sent to a term, the rest fixed. -/
theorem Subst.OnC.fresh {Γ₀ : Ctx} {T : VarType} (t : Term σ Γ₀.toView T) :
    (Subst.id.set Γ₀.toView.newRoot t.ent).OnC (Γ₀.addEntry (.decl T)) Γ₀ :=
  ⟨⟨rfl, rfl, (Subst.Ok.id Γ₀.good (Tree.Le.refl _)).declare Γ₀.toView.not_typed_newRoot
    (Γ₀.toView.le_addEntry _).tree
    (Tree.sk_modify (Layer.addE (.decl T)) (fun _ => rfl) Γ₀.tree Γ₀.focus).2
    (Γ₀.toView.entry_addEntry_self _) (fun _ hr => View.entry_addEntry_ne hr)
    (fun _ hy => View.opened_addEntry hy) (t.ent_fits (.refl _))⟩, List.prefix_refl _⟩

/-- ⭐**A binder opened at the fresh root, the root then sent to `t`, is the binder
    instantiated at `t`.** -/
theorem WFF.instFresh_subst_set {Γ₀ : Ctx} {T : VarType} (ψ : WFF σ (Γ₀.bind T))
    (t : Term σ Γ₀.toView T)
    (h : (Subst.id.set Γ₀.toView.newRoot t.ent).OnC (Γ₀.addEntry (.decl T)) Γ₀) :
    ψ.instFresh.subst _ h = ψ.inst t := by
  unfold WFF.instFresh
  rw [WFF.subst_inst' h]
  congr 1
  · have hid : ∀ r, (Γ₀.bind T).tree.Typed r →
        ((Subst.id.set Γ₀.toView.newRoot t.ent).under (Γ₀.addEntry (.decl T)) Γ₀).root r =
          .ren (.root r) := fun r hr => by
      unfold Subst.under
      rw [Ctx.sd_addEntry]
      by_cases e : r = ⟨Γ₀.focus, .bnd Γ₀.sd⟩
      · rw [e]; exact Subst.set_self _ _ _
      · rw [Subst.set_ne (r₀ := ⟨(Γ₀.addEntry (.decl T)).focus, .bnd Γ₀.sd⟩) e,
          Subst.set_ne (Ctx.ne_newRoot_of_bind hr)]; rfl
    have h₀ : ((Subst.id.set Γ₀.toView.newRoot t.ent).under (Γ₀.addEntry (.decl T)) Γ₀).OnC
        (Γ₀.bind T) (Γ₀.bind T) :=
      ⟨⟨rfl, rfl, (Subst.Ok.id (Γ₀.bind T).good (.refl _)).congr fun r hr => (hid r hr).symm⟩,
        List.prefix_refl _⟩
    rw [← WFF.subst_mono_both ψ _ (.refl _) h₀ _ fun _ _ => rfl, WFF.mono_self,
      WFF.subst_idOn ψ h₀ (.refl _) (fun r hr => hid r hr), WFF.mono_self]
  · rw [Term.subst_eta]
    exact (SubE.toTerm_congr (Subst.set_self _ _ _) _ (t.ent_fits (.refl _))).trans
      ((Term.move_le _ (.refl _) t).trans (Term.mono_self _ t))

/-- The fresh root of a walk node sent to a term there, the rest fixed. -/
theorem Subst.OnC.freshAt {Γ₀ : Ctx} {i : ℕ} {T : VarType} (t : Term σ (Γ₀.nodeView i) T) :
    (Subst.id.set (Γ₀.nodeView i).newRoot t.ent).OnC (Γ₀.addEntryAt i (.decl T)) Γ₀ :=
  ⟨⟨rfl, rfl, (Subst.Ok.id Γ₀.good (Tree.Le.refl _)).declare (Γ₀.nodeView i).not_typed_newRoot
    ((Γ₀.nodeView i).le_addEntry _).tree
    (Tree.sk_modify (Layer.addE (.decl T)) (fun _ => rfl) Γ₀.tree (Γ₀.node i)).2
    ((Γ₀.nodeView i).entry_addEntry_self _)
    (fun _ hr => View.entry_addEntry_ne (V := Γ₀.nodeView i) hr)
    (fun _ hy => View.opened_addEntry (V := Γ₀.nodeView i) hy) (t.ent_fits (.refl _))⟩,
    List.prefix_refl _⟩

/-- ⭐**A walk-node binder opened at the fresh root, the root then sent to `t`, is the binder
    instantiated at `t`.** -/
theorem WFF.instFreshAt_subst_set {Γ₀ : Ctx} {i : ℕ} (hi : i ≤ Γ₀.past.length) {T : VarType}
    (ψ : WFF σ (Γ₀.bindAt i T)) (t : Term σ (Γ₀.nodeView i) T)
    (h : (Subst.id.set (Γ₀.nodeView i).newRoot t.ent).OnC (Γ₀.addEntryAt i (.decl T)) Γ₀) :
    ψ.instFreshAt.subst _ h = ψ.instAt t := by
  unfold WFF.instFreshAt
  rw [WFF.subst_instAt' (Γ := Γ₀.addEntryAt i (.decl T)) h hi]
  congr 1
  · have hid : ∀ r, (Γ₀.bindAt i T).tree.Typed r →
        ((Subst.id.set (Γ₀.nodeView i).newRoot t.ent).underAt (Γ₀.addEntryAt i (.decl T)) Γ₀
          i).root r = .ren (.root r) := fun r hr => by
      unfold Subst.underAt
      rw [Ctx.sd_addEntryAt, Ctx.node_addEntryAt]
      by_cases e : r = ⟨Γ₀.node i, .bnd Γ₀.sd⟩
      · rw [e]; exact Subst.set_self _ _ _
      · rw [Subst.set_ne e, Subst.set_ne (Ctx.ne_newRoot_of_bindAt hr)]; rfl
    have h₀ : ((Subst.id.set (Γ₀.nodeView i).newRoot t.ent).underAt (Γ₀.addEntryAt i (.decl T))
        Γ₀ i).OnC (Γ₀.bindAt i T) (Γ₀.bindAt i T) :=
      ⟨⟨rfl, rfl, (Subst.Ok.id (Γ₀.bindAt i T).good (.refl _)).congr fun r hr => (hid r hr).symm⟩,
        List.prefix_refl _⟩
    rw [← WFF.subst_mono_both ψ _ (.refl _) h₀ _ fun _ _ => rfl, WFF.mono_self,
      WFF.subst_idOn ψ h₀ (.refl _) (fun r hr => hid r hr), WFF.mono_self]
  · rw [Term.subst_eta]
    exact (SubE.toTerm_congr (Subst.set_self _ _ _) _ (t.ent_fits (.refl _))).trans
      ((Term.move_le _ (.refl _) t).trans (Term.mono_self _ t))

namespace Der

/-- A derivation carried to a larger tree, no higher. -/
theorem liftH {k : Bool} {C C₁ : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ) (hC : C.In C₁)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) : ∃ d' : Der σ k C₁ Δ Θ, d'.height ≤ d.height :=
  mapH d (.of_le hC.tree) hC.sd hΔ hΘ (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC)
    (fun y hy => ⟨y, hy, Hyp.Moved.self y⟩) (fun y hy => ⟨y, hy, Hyp.Moved.self y⟩)

/-! ## The statement -/

/-- ⭐**Cut on `x`**, for derivations whose heights add up to at most `m`. -/
def CutStmt (x : Hyp σ) (m : ℕ) : Prop :=
  ∀ {C : Ctx} {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der σ false C Δ₁ Θ₁)
    (d₂ : Der σ false C Δ₂ Θ₂), d₁.height + d₂.height ≤ m → x.1.In C → HypsIn Δ C →
    HypsIn Θ C → Δ₁ ⊆ Δ → SubX x Θ₁ Θ → SubX x Δ₂ Δ → Θ₂ ⊆ Θ → Nonempty (Der σ false C Δ Θ)

/-! ## Up the left derivation -/

/-- The cut goes up into the left derivation, when its last rule does not act on `x` on the
    right. -/
theorem permR {x : Hyp σ} {m : ℕ} (ih : ∀ m' < m, CutStmt x m') {C : Ctx}
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der σ false C Δ₁ Θ₁) (d₂ : Der σ false C Δ₂ Θ₂)
    (hm : d₁.height + d₂.height ≤ m) (h₁ : d₁.lastR ≠ some x) (hx : x.1.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ) (s₂ : SubX x Δ₂ Δ)
    (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  have hΔ₂ : HypsIn Δ₂ C := s₂.hypsIn hx hΔ
  have hΘ₂ : HypsIn Θ₂ C := fun y hy => hΘ y (t₂ hy)
  have ne : ∀ {y : Hyp σ}, d₁.lastR = some y → y ≠ x := fun e e' => h₁ (by rw [e, e'])
  cases d₁ with
  | ax hat hl hr e => exact ⟨.ax hat (s₁ hl) (t₁.mem hr (ne rfl)) e⟩
  | botL hl => exact ⟨.botL (s₁ hl)⟩
  | topR hr => exact ⟨.topR (t₁.mem hr (ne rfl))⟩
  | @andL _ Γ _ _ φ ψ h d =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨d'⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons hy (HypsIn.cons hy hΔ)) hΘ
        (List.cons_subset_cons _ (List.cons_subset_cons _ s₁)) t₁
        ((s₂.mono (List.subset_cons_self _ _)).mono (List.subset_cons_self _ _)) t₂
      exact ⟨.andL (s₁ h) d'⟩
  | @andR _ Γ _ _ φ ψ h d d' =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons hy hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      obtain ⟨e'⟩ := ih _ (by simp only [Der.height] at hm; omega) d' d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons hy hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.andR h' e e'⟩
  | @orL _ Γ _ _ φ ψ h d d' =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (HypsIn.cons hy hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      obtain ⟨e'⟩ := ih _ (by simp only [Der.height] at hm; omega) d' d₂ le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons hy hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.orL (s₁ h) e e'⟩
  | @orR _ Γ _ _ φ ψ h d =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons hy (HypsIn.cons hy hΘ)) s₁
        ((t₁.cons _).cons _) s₂
        ((t₂.trans (List.subset_cons_self _ _)).trans (List.subset_cons_self _ _))
      exact ⟨.orR h' e⟩
  | @impL _ Γ _ _ φ ψ h d d' =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons hy hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      obtain ⟨e'⟩ := ih _ (by simp only [Der.height] at hm; omega) d' d₂ le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons hy hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.impL (s₁ h) e e'⟩
  | @impR _ Γ _ _ φ ψ h d =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (Θ := ⟨Γ, ψ⟩ :: Θ)
        (HypsIn.cons hy hΔ) (HypsIn.cons hy hΘ) (List.cons_subset_cons _ s₁) (t₁.cons _)
        (s₂.mono (List.subset_cons_self _ _)) (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.impR h' e⟩
  | @allL _ Γ _ _ i hi T φ h hx' t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ.on C hx', (φ.move ((Ctx.inc_on hx').moves.bindAt hi T)).instAt t⟩ :: Δ)
        (HypsIn.cons (Proof.on_in _ hx') hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.allL (s₁ h) hx' t e⟩
  | @allR _ Γ _ _ i hi T φ h hx' d =>
      have h' := t₁.mem h (ne rfl)
      have hC : C.In ((Γ.on C hx').addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx').le_addEntryAt i _).view.tree, ((Γ.on C hx').le_addEntryAt i _).sd⟩
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.allR h' hx' e⟩
  | @exL _ Γ _ _ i hi T φ h hx' d =>
      have hC : C.In ((Γ.on C hx').addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx').le_addEntryAt i _).view.tree, ((Γ.on C hx').le_addEntryAt i _).sd⟩
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.exL (s₁ h) hx' e⟩
  | @exR _ Γ _ _ i hi T φ h hx' t d =>
      have h' := t₁.mem h (ne rfl)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ.on C hx', (φ.move ((Ctx.inc_on hx').moves.bindAt hi T)).instAt t⟩ :: Θ)
        (HypsIn.cons (Proof.on_in _ hx') hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.exR h' hx' t e⟩
  | @refl _ Γ _ _ hx' t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ.on C hx', .eq t t⟩ :: Δ)
        (HypsIn.cons (Proof.on_in _ hx') hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.refl hx' t e⟩
  | @repl _ Γ _ _ hx' φ hφ s t _ _ he ha hee haa d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ.on C hx', φ.inst t⟩ :: Δ)
        (HypsIn.cons (Proof.on_in _ hx') hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.repl hx' hφ s t (s₁ he) (s₁ ha) hee haa e⟩
  | @boxR _ Γ _ _ φ h hx' d =>
      have h' := t₁.mem h (ne rfl)
      have hC : C.In (Γ.on C hx').push := ⟨(Γ.on C hx').toView.tree_push false, rfl⟩
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.boxR h' hx' e⟩
  | @boxL _ Γ _ _ φ h hx' l ha d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨(Γ.on C hx').go l ha, φ.goto (Ctx.inc_on hx') ha (C.thawed l ha.has.2)⟩ :: Δ)
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.boxL (s₁ h) hx' ha e⟩
  | @upL _ Γ _ _ hh φ h d =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ.down hh, φ⟩ :: Δ)
        (HypsIn.cons ⟨hy.tree, hy.sd⟩ hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.upL hh (s₁ h) e⟩
  | @upR _ Γ _ _ hh φ h d =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ.down hh, φ⟩ :: Θ)
        (HypsIn.cons ⟨hy.tree, hy.sd⟩ hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.upR hh h' e⟩
  | @optL _ Γ _ _ y hy φ h hx' hy' d =>
      have hC : C.In ((Γ.on C hx').openW _ hy') :=
        ⟨((Γ.on C hx').le_openW _ hy').view.tree, ((Γ.on C hx').le_openW _ hy').sd⟩
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.optL (s₁ h) hx' hy' e⟩
  | @optR _ Γ _ _ y hy φ h hx' hy' ho d =>
      have h' := t₁.mem h (ne rfl)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ.on C hx', (φ.move ((Ctx.inc_on hx').moves.openW y hy hy')).mono
          (Ctx.openW_le hy' ho)⟩ :: Θ)
        (HypsIn.cons (Proof.on_in _ hx') hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.optR h' hx' hy' ho e⟩
  | @serial _ _ _ hD p hp d =>
      have hC : C.In (C.grow _ hp) := (Ctx.inc_grow C _ hp).in
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC) s₁ t₁ s₂ t₂
      exact ⟨.serial hD hp e⟩
  | @cover _ _ _ p q T U hp c hq n d =>
      have hC : C.In ((C.lone _ hp).addEntry (.decl T)) :=
        ⟨((C.lone _ hp).le_addEntry _).view.tree, ((C.lone _ hp).le_addEntry _).sd⟩
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.cover hp c hq n e⟩
  | cut hk => exact absurd hk (by decide)

/-! ## Up the right derivation -/

/-- The cut goes up into the right derivation, when its last rule does not act on `x` on the
    left and `x` is not an atom. -/
theorem permL {x : Hyp σ} {m : ℕ} (ih : ∀ m' < m, CutStmt x m') {C : Ctx}
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der σ false C Δ₁ Θ₁) (d₂ : Der σ false C Δ₂ Θ₂)
    (hm : d₁.height + d₂.height ≤ m) (h₂ : d₂.lastL ≠ some x) (hna : ¬ x.2.IsAtom)
    (hx : x.1.In C) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ)
    (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  have hΔ₁ : HypsIn Δ₁ C := fun y hy => hΔ y (s₁ hy)
  have hΘ₁ : HypsIn Θ₁ C := t₁.hypsIn hx hΘ
  have ne : ∀ {y : Hyp σ}, d₂.lastL = some y → y ≠ x := fun e e' => h₂ (by rw [e, e'])
  have ss : ∀ a : Hyp σ, Θ ⊆ a :: Θ := fun _ => List.subset_cons_self _ _
  have sd : ∀ a : Hyp σ, Δ ⊆ a :: Δ := fun _ => List.subset_cons_self _ _
  cases d₂ with
  | ax hat hl hr e => exact ⟨.ax hat (s₂.mem hl (ne rfl)) (t₂ hr) e⟩
  | botL hl => exact ⟨.botL (s₂.mem hl (ne rfl))⟩
  | topR hr => exact ⟨.topR (t₂ hr)⟩
  | @andL _ Γ _ _ φ ψ h d =>
      have h' := s₂.mem h (ne rfl)
      have hy := hΔ _ h'
      obtain ⟨d'⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons hy (HypsIn.cons hy hΔ)) hΘ
        (s₁.trans (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        t₁ ((s₂.cons _).cons _) t₂
      exact ⟨.andL h' d'⟩
  | @andR _ Γ _ _ φ ψ h d d' =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons hy hΘ) s₁ (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      obtain ⟨e'⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d' le_rfl hx hΔ
        (Θ := ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons hy hΘ) s₁ (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.andR (t₂ h) e e'⟩
  | @orL _ Γ _ _ φ ψ h d d' =>
      have h' := s₂.mem h (ne rfl)
      have hy := hΔ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (HypsIn.cons hy hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      obtain ⟨e'⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d' le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons hy hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.orL h' e e'⟩
  | @orR _ Γ _ _ φ ψ h d =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons hy (HypsIn.cons hy hΘ)) s₁
        (t₁.mono (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        s₂ (List.cons_subset_cons _ (List.cons_subset_cons _ t₂))
      exact ⟨.orR (t₂ h) e⟩
  | @impL _ Γ _ _ φ ψ h d d' =>
      have h' := s₂.mem h (ne rfl)
      have hy := hΔ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons hy hΘ) s₁ (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      obtain ⟨e'⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d' le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons hy hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.impL h' e e'⟩
  | @impR _ Γ _ _ φ ψ h d =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (Θ := ⟨Γ, ψ⟩ :: Θ)
        (HypsIn.cons hy hΔ) (HypsIn.cons hy hΘ) (s₁.trans (sd _)) (t₁.mono (ss _)) (s₂.cons _)
        (List.cons_subset_cons _ t₂)
      exact ⟨.impR (t₂ h) e⟩
  | @allL _ Γ _ _ i hi T φ h hx' t d =>
      have h' := s₂.mem h (ne rfl)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ.on C hx', (φ.move ((Ctx.inc_on hx').moves.bindAt hi T)).instAt t⟩ :: Δ)
        (HypsIn.cons (Proof.on_in _ hx') hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.allL h' hx' t e⟩
  | @allR _ Γ _ _ i hi T φ h hx' d =>
      have hC : C.In ((Γ.on C hx').addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx').le_addEntryAt i _).view.tree, ((Γ.on C hx').le_addEntryAt i _).sd⟩
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.mono (ss _)) s₂
        (List.cons_subset_cons _ t₂)
      exact ⟨.allR (t₂ h) hx' e⟩
  | @exL _ Γ _ _ i hi T φ h hx' d =>
      have h' := s₂.mem h (ne rfl)
      have hC : C.In ((Γ.on C hx').addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx').le_addEntryAt i _).view.tree, ((Γ.on C hx').le_addEntryAt i _).sd⟩
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.exL h' hx' e⟩
  | @exR _ Γ _ _ i hi T φ h hx' t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ.on C hx', (φ.move ((Ctx.inc_on hx').moves.bindAt hi T)).instAt t⟩ :: Θ)
        (HypsIn.cons (Proof.on_in _ hx') hΘ) s₁ (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.exR (t₂ h) hx' t e⟩
  | @refl _ Γ _ _ hx' t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ.on C hx', .eq t t⟩ :: Δ)
        (HypsIn.cons (Proof.on_in _ hx') hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.refl hx' t e⟩
  | @repl _ Γ _ _ hx' φ hφ s t _ _ he ha hee haa d =>
      have he' := s₂.mem he fun e => hna (e ▸ (Hyp.Equiv.isAtom hee).mpr trivial)
      have ha' := s₂.mem ha fun e => hna (e ▸ (Hyp.Equiv.isAtom haa).mpr (hφ.subst _))
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ.on C hx', φ.inst t⟩ :: Δ)
        (HypsIn.cons (Proof.on_in _ hx') hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.repl hx' hφ s t he' ha' hee haa e⟩
  | @boxR _ Γ _ _ φ h hx' d =>
      have hC : C.In (Γ.on C hx').push := ⟨(Γ.on C hx').toView.tree_push false, rfl⟩
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.mono (ss _)) s₂
        (List.cons_subset_cons _ t₂)
      exact ⟨.boxR (t₂ h) hx' e⟩
  | @boxL _ Γ _ _ φ h hx' l ha d =>
      have h' := s₂.mem h (ne rfl)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨(Γ.on C hx').go l ha, φ.goto (Ctx.inc_on hx') ha (C.thawed l ha.has.2)⟩ :: Δ)
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.boxL h' hx' ha e⟩
  | @upL _ Γ _ _ hh φ h d =>
      have h' := s₂.mem h (ne rfl)
      have hy := hΔ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ.down hh, φ⟩ :: Δ)
        (HypsIn.cons ⟨hy.tree, hy.sd⟩ hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.upL hh h' e⟩
  | @upR _ Γ _ _ hh φ h d =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ.down hh, φ⟩ :: Θ)
        (HypsIn.cons ⟨hy.tree, hy.sd⟩ hΘ) s₁ (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.upR hh (t₂ h) e⟩
  | @optL _ Γ _ _ y hy φ h hx' hy' d =>
      have h' := s₂.mem h (ne rfl)
      have hC : C.In ((Γ.on C hx').openW _ hy') :=
        ⟨((Γ.on C hx').le_openW _ hy').view.tree, ((Γ.on C hx').le_openW _ hy').sd⟩
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.optL h' hx' hy' e⟩
  | @optR _ Γ _ _ y hy φ h hx' hy' ho d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ.on C hx', (φ.move ((Ctx.inc_on hx').moves.openW y hy hy')).mono
          (Ctx.openW_le hy' ho)⟩ :: Θ)
        (HypsIn.cons (Proof.on_in _ hx') hΘ) s₁ (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.optR (t₂ h) hx' hy' ho e⟩
  | @serial _ _ _ hD p hp d =>
      have hC : C.In (C.grow _ hp) := (Ctx.inc_grow C _ hp).in
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC) s₁ t₁ s₂ t₂
      exact ⟨.serial hD hp e⟩
  | @cover _ _ _ p q T U hp c hq n d =>
      have hC : C.In ((C.lone _ hp).addEntry (.decl T)) :=
        ⟨((C.lone _ hp).le_addEntry _).view.tree, ((C.lone _ hp).le_addEntry _).sd⟩
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.cover hp c hq n e⟩
  | cut hk => exact absurd hk (by decide)

/-! ## Both rules act on the cut hypothesis -/

section prin

variable {m : ℕ} {C : Ctx} {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}

/-- Two steps down a list. -/
theorem sub_two {a b : Hyp σ} {L : List (Hyp σ)} : L ⊆ a :: b :: L :=
  fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem prinAnd {Γ : Ctx} {φ ψ : WFF σ Γ} (ihx : ∀ m' < m, CutStmt ⟨Γ, φ.and ψ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (φ.and ψ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, φ.and ψ⟩ ∈ Θ₁) (a : Der σ false C Δ₁ (⟨Γ, φ⟩ :: Θ₁))
    (b : Der σ false C Δ₁ (⟨Γ, ψ⟩ :: Θ₁)) (h' : ⟨Γ, φ.and ψ⟩ ∈ Δ₂)
    (c : Der σ false C (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ₂) Θ₂)
    (hm : (Der.andR h a b).height + (Der.andL h' c).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, φ.and ψ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, φ.and ψ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  obtain ⟨e₁⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) a (Der.andL h' c) le_rfl hx hΔ
      (Θ := ⟨Γ, φ⟩ :: Θ)
    (HypsIn.cons hx hΘ) s₁ (t₁.cons _) s₂ (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨e₂⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) b (Der.andL h' c) le_rfl hx hΔ
      (Θ := ⟨Γ, ψ⟩ :: Θ)
    (HypsIn.cons hx hΘ) s₁ (t₁.cons _) s₂ (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.andR h a b) c le_rfl hx
      (Δ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ)
    (HypsIn.cons hx (HypsIn.cons hx hΔ)) hΘ (s₁.trans sub_two) t₁ ((s₂.cons _).cons _) t₂
  have hsz : φ.sz < (φ.and ψ).sz ∧ ψ.sz < (φ.and ψ).sz := by simp only [WFF.sz]; omega
  obtain ⟨g⟩ := ihs ⟨Γ, φ⟩ hsz.1 _ e₁ f le_rfl hx (HypsIn.cons hx hΔ) hΘ
    (List.subset_cons_self _ _) SubX.head SubX.head (List.Subset.refl _)
  exact ihs ⟨Γ, ψ⟩ hsz.2 _ e₂ g le_rfl hx hΔ hΘ (List.Subset.refl _) SubX.head SubX.head
    (List.Subset.refl _)

theorem prinOr {Γ : Ctx} {φ ψ : WFF σ Γ} (ihx : ∀ m' < m, CutStmt ⟨Γ, φ.or ψ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (φ.or ψ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, φ.or ψ⟩ ∈ Θ₁) (a : Der σ false C Δ₁ (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ₁))
    (h' : ⟨Γ, φ.or ψ⟩ ∈ Δ₂) (c₁ : Der σ false C (⟨Γ, φ⟩ :: Δ₂) Θ₂)
    (c₂ : Der σ false C (⟨Γ, ψ⟩ :: Δ₂) Θ₂)
    (hm : (Der.orR h a).height + (Der.orL h' c₁ c₂).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, φ.or ψ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, φ.or ψ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  obtain ⟨e⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) a (Der.orL h' c₁ c₂) le_rfl hx hΔ
    (Θ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons hx (HypsIn.cons hx hΘ)) s₁ ((t₁.cons _).cons _) s₂
    (t₂.trans sub_two)
  obtain ⟨f₁⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.orR h a) c₁ le_rfl hx
      (Δ := ⟨Γ, φ⟩ :: Δ)
    (HypsIn.cons hx hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  obtain ⟨f₂⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.orR h a) c₂ le_rfl hx
      (Δ := ⟨Γ, ψ⟩ :: Δ)
    (HypsIn.cons hx hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  have hsz : φ.sz < (φ.or ψ).sz ∧ ψ.sz < (φ.or ψ).sz := by simp only [WFF.sz]; omega
  obtain ⟨g⟩ := ihs ⟨Γ, φ⟩ hsz.1 _ e f₁ le_rfl hx hΔ (HypsIn.cons hx hΘ)
    (List.Subset.refl _) SubX.head SubX.head (List.subset_cons_self _ _)
  exact ihs ⟨Γ, ψ⟩ hsz.2 _ g f₂ le_rfl hx hΔ hΘ (List.Subset.refl _) SubX.head SubX.head
    (List.Subset.refl _)

theorem prinImp {Γ : Ctx} {φ ψ : WFF σ Γ} (ihx : ∀ m' < m, CutStmt ⟨Γ, φ.imp ψ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (φ.imp ψ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ₁) (a : Der σ false C (⟨Γ, φ⟩ :: Δ₁) (⟨Γ, ψ⟩ :: Θ₁))
    (h' : ⟨Γ, φ.imp ψ⟩ ∈ Δ₂) (c₁ : Der σ false C Δ₂ (⟨Γ, φ⟩ :: Θ₂))
    (c₂ : Der σ false C (⟨Γ, ψ⟩ :: Δ₂) Θ₂)
    (hm : (Der.impR h a).height + (Der.impL h' c₁ c₂).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, φ.imp ψ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, φ.imp ψ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  obtain ⟨e⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) a (Der.impL h' c₁ c₂) le_rfl hx
      (Δ := ⟨Γ, φ⟩ :: Δ)
    (Θ := ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons hx hΔ) (HypsIn.cons hx hΘ) (List.cons_subset_cons _ s₁)
    (t₁.cons _) (s₂.mono (List.subset_cons_self _ _)) (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f₁⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.impR h a) c₁ le_rfl hx hΔ
      (Θ := ⟨Γ, φ⟩ :: Θ)
    (HypsIn.cons hx hΘ) s₁ (t₁.mono (List.subset_cons_self _ _)) s₂ (List.cons_subset_cons _ t₂)
  obtain ⟨f₂⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.impR h a) c₂ le_rfl hx
      (Δ := ⟨Γ, ψ⟩ :: Δ)
    (HypsIn.cons hx hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  have hsz : φ.sz < (φ.imp ψ).sz ∧ ψ.sz < (φ.imp ψ).sz := by simp only [WFF.sz]; omega
  obtain ⟨g⟩ := ihs ⟨Γ, φ⟩ hsz.1 _ f₁ e le_rfl hx hΔ (HypsIn.cons hx hΘ)
    (List.Subset.refl _) SubX.head' SubX.head (List.Subset.refl _)
  exact ihs ⟨Γ, ψ⟩ hsz.2 _ g f₂ le_rfl hx hΔ hΘ (List.Subset.refl _) SubX.head SubX.head
    (List.Subset.refl _)

theorem prinUp {Γ : Ctx} {hh : Γ.past ≠ []} {φ : WFF σ (Γ.down hh)}
    (ihx : ∀ m' < m, CutStmt ⟨Γ, .up hh φ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (WFF.up hh φ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, .up hh φ⟩ ∈ Θ₁) (a : Der σ false C Δ₁ (⟨Γ.down hh, φ⟩ :: Θ₁))
    (h' : ⟨Γ, .up hh φ⟩ ∈ Δ₂) (c : Der σ false C (⟨Γ.down hh, φ⟩ :: Δ₂) Θ₂)
    (hm : (Der.upR hh h a).height + (Der.upL hh h' c).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, .up hh φ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, .up hh φ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  have hd : (Γ.down hh).In C := ⟨hx.tree, hx.sd⟩
  obtain ⟨e⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) a (Der.upL hh h' c) le_rfl hx hΔ
      (Θ := ⟨Γ.down hh, φ⟩ :: Θ)
    (HypsIn.cons hd hΘ) s₁ (t₁.cons _) s₂ (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.upR hh h a) c le_rfl hx
      (Δ := ⟨Γ.down hh, φ⟩ :: Δ)
    (HypsIn.cons hd hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  exact ihs ⟨Γ.down hh, φ⟩ (by simp only [WFF.sz]; omega) _ e f le_rfl hd hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

/-- The side hypotheses are their own images when the fresh root is sent to a term. -/
theorem Hyps.Subst.fresh {C Γ : Ctx} (hx : Γ.In C) {e : SubE σ} {L : List (Hyp σ)}
    (hL : HypsIn L C) : Hyps.Subst (Subst.id.set (Γ.on C hx).toView.newRoot e) L L :=
  fun y hy => ⟨y, hy, Hyp.Subst.self y fun r hr => by
    have hne : r ≠ (Γ.on C hx).toView.newRoot := fun e' => (Γ.on C hx).toView.not_typed_newRoot
      (by obtain ⟨z, hz⟩ := hr; exact e' ▸ ⟨z, (hL y hy).tree.entry hz⟩)
    rw [Subst.set_ne hne]; rfl⟩

theorem Hyps.Subst.freshAt {C Γ : Ctx} (hx : Γ.In C) (i : ℕ) {e : SubE σ} {L : List (Hyp σ)}
    (hL : HypsIn L C) : Hyps.Subst (Subst.id.set ((Γ.on C hx).nodeView i).newRoot e) L L :=
  fun y hy => ⟨y, hy, Hyp.Subst.self y fun r hr => by
    have hne : r ≠ ((Γ.on C hx).nodeView i).newRoot := fun e' =>
      ((Γ.on C hx).nodeView i).not_typed_newRoot
        (by obtain ⟨z, hz⟩ := hr; exact e' ▸ ⟨z, (hL y hy).tree.entry hz⟩)
    rw [Subst.set_ne hne]; rfl⟩

theorem prinAll {Γ : Ctx} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
    {φ : WFF σ (Γ.bindAt i T)}
    (ihx : ∀ m' < m, CutStmt ⟨Γ, .allAt i hi T φ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (WFF.allAt i hi T φ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, .allAt i hi T φ⟩ ∈ Θ₁) (hx₁ : Γ.In C)
    (a : Der σ false ((Γ.on C hx₁).addEntryAt i (.decl T)) Δ₁
      (⟨_, (φ.move ((Ctx.inc_on hx₁).moves.bindAt hi T)).instFreshAt⟩ :: Θ₁))
    (h' : ⟨Γ, .allAt i hi T φ⟩ ∈ Δ₂) (hx₂ : Γ.In C) (t : Term σ ((Γ.on C hx₂).nodeView i) T)
    (c : Der σ false C
      (⟨Γ.on C hx₂, (φ.move ((Ctx.inc_on hx₂).moves.bindAt hi T)).instAt t⟩ :: Δ₂) Θ₂)
    (hm : (Der.allR h hx₁ a).height + (Der.allL h' hx₂ t c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, .allAt i hi T φ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, .allAt i hi T φ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  have hΔ₂ : HypsIn Δ₂ C := s₂.hypsIn hx₁ hΔ
  have hΘ₂ : HypsIn Θ₂ C := fun y hy => hΘ y (t₂ hy)
  have hC : C.In ((Γ.on C hx₁).addEntryAt i (.decl T)) :=
    ⟨((Γ.on C hx₁).le_addEntryAt i _).view.tree, ((Γ.on C hx₁).le_addEntryAt i _).sd⟩
  have ho := Proof.on_in Γ hx₂
  obtain ⟨d₂', hd⟩ := liftH (Der.allL h' hx₂ t c) hC hΔ₂ hΘ₂
  obtain ⟨e⟩ := ihx _ (by simp only [Der.height] at hm hd ⊢; omega) a d₂' le_rfl (hx₁.trans hC)
    (HypsIn.mono hΔ hC) (Θ := ⟨_, (φ.move ((Ctx.inc_on hx₁).moves.bindAt hi T)).instFreshAt⟩ :: Θ)
    (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.allR h hx₁ a) c le_rfl hx₁
    (Δ := ⟨Γ.on C hx₂, (φ.move ((Ctx.inc_on hx₂).moves.bindAt hi T)).instAt t⟩ :: Δ)
    (HypsIn.cons ho hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  obtain ⟨e', -⟩ := substH (C' := C) e (Subst.OnC.freshAt (Γ₀ := Γ.on C hx₁) (i := i) t).view.ok rfl
    (Ctx.sd_addEntryAt _ _ _) (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC))
    hΔ (HypsIn.cons ho hΘ) (Hyps.Subst.freshAt hx₁ i hΔ)
    (Hyps.Subst.cons (.of (Subst.OnC.freshAt (Γ₀ := Γ.on C hx₁) (i := i) t) rfl
      (WFF.instFreshAt_subst_set (Γ₀ := Γ.on C hx₁) hi _ t _).symm)
      (Hyps.Subst.freshAt hx₁ i hΘ))
  exact ihs _ (by simp only [WFF.sz_instAt, WFF.sz_move, WFF.sz]; omega) _ e' f le_rfl ho hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

theorem prinEx {Γ : Ctx} {i : ℕ} {hi : i ≤ Γ.past.length} {T : VarType}
    {φ : WFF σ (Γ.bindAt i T)}
    (ihx : ∀ m' < m, CutStmt ⟨Γ, .exAt i hi T φ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (WFF.exAt i hi T φ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, .exAt i hi T φ⟩ ∈ Θ₁) (hx₁ : Γ.In C) (t : Term σ ((Γ.on C hx₁).nodeView i) T)
    (a : Der σ false C Δ₁
      (⟨Γ.on C hx₁, (φ.move ((Ctx.inc_on hx₁).moves.bindAt hi T)).instAt t⟩ :: Θ₁))
    (h' : ⟨Γ, .exAt i hi T φ⟩ ∈ Δ₂) (hx₂ : Γ.In C)
    (c : Der σ false ((Γ.on C hx₂).addEntryAt i (.decl T))
      (⟨_, (φ.move ((Ctx.inc_on hx₂).moves.bindAt hi T)).instFreshAt⟩ :: Δ₂) Θ₂)
    (hm : (Der.exR h hx₁ t a).height + (Der.exL h' hx₂ c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, .exAt i hi T φ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, .exAt i hi T φ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  have hΔ₁ : HypsIn Δ₁ C := fun y hy => hΔ y (s₁ hy)
  have hΘ₁ : HypsIn Θ₁ C := t₁.hypsIn hx₁ hΘ
  have hC : C.In ((Γ.on C hx₂).addEntryAt i (.decl T)) :=
    ⟨((Γ.on C hx₂).le_addEntryAt i _).view.tree, ((Γ.on C hx₂).le_addEntryAt i _).sd⟩
  have ho := Proof.on_in Γ hx₁
  obtain ⟨d₁', hd⟩ := liftH (Der.exR h hx₁ t a) hC hΔ₁ hΘ₁
  obtain ⟨e⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) a (Der.exL h' hx₂ c) le_rfl hx₁
    hΔ (Θ := ⟨Γ.on C hx₁, (φ.move ((Ctx.inc_on hx₁).moves.bindAt hi T)).instAt t⟩ :: Θ)
    (HypsIn.cons ho hΘ) s₁ (t₁.cons _) s₂ (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.height] at hm hd ⊢; omega) d₁' c le_rfl (hx₁.trans hC)
    (Δ := ⟨_, (φ.move ((Ctx.inc_on hx₂).moves.bindAt hi T)).instFreshAt⟩ :: Δ)
    (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
    (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  obtain ⟨f', -⟩ := substH (C' := C) f (Subst.OnC.freshAt (Γ₀ := Γ.on C hx₂) (i := i) t).view.ok rfl
    (Ctx.sd_addEntryAt _ _ _) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
    (HypsIn.cons ho hΔ) hΘ
    (Hyps.Subst.cons (.of (Subst.OnC.freshAt (Γ₀ := Γ.on C hx₂) (i := i) t) rfl
      (WFF.instFreshAt_subst_set (Γ₀ := Γ.on C hx₂) hi _ t _).symm)
      (Hyps.Subst.freshAt hx₂ i hΔ))
    (Hyps.Subst.freshAt hx₂ i hΘ)
  exact ihs _ (by simp only [WFF.sz_instAt, WFF.sz_move, WFF.sz]; omega) _ e f' le_rfl ho hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

/-- Every hypothesis its own image, along the identity. -/
theorem Hyps.Moved.self (L : List (Hyp σ)) : Hyps.Moved (fun p => p) (fun r => r.name) L L :=
  fun y hy => ⟨y, hy, Hyp.Moved.self y⟩

theorem prinBox {Γ : Ctx} {φ : WFF σ Γ.push}
    (ihx : ∀ m' < m, CutStmt ⟨Γ, .box φ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (WFF.box φ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, .box φ⟩ ∈ Θ₁) (hx₁ : Γ.In C)
    (a : Der σ false (Γ.on C hx₁).push Δ₁ (⟨_, φ.move ((Ctx.inc_on hx₁).moves.push)⟩ :: Θ₁))
    (h' : ⟨Γ, .box φ⟩ ∈ Δ₂) (hx₂ : Γ.In C) {l : Pos} (ha : C.tree.Arrow Γ.focus l)
    (c : Der σ false C (⟨(Γ.on C hx₂).go l ha,
      φ.goto (Ctx.inc_on hx₂) ha (C.thawed l ha.has.2)⟩ :: Δ₂) Θ₂)
    (hm : (Der.boxR h hx₁ a).height + (Der.boxL h' hx₂ ha c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, .box φ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, .box φ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  have hΔ₂ : HypsIn Δ₂ C := s₂.hypsIn hx₁ hΔ
  have hΘ₂ : HypsIn Θ₂ C := fun y hy => hΘ y (t₂ hy)
  have hC : C.In (Γ.on C hx₁).push := ⟨(Γ.on C hx₁).toView.tree_push false, rfl⟩
  have hL : ((Γ.on C hx₂).go l ha).In C := ⟨Tree.Le.refl _, rfl⟩
  obtain ⟨d₂', hd⟩ := liftH (Der.boxL h' hx₂ ha c) hC hΔ₂ hΘ₂
  obtain ⟨e⟩ := ihx _ (by simp only [Der.height] at hm hd ⊢; omega) a d₂' le_rfl (hx₁.trans hC)
    (HypsIn.mono hΔ hC) (Θ := ⟨_, φ.move ((Ctx.inc_on hx₁).moves.push)⟩ :: Θ)
    (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) (Der.boxR h hx₁ a) c le_rfl hx₁
    (Δ := ⟨(Γ.on C hx₂).go l ha, φ.goto (Ctx.inc_on hx₂) ha (C.thawed l ha.has.2)⟩ :: Δ)
    (HypsIn.cons hL hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  -- the new branch grafted onto the move
  have P := Ctx.push_moves (Ctx.Inc.refl (Γ.on C hx₁)) (l := l) ha (C.thawed l ha.has.2)
  have fix : ∀ p, C.tree.Has p → p = upd (fun p => p) (Γ.on C hx₁).new l p := fun p hp =>
    (upd_ne (ρ := fun p => p) (b := l) ((Γ.on C hx₁).ne_new hp)).symm
  have hp : ((Γ.on C hx₂).go l ha).past =
      ((Γ.on C hx₁).push.past).map (upd (fun p => p) (Γ.on C hx₁).new l) := by
    change Γ.focus :: Γ.past = (Γ.focus :: Γ.past).map _
    rw [List.map_cons, ← fix _ (hx₁.tree.sk.has _ Γ.here),
      List.map_congr_left fun q hq => (fix q (hx₁.tree.sk.has _ (Γ.visited q hq))).symm,
      List.map_id']
  have eφ : φ.goto (Ctx.inc_on hx₂) ha (C.thawed l ha.has.2) =
      (φ.move ((Ctx.inc_on hx₁).moves.push)).move P := by
    unfold WFF.goto
    refine (WFF.move_move₂ φ ((Ctx.inc_on hx₁).moves.push) P
      (Ctx.push_moves (Ctx.inc_on hx₂) ha (C.thawed l ha.has.2)) (fun p hp => ?_)
      fun _ _ => rfl).symm
    rcases Tree.has_add hp with rfl | hp
    · rw [upd_self, upd_self, upd_self]
    · rw [upd_ne (Γ.ne_new hp), upd_ne ((Γ.on C hx₁).ne_new (hx₁.tree.sk.has _ hp)),
        upd_ne (Γ.ne_new hp)]
  obtain ⟨e', -⟩ := mapH (C' := C) e P.view.tree P.sd (HypsIn.mono hΔ hC)
    (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC)) hΔ (HypsIn.cons hL hΘ)
    ((Hyps.Moved.self Δ).congr_pos hΔ fix)
    (Hyps.Moved.cons (.of P hp eφ) ((Hyps.Moved.self Θ).congr_pos hΘ fix))
  exact ihs _ (by unfold WFF.goto; simp only [WFF.sz_move, WFF.sz]; omega) _ e' f le_rfl hL hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

theorem prinOpt {Γ : Ctx} {y : VarSymb} {hy : ∃ X, Γ.Wit y X} {φ : WFF σ (Γ.openW y hy)}
    (ihx : ∀ m' < m, CutStmt ⟨Γ, .optx y hy φ⟩ m')
    (ihs : ∀ z : Hyp σ, z.2.sz < (WFF.optx y hy φ).sz → ∀ m, CutStmt z m)
    (h : ⟨Γ, .optx y hy φ⟩ ∈ Θ₁) (hx₁ : Γ.In C)
    (hy₁ : ∃ X, (Γ.on C hx₁).Wit (y.move fun p => p) X)
    (ho : (Γ.on C hx₁).tree.Opened (y.move fun p => p))
    (a : Der σ false C Δ₁ (⟨Γ.on C hx₁, (φ.move ((Ctx.inc_on hx₁).moves.openW y hy hy₁)).mono
      (Ctx.openW_le hy₁ ho)⟩ :: Θ₁))
    (h' : ⟨Γ, .optx y hy φ⟩ ∈ Δ₂) (hx₂ : Γ.In C)
    (hy₂ : ∃ X, (Γ.on C hx₂).Wit (y.move fun p => p) X)
    (c : Der σ false ((Γ.on C hx₂).openW _ hy₂)
      (⟨_, φ.move ((Ctx.inc_on hx₂).moves.openW y hy hy₂)⟩ :: Δ₂) Θ₂)
    (hm : (Der.optR h hx₁ hy₁ ho a).height + (Der.optL h' hx₂ hy₂ c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, .optx y hy φ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, .optx y hy φ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  have hΔ₁ : HypsIn Δ₁ C := fun z hz => hΔ z (s₁ hz)
  have hΘ₁ : HypsIn Θ₁ C := t₁.hypsIn hx₁ hΘ
  have hC : C.In ((Γ.on C hx₂).openW _ hy₂) :=
    ⟨((Γ.on C hx₂).le_openW _ hy₂).view.tree, ((Γ.on C hx₂).le_openW _ hy₂).sd⟩
  have ho₁ := Proof.on_in Γ hx₁
  obtain ⟨d₁', hd⟩ := liftH (Der.optR h hx₁ hy₁ ho a) hC hΔ₁ hΘ₁
  obtain ⟨e⟩ := ihx _ (by simp only [Der.height] at hm ⊢; omega) a (Der.optL h' hx₂ hy₂ c) le_rfl
    hx₁ hΔ (Θ := ⟨Γ.on C hx₁, (φ.move ((Ctx.inc_on hx₁).moves.openW y hy hy₁)).mono
      (Ctx.openW_le hy₁ ho)⟩ :: Θ)
    (HypsIn.cons ho₁ hΘ) s₁ (t₁.cons _) s₂ (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.height] at hm hd ⊢; omega) d₁' c le_rfl (hx₁.trans hC)
    (Δ := ⟨_, φ.move ((Ctx.inc_on hx₂).moves.openW y hy hy₂)⟩ :: Δ)
    (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
    (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  -- the opened context lies in the tree already
  have hle : ((Γ.on C hx₂).openW _ hy₂).Le (Γ.on C hx₁) := Ctx.openW_le hy₂ ho
  obtain ⟨f', -⟩ := mapH (C' := C) f (.of_le hle.view.tree) hle.sd
    (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
    (HypsIn.cons ho₁ hΔ) hΘ
    (Hyps.Moved.cons (.of hle.inc.moves (List.map_id' _).symm (WFF.wk_le _ _).symm)
      (Hyps.Moved.self Δ)) (Hyps.Moved.self Θ)
  exact ihs _ (by simp only [WFF.sz_mono, WFF.sz_move, WFF.sz]; omega) _ e f' le_rfl ho₁ hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

end prin

/-! ## The cases put together -/

/-- An atomic cut hypothesis closed by `ax` on the left: the right derivation, reread. -/
theorem atomCase {x : Hyp σ} {C : Ctx} {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (d₁ : Der σ false C Δ₁ Θ₁) (d₂ : Der σ false C Δ₂ Θ₂) (h₁ : d₁.lastR = some x)
    (hat : x.2.IsAtom) (s₁ : Δ₁ ⊆ Δ) (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) :
    Nonempty (Der σ false C Δ Θ) := by
  cases d₁ with
  | ax hat' hl _ e =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      obtain ⟨d, -⟩ := rereadH d₂ (Δ' := Δ) (Θ' := Θ)
        (fun z hz => (s₂ z hz).elim (fun e' => ⟨_, s₁ hl, .inr ⟨e' ▸ hat, hat', ⟨e' ▸ e.symm⟩⟩⟩)
          fun hz => ⟨z, hz, .inl rfl⟩) fun z hz => ⟨z, t₂ hz, .inl rfl⟩
      exact ⟨d⟩
  | _ =>
      simp only [Der.lastR, Option.some.injEq, reduceCtorEq] at h₁ <;>
        (subst h₁; exact absurd hat fun h => h)

/-- Both last rules act on the cut hypothesis. -/
theorem prinCase {x : Hyp σ} {m : ℕ} (ih : ∀ m' < m, CutStmt x m')
    (ihs : ∀ y : Hyp σ, y.2.sz < x.2.sz → ∀ m, CutStmt y m) {C : Ctx}
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der σ false C Δ₁ Θ₁) (d₂ : Der σ false C Δ₂ Θ₂)
    (hm : d₁.height + d₂.height ≤ m) (h₁ : d₁.lastR = some x) (h₂ : d₂.lastL = some x)
    (hna : ¬ x.2.IsAtom) (hx : x.1.In C) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ)
    (t₁ : SubX x Θ₁ Θ) (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der σ false C Δ Θ) := by
  cases d₁ with
  | ax hat' _ _ e =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      exact absurd ((Hyp.Equiv.isAtom e).mp hat') hna
  | topR _ =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | andR h a b =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | andL h' c =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinAnd ih ihs h a b h' c hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | orR h a =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | orL h' c₁ c₂ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinOr ih ihs h a h' c₁ c₂ hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | impR h a =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | impL h' c₁ c₂ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinImp ih ihs h a h' c₁ c₂ hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | allR h hx₁ a =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | allL h' hx₂ t c =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinAll ih ihs h hx₁ a h' hx₂ t c hm hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | exR h hx₁ t a =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | exL h' hx₂ c =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinEx ih ihs h hx₁ t a h' hx₂ c hm hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | boxR h hx₁ a =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | boxL h' hx₂ ha c =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinBox ih ihs h hx₁ a h' hx₂ ha c hm hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | upR hh h a =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | upL hh' h' c =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinUp ih ihs h a h' c hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | optR h hx₁ hy₁ ho a =>
      simp only [Der.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | optL h' hx₂ hy₂ c =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinOpt ih ihs h hx₁ hy₁ ho a h' hx₂ hy₂ c hm hΔ hΘ s₁ t₁ s₂ t₂
      | ax hat'' _ _ _ =>
          simp only [Der.lastL, Option.some.injEq] at h₂
          subst h₂
          exact absurd hat'' hna
      | _ => simp only [Der.lastL, Option.some.injEq, reduceCtorEq] at h₂ <;> cases h₂
  | _ => simp only [Der.lastR, reduceCtorEq] at h₁

/-- ⭐⭐**Cut is admissible** between cut-free derivations: by induction on the cut hypothesis's
    size, then on the sum of the heights. -/
theorem cutAdm : ∀ (n : ℕ) (x : Hyp σ), x.2.sz < n → ∀ m, CutStmt x m
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, hn, m => Nat.strong_induction_on (p := fun m => CutStmt x m) m fun m ih => by
      intro _ _ _ _ _ _ _ d₁ d₂ hm hx hΔ hΘ s₁ t₁ s₂ t₂
      have ihs : ∀ y : Hyp σ, y.2.sz < x.2.sz → ∀ m, CutStmt y m := fun y hy =>
        cutAdm n y (by omega)
      by_cases h₁ : d₁.lastR = some x
      · by_cases hat : x.2.IsAtom
        · exact atomCase d₁ d₂ h₁ hat s₁ s₂ t₂
        · by_cases h₂ : d₂.lastL = some x
          · exact prinCase ih ihs d₁ d₂ hm h₁ h₂ hat hx hΔ hΘ s₁ t₁ s₂ t₂
          · exact permL ih d₁ d₂ hm h₂ hat hx hΔ hΘ s₁ t₁ s₂ t₂
      · exact permR ih d₁ d₂ hm h₁ hx hΔ hΘ s₁ t₁ s₂ t₂

/-- ⭐⭐⭐**Cut elimination**: every derivation with cut has a cut-free one. -/
theorem cutElim : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)}, Der σ true C Δ Θ → HypsIn Δ C →
    HypsIn Θ C → Nonempty (Der σ false C Δ Θ)
  | _, _, _, .ax hat hl hr e, _, _ => ⟨.ax hat hl hr e⟩
  | _, _, _, .botL hl, _, _ => ⟨.botL hl⟩
  | _, _, _, .topR hr, _, _ => ⟨.topR hr⟩
  | _, _, _, .andL h d, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d (HypsIn.cons hy (HypsIn.cons hy hΔ)) hΘ).map (.andL h)
  | _, _, _, .andR h d₁ d₂, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d₁ hΔ (HypsIn.cons hy hΘ)).elim fun e₁ =>
        (cutElim d₂ hΔ (HypsIn.cons hy hΘ)).map (.andR h e₁)
  | _, _, _, .orL h d₁ d₂, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d₁ (HypsIn.cons hy hΔ) hΘ).elim fun e₁ =>
        (cutElim d₂ (HypsIn.cons hy hΔ) hΘ).map (.orL h e₁)
  | _, _, _, .orR h d, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d hΔ (HypsIn.cons hy (HypsIn.cons hy hΘ))).map (.orR h)
  | _, _, _, .impL h d₁ d₂, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d₁ hΔ (HypsIn.cons hy hΘ)).elim fun e₁ =>
        (cutElim d₂ (HypsIn.cons hy hΔ) hΘ).map (.impL h e₁)
  | _, _, _, .impR h d, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d (HypsIn.cons hy hΔ) (HypsIn.cons hy hΘ)).map (.impR h)
  | _, _, _, .allL h hx t d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons (Proof.on_in _ hx) hΔ) hΘ).map (.allL h hx t)
  | C, _, _, @Der.allR _ _ _ _ Γ _ _ i _ T _ h hx d, hΔ, hΘ =>
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      (cutElim d (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC))).map
        (.allR h hx)
  | C, _, _, @Der.exL _ _ _ _ Γ _ _ i _ T _ h hx d, hΔ, hΘ =>
      have hC : C.In ((Γ.on C hx).addEntryAt i (.decl T)) :=
        ⟨((Γ.on C hx).le_addEntryAt i _).view.tree, ((Γ.on C hx).le_addEntryAt i _).sd⟩
      (cutElim d (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)).map
        (.exL h hx)
  | _, _, _, .exR h hx t d, hΔ, hΘ =>
      (cutElim d hΔ (HypsIn.cons (Proof.on_in _ hx) hΘ)).map (.exR h hx t)
  | _, _, _, .refl hx t d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons (Proof.on_in _ hx) hΔ) hΘ).map (.refl hx t)
  | _, _, _, .repl hx hφ s t he ha hee haa d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons (Proof.on_in _ hx) hΔ) hΘ).map (.repl hx hφ s t he ha hee haa)
  | C, _, _, @Der.boxR _ _ _ _ Γ _ _ _ h hx d, hΔ, hΘ =>
      have hC : C.In (Γ.on C hx).push := ⟨(Γ.on C hx).toView.tree_push false, rfl⟩
      (cutElim d (HypsIn.mono hΔ hC) (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΘ hC))).map
        (.boxR h hx)
  | _, _, _, .boxL h hx ha d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ hΔ) hΘ).map (.boxL h hx ha)
  | _, _, _, .upL hh h d, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d (HypsIn.cons ⟨hy.tree, hy.sd⟩ hΔ) hΘ).map (.upL hh h)
  | _, _, _, .upR hh h d, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d hΔ (HypsIn.cons ⟨hy.tree, hy.sd⟩ hΘ)).map (.upR hh h)
  | C, _, _, @Der.optL _ _ _ _ Γ _ _ _ _ _ h hx hy' d, hΔ, hΘ =>
      have hC : C.In ((Γ.on C hx).openW _ hy') :=
        ⟨((Γ.on C hx).le_openW _ hy').view.tree, ((Γ.on C hx).le_openW _ hy').sd⟩
      (cutElim d (HypsIn.cons (Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)).map
        (.optL h hx hy')
  | _, _, _, .optR h hx hy' ho d, hΔ, hΘ =>
      (cutElim d hΔ (HypsIn.cons (Proof.on_in _ hx) hΘ)).map (.optR h hx hy' ho)
  | C, _, _, .serial hD hp d, hΔ, hΘ =>
      have hC : C.In (C.grow _ hp) := (Ctx.inc_grow C _ hp).in
      (cutElim d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC)).map (.serial hD hp)
  | C, _, _, @Der.cover _ _ _ _ _ _ _ _ T _ hp c hq n d, hΔ, hΘ =>
      have hC : C.In ((C.lone _ hp).addEntry (.decl T)) :=
        ⟨((C.lone _ hp).le_addEntry _).view.tree, ((C.lone _ hp).le_addEntry _).sd⟩
      (cutElim d (HypsIn.cons ⟨Tree.Le.refl _, rfl⟩ (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)).map
        (.cover hp c hq n)
  | _, _, _, @Der.cut _ _ _ _ Γ _ _ _ hx φ d₁ d₂, hΔ, hΘ =>
      have ho := Proof.on_in Γ hx
      (cutElim d₁ hΔ (HypsIn.cons ho hΘ)).elim fun e₁ =>
        (cutElim d₂ (HypsIn.cons ho hΔ) hΘ).elim fun e₂ =>
          cutAdm (φ.sz + 1) ⟨Γ.on _ hx, φ⟩ (Nat.lt_succ_self _) _ e₁ e₂ le_rfl ho hΔ hΘ
            (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

end Der

end V13
