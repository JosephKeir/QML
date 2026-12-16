import QML.QML_v14_SeqReread

/-!
# QML v14 — cut admissibility for tree sequents

As V13's `QML_v13_SeqCut`.  A cut on a hypothesis `x` between cut-free derivations is admissible
(`Der.Raw.cutAdm`): by induction on `x`'s size, then on the sum of the heights.  The cut is stated
with
inclusions of lists (`x` may stand anywhere in the premises, and the conclusion's lists may be
larger), so weakening and exchange are built in.  When the left derivation's last rule does not
act on `x` on the right, the cut goes up into its premises (`permR`); when it does and the right
derivation's last rule does not act on `x` on the left, it goes up there (`permL`); when both act
on `x`, it is replaced by cuts on smaller formulas.

The rules that act on a reading (`∀`/`∃`, `ν`, `◇⁰`) act on `x` itself, so both last rules read
`x`, and readings are unique (`Hyp.Reads.unique`).  The principal cases:
* `∀`/`∃`: the new root sent to the term (`WFF.instEta_subst`, `Der.Raw.subst`);
* ⭐`ν`: the new branch sent along `νL`'s graft (`Ctx.nuE`, `Der.Raw.map`): simpler than V13's `□`;
* `◇⁰`: both premises at the tree with the content opened again; the cut there, then carried back
  to the tree, where the content is opened already (`Tree.Moves.openW_into`).

Classical (`by_cases` on which hypothesis a rule acts on), as V13's: cut elimination is metatheory,
outside the proof library.
-/

namespace V14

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

/-! ## Kinds of formulas, along readings -/

/-- The outermost former of a formula: `0` for atoms. -/
def WFF.kind {Γ : Ctx} : WFF σ Γ → ℕ
  | .atom _ => 0
  | .eq _ _ => 0
  | .top => 1
  | .bot => 2
  | .and _ _ => 3
  | .or _ _ => 4
  | .imp _ _ => 5
  | .all _ _ _ => 6
  | .ex _ _ _ => 7
  | .nu _ _ _ => 8
  | .goto _ _ _ => 9
  | .opn _ _ _ => 10

theorem WFF.kind_move {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (h : Γ.Moves ρ Γ' ν)
    (φ : WFF σ Γ) : (φ.move h).kind = φ.kind := by
  cases φ <;> rfl

theorem WFF.isAtom_move_iff {Γ Γ' : Ctx} {ρ : Pos → Pos} {ν : Root → Name} (h : Γ.Moves ρ Γ' ν)
    (φ : WFF σ Γ) : (φ.move h).IsAtom ↔ φ.IsAtom := by
  cases φ <;> exact Iff.rfl

namespace Hyp

variable {C : Ctx} {x y : Hyp σ}

theorem Reads.kind (r : Hyp.Reads C x y) : x.2.kind = y.2.kind := by
  obtain ⟨hx, rfl⟩ := r
  exact (WFF.kind_move _ _).symm

theorem Reads.isAtom (r : Hyp.Reads C x y) : x.2.IsAtom ↔ y.2.IsAtom := by
  obtain ⟨hx, rfl⟩ := r
  exact (WFF.isAtom_move_iff _ _).symm

theorem Reads.sz (r : Hyp.Reads C x y) : x.2.sz = y.2.sz := by
  obtain ⟨hx, rfl⟩ := r
  exact (WFF.sz_wk x.2 (Ctx.inc_on hx)).symm

theorem Same.isAtom (h : Hyp.Same C x y) : x.2.IsAtom ↔ y.2.IsAtom :=
  (Hyp.reads_on x h.hx).isAtom.trans h.reads.isAtom.symm

end Hyp

/-! ## The rule's own hypothesis on each side -/

/-- The hypothesis a derivation's last rule acts on, on the right. -/
def Der.Raw.lastR {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ → Option (Hyp σ)
  | _, _, _, .ax (y := y) _ _ _ _ => some y
  | _, _, _, .topR (Γ := Γ) _ => some ⟨Γ, .top⟩
  | _, _, _, .andR (Γ := Γ) (φ := φ) (ψ := ψ) _ _ _ => some ⟨Γ, φ.and ψ⟩
  | _, _, _, .orR (Γ := Γ) (φ := φ) (ψ := ψ) _ _ => some ⟨Γ, φ.or ψ⟩
  | _, _, _, .impR (Γ := Γ) (φ := φ) (ψ := ψ) _ _ => some ⟨Γ, φ.imp ψ⟩
  | _, _, _, .allR (x := x) _ _ _ => some x
  | _, _, _, .exR (x := x) _ _ _ _ => some x
  | _, _, _, .nuR (x := x) _ _ _ => some x
  | _, _, _, .gotoR (Γ := Γ) (t := t) (ha := ha) (φ := φ) _ _ => some ⟨Γ, .goto t ha φ⟩
  | _, _, _, .opnR (x := x) _ _ _ _ => some x
  | _, _, _, _ => none

/-- The hypothesis a derivation's last rule acts on, on the left. -/
def Der.Raw.lastL {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ → Option (Hyp σ)
  | _, _, _, .ax (x := x) _ _ _ _ => some x
  | _, _, _, .botL (Γ := Γ) _ => some ⟨Γ, .bot⟩
  | _, _, _, .andL (Γ := Γ) (φ := φ) (ψ := ψ) _ _ => some ⟨Γ, φ.and ψ⟩
  | _, _, _, .orL (Γ := Γ) (φ := φ) (ψ := ψ) _ _ _ => some ⟨Γ, φ.or ψ⟩
  | _, _, _, .impL (Γ := Γ) (φ := φ) (ψ := ψ) _ _ _ => some ⟨Γ, φ.imp ψ⟩
  | _, _, _, .allL (x := x) _ _ _ _ => some x
  | _, _, _, .exL (x := x) _ _ _ => some x
  | _, _, _, .nuL (x := x) _ _ _ _ => some x
  | _, _, _, .gotoL (Γ := Γ) (t := t) (ha := ha) (φ := φ) _ _ => some ⟨Γ, .goto t ha φ⟩
  | _, _, _, .opnL (x := x) _ _ _ => some x
  | _, _, _, _ => none

/-- The kind of the formula a derivation's last rule acts on, on the right. -/
def Der.Raw.lastRK {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ → ℕ
  | _, _, _, .topR _ => 1
  | _, _, _, .andR _ _ _ => 3
  | _, _, _, .orR _ _ => 4
  | _, _, _, .impR _ _ => 5
  | _, _, _, .allR _ _ _ => 6
  | _, _, _, .exR _ _ _ _ => 7
  | _, _, _, .nuR _ _ _ => 8
  | _, _, _, .gotoR _ _ => 9
  | _, _, _, .opnR _ _ _ _ => 10
  | _, _, _, _ => 0

/-- The kind of the formula a derivation's last rule acts on, on the left. -/
def Der.Raw.lastLK {k : Bool} : {C : Ctx} → {Δ Θ : List (Hyp σ)} → Der.Raw σ k C Δ Θ → ℕ
  | _, _, _, .botL _ => 2
  | _, _, _, .andL _ _ => 3
  | _, _, _, .orL _ _ _ => 4
  | _, _, _, .impL _ _ _ => 5
  | _, _, _, .allL _ _ _ _ => 6
  | _, _, _, .exL _ _ _ => 7
  | _, _, _, .nuL _ _ _ _ => 8
  | _, _, _, .gotoL _ _ => 9
  | _, _, _, .opnL _ _ _ => 10
  | _, _, _, _ => 0

namespace Der.Raw

variable {k : Bool}

/-- A compound hypothesis acted on on the right has the rule's kind. -/
theorem lastR_kind {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) {x : Hyp σ}
    (h : d.lastR = some x) (hna : ¬ x.2.IsAtom) : x.2.kind = d.lastRK := by
  cases d with
  | ax hat _ _ e =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h
      subst h
      exact absurd (e.isAtom.mp hat) hna
  | allR _ r _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h
      subst h
      exact r.kind
  | exR _ r _ _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h
      subst h
      exact r.kind
  | nuR _ r _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h
      subst h
      exact r.kind
  | opnR _ r _ _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h
      subst h
      exact r.kind
  | _ => simp only [Der.Raw.lastR, Option.some.injEq, reduceCtorEq] at h <;> (subst h; rfl)

/-- A compound hypothesis acted on on the left has the rule's kind. -/
theorem lastL_kind {C : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) {x : Hyp σ}
    (h : d.lastL = some x) (hna : ¬ x.2.IsAtom) : x.2.kind = d.lastLK := by
  cases d with
  | ax hat _ _ _ =>
      simp only [Der.Raw.lastL, Option.some.injEq] at h
      subst h
      exact absurd hat hna
  | allL _ r _ _ =>
      simp only [Der.Raw.lastL, Option.some.injEq] at h
      subst h
      exact r.kind
  | exL _ r _ =>
      simp only [Der.Raw.lastL, Option.some.injEq] at h
      subst h
      exact r.kind
  | nuL _ r _ _ =>
      simp only [Der.Raw.lastL, Option.some.injEq] at h
      subst h
      exact r.kind
  | opnL _ r _ =>
      simp only [Der.Raw.lastL, Option.some.injEq] at h
      subst h
      exact r.kind
  | _ => simp only [Der.Raw.lastL, Option.some.injEq, reduceCtorEq] at h <;> (subst h; rfl)

/-- A derivation carried to a larger tree, no higher. -/
theorem liftH {C C₁ : Ctx} {Δ Θ : List (Hyp σ)} (d : Der.Raw σ k C Δ Θ) (hC : C.In C₁)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) : ∃ d' : Der.Raw σ k C₁ Δ Θ, d'.height ≤ d.height :=
  mapH d (.of_le hC.tree) hC.sd hΔ hΘ (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC)
    (fun y hy => ⟨y, hy, .refl y⟩) (fun y hy => ⟨y, hy, .refl y⟩)

end Der.Raw

/-! ## The fresh root sent to a term -/

/-- ⭐**The η-expanded fresh root, then sent to `t`, is the binder instantiated at `t`.** -/
theorem WFF.instEta_subst {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT))
    (t : Term σ Γ.toView T) (hκ : (Subst.id.set Γ.newRoot t.ent).OnC (Γ.addEntry T hT) Γ) :
    WFF.subst hκ φ.instEta = φ.inst t := by
  have hfr : Term.subst hκ.view (Term.freshEta (σ := σ) Γ T hT) = t := by
    unfold Term.freshEta
    rw [Term.subst_eta T hκ.view _ _ _ (hκ.view.fits (Γ.ty_fresh T hT)) (Term.wfTy t)]
    exact (SubE.toTermT_congr (Subst.set_self _ _ _) _ _ (t.ent_fits (.refl _))
      (Term.wfTy t)).trans (SubE.toTermT_ent t _ (Term.wfTy t))
  unfold WFF.instEta WFF.inst WFF.instE
  refine eq_of_heq (WFF.subst_subst φ _ hκ _ rfl (L := (Γ.addEntry T hT).tree) (L' := Γ.tree)
    (fun _ hr => hr) (fun r hr => ?_) fun r hr => hκ.view.ok.rootIn (View.good _) hr)
  unfold Subst.inst
  by_cases hs : r = ⟨Γ.focus, .bnd Γ.sd⟩
  · rw [hs, Subst.set_self, Subst.set_self]
    conv => rhs; rw [← hfr]
    exact .tm _ hκ.view (fun _ _ => rfl) (fun _ _ => rfl) (fun r hr => ⟨hr, rfl⟩) fun _ h => h
  · rw [Subst.set_ne hs, Subst.set_ne hs]
    refine .ren _ ?_
    have hr' : Γ.tree.HasRoot r := (Ctx.hasRoot_bind hr).resolve_left hs
    exact (Subst.set_ne fun e => Γ.not_hasRoot_newRoot (by rw [← e]; exact hr')).symm

namespace Der.Raw

/-! ## The statement -/

/-- ⭐**Cut on `x`**, for derivations whose heights add up to at most `m`. -/
def CutStmt (x : Hyp σ) (m : ℕ) : Prop :=
  ∀ {C : Ctx} {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der.Raw σ false C Δ₁ Θ₁)
    (d₂ : Der.Raw σ false C Δ₂ Θ₂), d₁.height + d₂.height ≤ m → x.1.In C → HypsIn Δ C →
    HypsIn Θ C → Δ₁ ⊆ Δ → SubX x Θ₁ Θ → SubX x Δ₂ Δ → Θ₂ ⊆ Θ → Nonempty (Der.Raw σ false C Δ Θ)

/-! ## Up the left derivation -/

/-- The cut goes up into the left derivation, when its last rule does not act on `x` on the
    right. -/
theorem permR {x : Hyp σ} {m : ℕ} (ih : ∀ m' < m, CutStmt x m') {C : Ctx}
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der.Raw σ false C Δ₁ Θ₁) (d₂ : Der.Raw σ false C Δ₂ Θ₂)
    (hm : d₁.height + d₂.height ≤ m) (h₁ : d₁.lastR ≠ some x) (hx : x.1.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ) (s₂ : SubX x Δ₂ Δ)
    (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  have hΔ₂ : HypsIn Δ₂ C := s₂.hypsIn hx hΔ
  have hΘ₂ : HypsIn Θ₂ C := fun y hy => hΘ y (t₂ hy)
  have ne : ∀ {y : Hyp σ}, d₁.lastR = some y → y ≠ x := fun e e' => h₁ (by rw [e, e'])
  cases d₁ with
  | ax hat hl hr e => exact ⟨.ax hat (s₁ hl) (t₁.mem hr (ne rfl)) e⟩
  | botL hl => exact ⟨.botL (s₁ hl)⟩
  | topR hr => exact ⟨.topR (t₁.mem hr (ne rfl))⟩
  | @andL _ Γ _ _ φ ψ h d =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨d'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := by exact hy)
          (HypsIn.cons (hx := by exact hy) hΔ)) hΘ
        (List.cons_subset_cons _ (List.cons_subset_cons _ s₁)) t₁
        ((s₂.mono (List.subset_cons_self _ _)).mono (List.subset_cons_self _ _)) t₂
      exact ⟨.andL (s₁ h) d'⟩
  | @andR _ Γ _ _ φ ψ h d d' =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons (hx := hy) hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d' d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons (hx := hy) hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.andR h' e e'⟩
  | @orL _ Γ _ _ φ ψ h d d' =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (HypsIn.cons (hx := hy) hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d' d₂ le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := hy) hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.orL (s₁ h) e e'⟩
  | @orR _ Γ _ _ φ ψ h d =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons (hx := by exact hy)
          (HypsIn.cons (hx := by exact hy) hΘ)) s₁
        ((t₁.cons _).cons _) s₂
        ((t₂.trans (List.subset_cons_self _ _)).trans (List.subset_cons_self _ _))
      exact ⟨.orR h' e⟩
  | @impL _ Γ _ _ φ ψ h d d' =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons (hx := hy) hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d' d₂ le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := hy) hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.impL (s₁ h) e e'⟩
  | @impR _ Γ _ _ φ ψ h d =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (Θ := ⟨Γ, ψ⟩ :: Θ)
        (HypsIn.cons (hx := hy) hΔ) (HypsIn.cons (hx := hy) hΘ) (List.cons_subset_cons _ s₁)
        (t₁.cons _) (s₂.mono (List.subset_cons_self _ _)) (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.impR h' e⟩
  | @allL _ Γ _ _ _ T hT φ h r t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ.inst t⟩ :: Δ) (HypsIn.cons (hx := r.in) hΔ) hΘ (List.cons_subset_cons _ s₁)
        t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.allL (s₁ h) r t e⟩
  | @allR _ Γ _ _ _ T hT φ h r d =>
      have h' := t₁.mem h (ne rfl)
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _)
        s₂ (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.allR h' r e⟩
  | @exL _ Γ _ _ _ T hT φ h r d =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.exL (s₁ h) r e⟩
  | @exR _ Γ _ _ _ T hT φ h r t d =>
      have h' := t₁.mem h (ne rfl)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ, φ.inst t⟩ :: Θ) (HypsIn.cons (hx := r.in) hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.exR h' r t e⟩
  | @refl _ Γ _ _ hx' t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ.on C hx', .eq t t⟩ :: Δ)
        (HypsIn.cons (hx := Ctx.on_in _ _ hx') hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.refl hx' t e⟩
  | @repl _ Γ _ _ φ hφ s t _ _ he ha re ra d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ.inst t⟩ :: Δ)
        (HypsIn.cons (hx := re.in) hΔ) hΘ (List.cons_subset_cons _ s₁) t₁
        (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.repl hφ s t (s₁ he) (s₁ ha) re ra e⟩
  | @nuR _ Γ _ _ _ m' hm' φ h r d =>
      have h' := t₁.mem h (ne rfl)
      have hC : C.In (Γ.nu m' hm') := Ctx.in_nu r.tree m' hm'
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _)
        s₂ (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.nuR h' r e⟩
  | @nuL _ Γ _ _ _ m' hm' φ h r l ha d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ, φ.move (Γ.nuE m' hm' ha)⟩ :: Δ) (HypsIn.cons (hx := r.in) hΔ) hΘ
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.nuL (s₁ h) r ha e⟩
  | @gotoL _ Γ _ _ t ha φ h d =>
      have hy := hΔ _ (s₁ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx
        (Δ := ⟨Γ.goto t ha, φ⟩ :: Δ) (HypsIn.cons (hx := Ctx.goto_in hy t ha) hΔ) hΘ
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.gotoL (s₁ h) e⟩
  | @gotoR _ Γ _ _ t ha φ h d =>
      have h' := t₁.mem h (ne rfl)
      have hy := hΘ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ.goto t ha, φ⟩ :: Θ) (HypsIn.cons (hx := Ctx.goto_in hy t ha) hΘ) s₁ (t₁.cons _)
        s₂ (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.gotoR h' e⟩
  | @opnL _ Γ _ _ _ y hy φ h r d =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.opnL (s₁ h) r e⟩
  | @opnR _ Γ _ _ _ y hy φ h r ho d =>
      have h' := t₁.mem h (ne rfl)
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _)
        s₂ (t₂.trans (List.subset_cons_self _ _))
      exact ⟨.opnR h' r ho e⟩
  | @serial _ _ _ hD p hp d =>
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      obtain ⟨d₂', hd₂⟩ := liftH d₂ hC hΔ₂ hΘ₂
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂' le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC) s₁ t₁ s₂ t₂
      exact ⟨.serial hD hp e⟩
  | @law _ Γ _ _ hx' pre post hL d d' =>
      have ho := Ctx.on_in Γ C hx'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d d₂ le_rfl hx hΔ
        (Θ := ⟨Γ.on C hx', pre⟩ :: Θ) (HypsIn.cons (hx := ho) hΘ) s₁ (t₁.cons _) s₂
        (t₂.trans (List.subset_cons_self _ _))
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d' d₂ le_rfl hx
        (Δ := ⟨Γ.on C hx', post⟩ :: Δ) (HypsIn.cons (hx := ho) hΔ) hΘ
        (List.cons_subset_cons _ s₁) t₁ (s₂.mono (List.subset_cons_self _ _)) t₂
      exact ⟨.law hx' hL e e'⟩
  | cut hk => exact absurd hk (by decide)

/-! ## Up the right derivation -/

/-- The cut goes up into the right derivation, when its last rule does not act on `x` on the
    left and `x` is not an atom. -/
theorem permL {x : Hyp σ} {m : ℕ} (ih : ∀ m' < m, CutStmt x m') {C : Ctx}
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der.Raw σ false C Δ₁ Θ₁) (d₂ : Der.Raw σ false C Δ₂ Θ₂)
    (hm : d₁.height + d₂.height ≤ m) (h₂ : d₂.lastL ≠ some x) (hna : ¬ x.2.IsAtom)
    (hx : x.1.In C) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ)
    (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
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
      obtain ⟨d'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := by exact hy)
          (HypsIn.cons (hx := by exact hy) hΔ)) hΘ
        (s₁.trans (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        t₁ ((s₂.cons _).cons _) t₂
      exact ⟨.andL h' d'⟩
  | @andR _ Γ _ _ φ ψ h d d' =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons (hx := hy) hΘ) s₁ (t₁.mono (ss _)) s₂
        (List.cons_subset_cons _ t₂)
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d' le_rfl hx hΔ
        (Θ := ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons (hx := hy) hΘ) s₁ (t₁.mono (ss _)) s₂
        (List.cons_subset_cons _ t₂)
      exact ⟨.andR (t₂ h) e e'⟩
  | @orL _ Γ _ _ φ ψ h d d' =>
      have h' := s₂.mem h (ne rfl)
      have hy := hΔ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (HypsIn.cons (hx := hy) hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d' le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := hy) hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.orL h' e e'⟩
  | @orR _ Γ _ _ φ ψ h d =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons (hx := by exact hy)
          (HypsIn.cons (hx := by exact hy) hΘ)) s₁
        (t₁.mono (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
        s₂ (List.cons_subset_cons _ (List.cons_subset_cons _ t₂))
      exact ⟨.orR (t₂ h) e⟩
  | @impL _ Γ _ _ φ ψ h d d' =>
      have h' := s₂.mem h (ne rfl)
      have hy := hΔ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons (hx := hy) hΘ) s₁ (t₁.mono (ss _)) s₂
        (List.cons_subset_cons _ t₂)
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d' le_rfl hx
        (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := hy) hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.impL h' e e'⟩
  | @impR _ Γ _ _ φ ψ h d =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ⟩ :: Δ) (Θ := ⟨Γ, ψ⟩ :: Θ)
        (HypsIn.cons (hx := hy) hΔ) (HypsIn.cons (hx := hy) hΘ) (s₁.trans (sd _))
        (t₁.mono (ss _)) (s₂.cons _) (List.cons_subset_cons _ t₂)
      exact ⟨.impR (t₂ h) e⟩
  | @allL _ Γ _ _ _ T hT φ h r t d =>
      have h' := s₂.mem h (ne rfl)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ.inst t⟩ :: Δ) (HypsIn.cons (hx := r.in) hΔ) hΘ (s₁.trans (sd _)) t₁
        (s₂.cons _) t₂
      exact ⟨.allL h' r t e⟩
  | @allR _ Γ _ _ _ T hT φ h r d =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁
        (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.allR (t₂ h) r e⟩
  | @exL _ Γ _ _ _ T hT φ h r d =>
      have h' := s₂.mem h (ne rfl)
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.exL h' r e⟩
  | @exR _ Γ _ _ _ T hT φ h r t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ, φ.inst t⟩ :: Θ) (HypsIn.cons (hx := r.in) hΘ) s₁ (t₁.mono (ss _)) s₂
        (List.cons_subset_cons _ t₂)
      exact ⟨.exR (t₂ h) r t e⟩
  | @refl _ Γ _ _ hx' t d =>
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ.on C hx', .eq t t⟩ :: Δ)
        (HypsIn.cons (hx := Ctx.on_in _ _ hx') hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.refl hx' t e⟩
  | @repl _ Γ _ _ φ hφ s t _ _ he ha re ra d =>
      have he' := s₂.mem he fun e => hna (e ▸ re.isAtom.mpr trivial)
      have ha' := s₂.mem ha fun e => hna (e ▸ ra.isAtom.mpr (WFF.IsAtom.subst _ hφ))
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ.inst t⟩ :: Δ)
        (HypsIn.cons (hx := re.in) hΔ) hΘ (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.repl hφ s t he' ha' re ra e⟩
  | @nuR _ Γ _ _ _ m' hm' φ h r d =>
      have hC : C.In (Γ.nu m' hm') := Ctx.in_nu r.tree m' hm'
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁
        (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.nuR (t₂ h) r e⟩
  | @nuL _ Γ _ _ _ m' hm' φ h r l ha d =>
      have h' := s₂.mem h (ne rfl)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ, φ.move (Γ.nuE m' hm' ha)⟩ :: Δ) (HypsIn.cons (hx := r.in) hΔ) hΘ
        (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.nuL h' r ha e⟩
  | @gotoL _ Γ _ _ t ha φ h d =>
      have h' := s₂.mem h (ne rfl)
      have hy := hΔ _ h'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx
        (Δ := ⟨Γ.goto t ha, φ⟩ :: Δ) (HypsIn.cons (hx := Ctx.goto_in hy t ha) hΔ) hΘ
        (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.gotoL h' e⟩
  | @gotoR _ Γ _ _ t ha φ h d =>
      have hy := hΘ _ (t₂ h)
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ.goto t ha, φ⟩ :: Θ) (HypsIn.cons (hx := Ctx.goto_in hy t ha) hΘ) s₁
        (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.gotoR (t₂ h) e⟩
  | @opnL _ Γ _ _ _ y hy φ h r d =>
      have h' := s₂.mem h (ne rfl)
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
        (s₁.trans (sd _)) t₁ (s₂.cons _) t₂
      exact ⟨.opnL h' r e⟩
  | @opnR _ Γ _ _ _ y hy φ h r ho d =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁
        (t₁.mono (ss _)) s₂ (List.cons_subset_cons _ t₂)
      exact ⟨.opnR (t₂ h) r ho e⟩
  | @serial _ _ _ hD p hp d =>
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      obtain ⟨d₁', hd₁⟩ := liftH d₁ hC hΔ₁ hΘ₁
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁' d le_rfl (hx.trans hC)
        (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC) s₁ t₁ s₂ t₂
      exact ⟨.serial hD hp e⟩
  | @law _ Γ _ _ hx' pre post hL d d' =>
      have ho := Ctx.on_in Γ C hx'
      obtain ⟨e⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d le_rfl hx hΔ
        (Θ := ⟨Γ.on C hx', pre⟩ :: Θ) (HypsIn.cons (hx := ho) hΘ) s₁ (t₁.mono (ss _)) s₂
        (List.cons_subset_cons _ t₂)
      obtain ⟨e'⟩ := ih _ (by simp only [Der.Raw.height] at hm; omega) d₁ d' le_rfl hx
        (Δ := ⟨Γ.on C hx', post⟩ :: Δ) (HypsIn.cons (hx := ho) hΔ) hΘ (s₁.trans (sd _)) t₁
        (s₂.cons _) t₂
      exact ⟨.law hx' hL e e'⟩
  | cut hk => exact absurd hk (by decide)

/-! ## Both rules act on the cut hypothesis -/

section prin

variable {m : ℕ} {C : Ctx} {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}

/-- Two steps down a list. -/
theorem sub_two {a b : Hyp σ} {L : List (Hyp σ)} : L ⊆ a :: b :: L :=
  fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem prinAnd {Γ : Ctx} {φ ψ : WFF σ Γ} (ihx : ∀ m' < m, CutStmt ⟨Γ, φ.and ψ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (φ.and ψ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, φ.and ψ⟩ ∈ Θ₁) (a : Der.Raw σ false C Δ₁ (⟨Γ, φ⟩ :: Θ₁))
    (b : Der.Raw σ false C Δ₁ (⟨Γ, ψ⟩ :: Θ₁)) (h' : ⟨Γ, φ.and ψ⟩ ∈ Δ₂)
    (c : Der.Raw σ false C (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.andR h a b).height + (Der.Raw.andL h' c).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, φ.and ψ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, φ.and ψ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  obtain ⟨e₁⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) a (Der.Raw.andL h' c) le_rfl
      hx hΔ
    (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons (hx := hx) hΘ) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨e₂⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) b (Der.Raw.andL h' c) le_rfl
      hx hΔ
    (Θ := ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons (hx := hx) hΘ) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.andR h a b) c le_rfl
      hx
    (Δ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΔ)) hΘ
    (s₁.trans sub_two) t₁ ((s₂.cons _).cons _) t₂
  obtain ⟨g⟩ := ihs ⟨Γ, φ⟩ (by simp only [WFF.sz]; omega) _ e₁ f le_rfl hx
    (HypsIn.cons (hx := hx) hΔ) hΘ (List.subset_cons_self _ _) SubX.head SubX.head
    (List.Subset.refl _)
  exact ihs ⟨Γ, ψ⟩ (by simp only [WFF.sz]; omega) _ e₂ g le_rfl hx hΔ hΘ (List.Subset.refl _)
    SubX.head SubX.head (List.Subset.refl _)

theorem prinOr {Γ : Ctx} {φ ψ : WFF σ Γ} (ihx : ∀ m' < m, CutStmt ⟨Γ, φ.or ψ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (φ.or ψ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, φ.or ψ⟩ ∈ Θ₁) (a : Der.Raw σ false C Δ₁ (⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ₁))
    (h' : ⟨Γ, φ.or ψ⟩ ∈ Δ₂) (c₁ : Der.Raw σ false C (⟨Γ, φ⟩ :: Δ₂) Θ₂)
    (c₂ : Der.Raw σ false C (⟨Γ, ψ⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.orR h a).height + (Der.Raw.orL h' c₁ c₂).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, φ.or ψ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, φ.or ψ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  obtain ⟨e⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) a (Der.Raw.orL h' c₁ c₂) le_rfl
      hx hΔ
    (Θ := ⟨Γ, φ⟩ :: ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons (hx := hx) (HypsIn.cons (hx := hx) hΘ)) s₁
    ((t₁.cons _).cons _) s₂ (t₂.trans sub_two)
  obtain ⟨f₁⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.orR h a) c₁ le_rfl hx
    (Δ := ⟨Γ, φ⟩ :: Δ) (HypsIn.cons (hx := hx) hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁
    (s₂.cons _) t₂
  obtain ⟨f₂⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.orR h a) c₂ le_rfl hx
    (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := hx) hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁
    (s₂.cons _) t₂
  obtain ⟨g⟩ := ihs ⟨Γ, φ⟩ (by simp only [WFF.sz]; omega) _ e f₁ le_rfl hx hΔ
    (HypsIn.cons (hx := hx) hΘ) (List.Subset.refl _) SubX.head SubX.head
    (List.subset_cons_self _ _)
  exact ihs ⟨Γ, ψ⟩ (by simp only [WFF.sz]; omega) _ g f₂ le_rfl hx hΔ hΘ (List.Subset.refl _)
    SubX.head SubX.head (List.Subset.refl _)

theorem prinImp {Γ : Ctx} {φ ψ : WFF σ Γ} (ihx : ∀ m' < m, CutStmt ⟨Γ, φ.imp ψ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (φ.imp ψ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, φ.imp ψ⟩ ∈ Θ₁) (a : Der.Raw σ false C (⟨Γ, φ⟩ :: Δ₁) (⟨Γ, ψ⟩ :: Θ₁))
    (h' : ⟨Γ, φ.imp ψ⟩ ∈ Δ₂) (c₁ : Der.Raw σ false C Δ₂ (⟨Γ, φ⟩ :: Θ₂))
    (c₂ : Der.Raw σ false C (⟨Γ, ψ⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.impR h a).height + (Der.Raw.impL h' c₁ c₂).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, φ.imp ψ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, φ.imp ψ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  obtain ⟨e⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) a (Der.Raw.impL h' c₁ c₂)
      le_rfl hx
    (Δ := ⟨Γ, φ⟩ :: Δ) (Θ := ⟨Γ, ψ⟩ :: Θ) (HypsIn.cons (hx := hx) hΔ) (HypsIn.cons (hx := hx) hΘ)
    (List.cons_subset_cons _ s₁) (t₁.cons _) (s₂.mono (List.subset_cons_self _ _))
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f₁⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.impR h a) c₁ le_rfl
      hx hΔ
    (Θ := ⟨Γ, φ⟩ :: Θ) (HypsIn.cons (hx := hx) hΘ) s₁ (t₁.mono (List.subset_cons_self _ _)) s₂
    (List.cons_subset_cons _ t₂)
  obtain ⟨f₂⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.impR h a) c₂ le_rfl
      hx
    (Δ := ⟨Γ, ψ⟩ :: Δ) (HypsIn.cons (hx := hx) hΔ) hΘ (s₁.trans (List.subset_cons_self _ _)) t₁
    (s₂.cons _) t₂
  obtain ⟨g⟩ := ihs ⟨Γ, φ⟩ (by simp only [WFF.sz]; omega) _ f₁ e le_rfl hx hΔ
    (HypsIn.cons (hx := hx) hΘ) (List.Subset.refl _) SubX.head' SubX.head (List.Subset.refl _)
  exact ihs ⟨Γ, ψ⟩ (by simp only [WFF.sz]; omega) _ g f₂ le_rfl hx hΔ hΘ (List.Subset.refl _)
    SubX.head SubX.head (List.Subset.refl _)

theorem prinGoto {Γ : Ctx} {t : Pos} {ha : Γ.tree.Arrow Γ.focus t} {φ : WFF σ (Γ.goto t ha)}
    (ihx : ∀ m' < m, CutStmt ⟨Γ, .goto t ha φ⟩ m')
    (ihs : ∀ y : Hyp σ, y.2.sz < (WFF.goto t ha φ).sz → ∀ m, CutStmt y m)
    (h : ⟨Γ, .goto t ha φ⟩ ∈ Θ₁) (a : Der.Raw σ false C Δ₁ (⟨Γ.goto t ha, φ⟩ :: Θ₁))
    (h' : ⟨Γ, .goto t ha φ⟩ ∈ Δ₂) (c : Der.Raw σ false C (⟨Γ.goto t ha, φ⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.gotoR h a).height + (Der.Raw.gotoL h' c).height ≤ m) (hx : Γ.In C)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX ⟨Γ, .goto t ha φ⟩ Θ₁ Θ)
    (s₂ : SubX ⟨Γ, .goto t ha φ⟩ Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  have hd : (Γ.goto t ha).In C := Ctx.goto_in hx t ha
  obtain ⟨e⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) a (Der.Raw.gotoL h' c) le_rfl
      hx hΔ
    (Θ := ⟨Γ.goto t ha, φ⟩ :: Θ) (HypsIn.cons (hx := hd) hΘ) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.gotoR h a) c le_rfl hx
    (Δ := ⟨Γ.goto t ha, φ⟩ :: Δ) (HypsIn.cons (hx := hd) hΔ) hΘ
    (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  exact ihs ⟨Γ.goto t ha, φ⟩ (by simp only [WFF.sz]; omega) _ e f le_rfl hd hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

theorem prinAll {x : Hyp σ} {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    {φ : WFF σ (Γ.bind T hT)} (ihx : ∀ m' < m, CutStmt x m')
    (ihs : ∀ y : Hyp σ, y.2.sz < x.2.sz → ∀ m, CutStmt y m)
    (h : x ∈ Θ₁) (r : Hyp.Reads C x ⟨Γ, .all T hT φ⟩)
    (a : Der.Raw σ false (Γ.addEntry T hT) Δ₁ (⟨_, φ.instEta⟩ :: Θ₁))
    (h' : x ∈ Δ₂) (r' : Hyp.Reads C x ⟨Γ, .all T hT φ⟩) (t : Term σ Γ.toView T)
    (c : Der.Raw σ false C (⟨Γ, φ.inst t⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.allR h r a).height + (Der.Raw.allL h' r' t c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ)
    (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  have hx : x.1.In C := r.hx
  have hΓ : Γ.In C := r.in
  have hΔ₂ : HypsIn Δ₂ C := s₂.hypsIn hx hΔ
  have hΘ₂ : HypsIn Θ₂ C := fun y hy => hΘ y (t₂ hy)
  have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
  obtain ⟨d₂', hd⟩ := liftH (Der.Raw.allL h' r' t c) hC hΔ₂ hΘ₂
  obtain ⟨e⟩ := ihx _ (by simp only [Der.Raw.height] at hm hd ⊢; omega) a d₂' le_rfl (hx.trans hC)
    (HypsIn.mono hΔ hC) (Θ := ⟨_, φ.instEta⟩ :: Θ)
    (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.allR h r a) c le_rfl
      hx
    (Δ := ⟨Γ, φ.inst t⟩ :: Δ) (HypsIn.cons (hx := hΓ) hΔ) hΘ
    (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  have hκ := Subst.OnC.fresh (σ := σ) (Δ := Γ) hT (Tree.Le.refl _) rfl rfl (t.ent_fits (.refl _))
  obtain ⟨e'⟩ := Der.Raw.subst (C' := C) e (by rw [← r.tree]; exact hκ.view.ok) r.bd.symm
    ((Γ.inc_addEntry T hT).sd.symm.trans (Ctx.sd_of_tree r.tree)) (HypsIn.mono hΔ hC)
    (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) hΔ (HypsIn.cons (hx := hΓ) hΘ)
    (Hyps.Subst.fresh (hΔ.base r.tree))
    (Hyps.Subst.cons (.of hκ (WFF.instEta_subst φ t hκ).symm) (Hyps.Subst.fresh (hΘ.base r.tree)))
  exact ihs _ (by rw [r.sz]; simp only [WFF.sz_inst, WFF.sz]; omega) _ e' f le_rfl hΓ hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

theorem prinEx {x : Hyp σ} {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T}
    {φ : WFF σ (Γ.bind T hT)} (ihx : ∀ m' < m, CutStmt x m')
    (ihs : ∀ y : Hyp σ, y.2.sz < x.2.sz → ∀ m, CutStmt y m)
    (h : x ∈ Θ₁) (r : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩) (t : Term σ Γ.toView T)
    (a : Der.Raw σ false C Δ₁ (⟨Γ, φ.inst t⟩ :: Θ₁))
    (h' : x ∈ Δ₂) (r' : Hyp.Reads C x ⟨Γ, .ex T hT φ⟩)
    (c : Der.Raw σ false (Γ.addEntry T hT) (⟨_, φ.instEta⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.exR h r t a).height + (Der.Raw.exL h' r' c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ)
    (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  have hx : x.1.In C := r.hx
  have hΓ : Γ.In C := r.in
  have hΔ₁ : HypsIn Δ₁ C := fun y hy => hΔ y (s₁ hy)
  have hΘ₁ : HypsIn Θ₁ C := t₁.hypsIn hx hΘ
  have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
  obtain ⟨d₁', hd⟩ := liftH (Der.Raw.exR h r t a) hC hΔ₁ hΘ₁
  obtain ⟨e⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) a (Der.Raw.exL h' r' c) le_rfl
      hx
    hΔ (Θ := ⟨Γ, φ.inst t⟩ :: Θ) (HypsIn.cons (hx := hΓ) hΘ) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.Raw.height] at hm hd ⊢; omega) d₁' c le_rfl (hx.trans hC)
    (Δ := ⟨_, φ.instEta⟩ :: Δ) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC))
    (HypsIn.mono hΘ hC) (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  have hκ := Subst.OnC.fresh (σ := σ) (Δ := Γ) hT (Tree.Le.refl _) rfl rfl (t.ent_fits (.refl _))
  obtain ⟨f'⟩ := Der.Raw.subst (C' := C) f (by rw [← r.tree]; exact hκ.view.ok) r.bd.symm
    ((Γ.inc_addEntry T hT).sd.symm.trans (Ctx.sd_of_tree r.tree))
    (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)
    (HypsIn.cons (hx := hΓ) hΔ) hΘ
    (Hyps.Subst.cons (.of hκ (WFF.instEta_subst φ t hκ).symm) (Hyps.Subst.fresh (hΔ.base r.tree)))
    (Hyps.Subst.fresh (hΘ.base r.tree))
  exact ihs _ (by rw [r.sz]; simp only [WFF.sz_inst, WFF.sz]; omega) _ e f' le_rfl hΓ hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

/-- ⭐**`ν`'s principal case**: the new branch sent along `νL`'s graft. -/
theorem prinNu {x : Hyp σ} {Γ : Ctx} {m₀ : Pos} {hm₀ : Γ.tree.Has m₀} {φ : WFF σ (Γ.nu m₀ hm₀)}
    (ihx : ∀ m' < m, CutStmt x m')
    (ihs : ∀ y : Hyp σ, y.2.sz < x.2.sz → ∀ m, CutStmt y m)
    (h : x ∈ Θ₁) (r : Hyp.Reads C x ⟨Γ, .nu m₀ hm₀ φ⟩)
    (a : Der.Raw σ false (Γ.nu m₀ hm₀) Δ₁ (⟨_, φ⟩ :: Θ₁))
    (h' : x ∈ Δ₂) (r' : Hyp.Reads C x ⟨Γ, .nu m₀ hm₀ φ⟩) {l : Pos} (ha : Γ.tree.Arrow m₀ l)
    (c : Der.Raw σ false C (⟨Γ, φ.move (Γ.nuE m₀ hm₀ ha)⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.nuR h r a).height + (Der.Raw.nuL h' r' ha c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ)
    (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  have hx : x.1.In C := r.hx
  have hΓ : Γ.In C := r.in
  have hΔ₂ : HypsIn Δ₂ C := s₂.hypsIn hx hΔ
  have hΘ₂ : HypsIn Θ₂ C := fun y hy => hΘ y (t₂ hy)
  have hC : C.In (Γ.nu m₀ hm₀) := Ctx.in_nu r.tree m₀ hm₀
  obtain ⟨d₂', hd⟩ := liftH (Der.Raw.nuL h' r' ha c) hC hΔ₂ hΘ₂
  obtain ⟨e⟩ := ihx _ (by simp only [Der.Raw.height] at hm hd ⊢; omega) a d₂' le_rfl (hx.trans hC)
    (HypsIn.mono hΔ hC) (Θ := ⟨_, φ⟩ :: Θ)
    (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.Raw.height] at hm ⊢; omega) (Der.Raw.nuR h r a) c le_rfl hx
    (Δ := ⟨Γ, φ.move (Γ.nuE m₀ hm₀ ha)⟩ :: Δ) (HypsIn.cons (hx := hΓ) hΔ) hΘ
    (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  -- the new branch sent along the graft
  have N := Γ.nuE m₀ hm₀ ha
  have fix : ∀ p, C.tree.Has p → p = upd (fun p => p) (Γ.newAt m₀) l p := fun p hp =>
    (upd_ne (ρ := fun p => p) (Γ.toView.ne_newAt (by rw [r.tree]; exact hp) m₀)).symm
  obtain ⟨e'⟩ := Der.Raw.map (C' := C) e (by rw [← r.tree]; exact N.view.tree)
    (N.sd.trans (Ctx.sd_of_tree r.tree)) (HypsIn.mono hΔ hC)
    (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) hΔ (HypsIn.cons (hx := hΓ) hΘ)
    ((Hyps.Moved.self Δ).congr_pos hΔ fix)
    (Hyps.Moved.cons (.mk (Γ.nuE m₀ hm₀ ha) φ) ((Hyps.Moved.self Θ).congr_pos hΘ fix))
  exact ihs _ (by rw [r.sz]; simp only [WFF.sz_move, WFF.sz]; omega) _ e' f le_rfl hΓ hΔ hΘ
    (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

/-- `◇⁰`'s principal case: the cut at the tree with the content opened again, carried back to
    the tree, where it is opened already. -/
theorem prinOpn {x : Hyp σ} {Γ : Ctx} {y : Addr} {hy : ∃ X, Γ.tree.Wit y X}
    {φ : WFF σ (Γ.openW y hy)} (ihx : ∀ m' < m, CutStmt x m')
    (ihs : ∀ z : Hyp σ, z.2.sz < x.2.sz → ∀ m, CutStmt z m)
    (h : x ∈ Θ₁) (r : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩) (ho : Γ.tree.Opened y)
    (a : Der.Raw σ false (Γ.openW y hy) Δ₁ (⟨_, φ⟩ :: Θ₁))
    (h' : x ∈ Δ₂) (r' : Hyp.Reads C x ⟨Γ, .opn y hy φ⟩)
    (c : Der.Raw σ false (Γ.openW y hy) (⟨_, φ⟩ :: Δ₂) Θ₂)
    (hm : (Der.Raw.opnR h r ho a).height + (Der.Raw.opnL h' r' c).height ≤ m)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ) (t₁ : SubX x Θ₁ Θ)
    (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  have hx : x.1.In C := r.hx
  have hΔ₁ : HypsIn Δ₁ C := fun z hz => hΔ z (s₁ hz)
  have hΘ₁ : HypsIn Θ₁ C := t₁.hypsIn hx hΘ
  have hΔ₂ : HypsIn Δ₂ C := s₂.hypsIn hx hΔ
  have hΘ₂ : HypsIn Θ₂ C := fun z hz => hΘ z (t₂ hz)
  have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
  obtain ⟨d₁', hd₁⟩ := liftH (Der.Raw.opnR h r ho a) hC hΔ₁ hΘ₁
  obtain ⟨d₂', hd₂⟩ := liftH (Der.Raw.opnL h' r' c) hC hΔ₂ hΘ₂
  obtain ⟨e⟩ := ihx _ (by simp only [Der.Raw.height] at hm hd₂ ⊢; omega) a d₂' le_rfl (hx.trans hC)
    (HypsIn.mono hΔ hC) (Θ := ⟨_, φ⟩ :: Θ)
    (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC)) s₁ (t₁.cons _) s₂
    (t₂.trans (List.subset_cons_self _ _))
  obtain ⟨f⟩ := ihx _ (by simp only [Der.Raw.height] at hm hd₁ ⊢; omega) d₁' c le_rfl (hx.trans hC)
    (Δ := ⟨_, φ⟩ :: Δ) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC))
    (HypsIn.mono hΘ hC) (s₁.trans (List.subset_cons_self _ _)) t₁ (s₂.cons _) t₂
  obtain ⟨g⟩ := ihs ⟨Γ.openW y hy, φ⟩ (by rw [r.sz]; simp only [WFF.sz]; omega) _ e f le_rfl
    (Ctx.In.refl _) (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC) (List.Subset.refl _) SubX.head
    SubX.head (List.Subset.refl _)
  -- back to the tree, where the content is opened already
  have hle : Γ.tree.Le C.tree := by rw [r.tree]; exact Tree.Le.refl _
  have ho' : C.tree.Opened (y.move (fun p => p) (fun r => r.name)) := by
    rw [Addr.move_id, ← r.tree]; exact ho
  exact Der.Raw.map g ((Tree.Moves.of_le hle).openW_into y ho')
    ((Γ.inc_openW y hy).sd.symm.trans (Ctx.sd_of_tree r.tree)) (HypsIn.mono hΔ hC)
    (HypsIn.mono hΘ hC) hΔ hΘ (Hyps.Moved.self Δ) (Hyps.Moved.self Θ)

end prin

/-! ## The cases put together -/

/-- An atomic cut hypothesis closed by `ax` on the left: the right derivation, reread. -/
theorem atomCase {x : Hyp σ} {C : Ctx} {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}
    (d₁ : Der.Raw σ false C Δ₁ Θ₁) (d₂ : Der.Raw σ false C Δ₂ Θ₂) (h₁ : d₁.lastR = some x)
    (hat : x.2.IsAtom) (s₁ : Δ₁ ⊆ Δ) (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) :
    Nonempty (Der.Raw σ false C Δ Θ) := by
  cases d₁ with
  | ax hat' hl _ e =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      obtain ⟨d, -⟩ := rereadH d₂ (Δ' := Δ) (Θ' := Θ)
        (fun z hz => by
          rcases s₂ z hz with rfl | hz
          · exact ⟨_, s₁ hl, .inr ⟨hat, hat', e.symm⟩⟩
          · exact ⟨z, hz, .inl rfl⟩) fun z hz => ⟨z, t₂ hz, .inl rfl⟩
      exact ⟨d⟩
  | allR _ r _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      exact (r.isAtom.mp hat : False).elim
  | exR _ r _ _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      exact (r.isAtom.mp hat : False).elim
  | nuR _ r _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      exact (r.isAtom.mp hat : False).elim
  | opnR _ r _ _ =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      exact (r.isAtom.mp hat : False).elim
  | _ =>
      simp only [Der.Raw.lastR, Option.some.injEq, reduceCtorEq] at h₁ <;>
        (subst h₁; exact absurd hat fun h => h)

/-- Both last rules act on the cut hypothesis. -/
theorem prinCase {x : Hyp σ} {m : ℕ} (ih : ∀ m' < m, CutStmt x m')
    (ihs : ∀ y : Hyp σ, y.2.sz < x.2.sz → ∀ m, CutStmt y m) {C : Ctx}
    {Δ Θ Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (d₁ : Der.Raw σ false C Δ₁ Θ₁) (d₂ : Der.Raw σ false C Δ₂ Θ₂)
    (hm : d₁.height + d₂.height ≤ m) (h₁ : d₁.lastR = some x) (h₂ : d₂.lastL = some x)
    (hna : ¬ x.2.IsAtom) (hx : x.1.In C) (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) (s₁ : Δ₁ ⊆ Δ)
    (t₁ : SubX x Θ₁ Θ) (s₂ : SubX x Δ₂ Δ) (t₂ : Θ₂ ⊆ Θ) : Nonempty (Der.Raw σ false C Δ Θ) := by
  have hk : d₁.lastRK = d₂.lastLK := (lastR_kind d₁ h₁ hna).symm.trans (lastL_kind d₂ h₂ hna)
  cases d₁ with
  | ax hat' _ _ e =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      exact absurd (e.isAtom.mp hat') hna
  | andR h a b =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | andL h' c =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinAnd ih ihs h a b h' c hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | orR h a =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | orL h' c₁ c₂ =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinOr ih ihs h a h' c₁ c₂ hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | impR h a =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | impL h' c₁ c₂ =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinImp ih ihs h a h' c₁ c₂ hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | gotoR h a =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | gotoL h' c =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          cases h₂
          exact prinGoto ih ihs h a h' c hm hx hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | allR h r a =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | allL h' r' t c =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          subst h₂
          cases r.unique r'
          exact prinAll ih ihs h r a h' r' t c hm hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | exR h r t a =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | exL h' r' c =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          subst h₂
          cases r.unique r'
          exact prinEx ih ihs h r t a h' r' c hm hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | nuR h r a =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | nuL h' r' ha c =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          subst h₂
          cases r.unique r'
          exact prinNu ih ihs h r a h' r' ha c hm hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | opnR h r ho a =>
      simp only [Der.Raw.lastR, Option.some.injEq] at h₁
      subst h₁
      cases d₂ with
      | opnL h' r' c =>
          simp only [Der.Raw.lastL, Option.some.injEq] at h₂
          subst h₂
          cases r.unique r'
          exact prinOpn ih ihs h r ho a h' r' c hm hΔ hΘ s₁ t₁ s₂ t₂
      | _ => exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | topR _ => cases d₂ <;> exact absurd hk (by simp [Der.Raw.lastRK, Der.Raw.lastLK])
  | _ => simp only [Der.Raw.lastR, reduceCtorEq] at h₁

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

/-- Cut elimination for raw derivations whose formulas lie within the sequent's tree. -/
theorem cutElim : ∀ {C : Ctx} {Δ Θ : List (Hyp σ)}, Der.Raw σ true C Δ Θ → HypsIn Δ C →
    HypsIn Θ C → Nonempty (Der.Raw σ false C Δ Θ)
  | _, _, _, .ax hat hl hr e, _, _ => ⟨.ax hat hl hr e⟩
  | _, _, _, .botL hl, _, _ => ⟨.botL hl⟩
  | _, _, _, .topR hr, _, _ => ⟨.topR hr⟩
  | _, _, _, .andL h d, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d (HypsIn.cons (hx := by exact hy)
          (HypsIn.cons (hx := by exact hy) hΔ)) hΘ).map (.andL h)
  | _, _, _, .andR h d₁ d₂, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d₁ hΔ (HypsIn.cons (hx := hy) hΘ)).elim fun e₁ =>
        (cutElim d₂ hΔ (HypsIn.cons (hx := hy) hΘ)).map (.andR h e₁)
  | _, _, _, .orL h d₁ d₂, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d₁ (HypsIn.cons (hx := hy) hΔ) hΘ).elim fun e₁ =>
        (cutElim d₂ (HypsIn.cons (hx := hy) hΔ) hΘ).map (.orL h e₁)
  | _, _, _, .orR h d, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d hΔ (HypsIn.cons (hx := by exact hy)
          (HypsIn.cons (hx := by exact hy) hΘ))).map (.orR h)
  | _, _, _, .impL h d₁ d₂, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d₁ hΔ (HypsIn.cons (hx := hy) hΘ)).elim fun e₁ =>
        (cutElim d₂ (HypsIn.cons (hx := hy) hΔ) hΘ).map (.impL h e₁)
  | _, _, _, .impR h d, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d (HypsIn.cons (hx := hy) hΔ) (HypsIn.cons (hx := hy) hΘ)).map (.impR h)
  | _, _, _, .allL h r t d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons (hx := r.in) hΔ) hΘ).map (.allL h r t)
  | C, _, _, Der.Raw.allR (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      (cutElim d (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC))).map
        (.allR h r)
  | C, _, _, Der.Raw.exL (Γ := Γ) (T := T) (hT := hT) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.addEntry T hT) := Ctx.in_addEntry r.tree T hT
      (cutElim d (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)).map
        (.exL h r)
  | _, _, _, .exR h r t d, hΔ, hΘ =>
      (cutElim d hΔ (HypsIn.cons (hx := r.in) hΘ)).map (.exR h r t)
  | C, _, _, .refl hx t d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons (hx := Ctx.on_in _ C hx) hΔ) hΘ).map (.refl hx t)
  | _, _, _, .repl hφ s t he ha re ra d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons (hx := re.in) hΔ) hΘ).map (.repl hφ s t he ha re ra)
  | C, _, _, Der.Raw.nuR (Γ := Γ) (m := m) (hm := hm) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.nu m hm) := Ctx.in_nu r.tree m hm
      (cutElim d (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC))).map
        (.nuR h r)
  | _, _, _, .nuL h r ha d, hΔ, hΘ =>
      (cutElim d (HypsIn.cons (hx := r.in) hΔ) hΘ).map (.nuL h r ha)
  | _, _, _, Der.Raw.gotoL (t := t) (ha := ha) h d, hΔ, hΘ =>
      have hy := hΔ _ h
      (cutElim d (HypsIn.cons (hx := Ctx.goto_in hy t ha) hΔ) hΘ).map (.gotoL h)
  | _, _, _, Der.Raw.gotoR (t := t) (ha := ha) h d, hΔ, hΘ =>
      have hy := hΘ _ h
      (cutElim d hΔ (HypsIn.cons (hx := Ctx.goto_in hy t ha) hΘ)).map (.gotoR h)
  | C, _, _, Der.Raw.opnL (Γ := Γ) (y := y) (hy := hy) h r d, hΔ, hΘ =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      (cutElim d (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΔ hC)) (HypsIn.mono hΘ hC)).map
        (.opnL h r)
  | C, _, _, Der.Raw.opnR (Γ := Γ) (y := y) (hy := hy) h r ho d, hΔ, hΘ =>
      have hC : C.In (Γ.openW y hy) := Ctx.in_openW r.tree y hy
      (cutElim d (HypsIn.mono hΔ hC) (HypsIn.cons (hx := Ctx.In.refl _) (HypsIn.mono hΘ hC))).map
        (.opnR h r ho)
  | C, _, _, .serial hD hp d, hΔ, hΘ =>
      have hC : C.In (C.nu _ hp) := (C.inc_nu _ hp).in
      (cutElim d (HypsIn.mono hΔ hC) (HypsIn.mono hΘ hC)).map (.serial hD hp)
  | C, _, _, @Der.Raw.law _ _ _ _ Γ _ _ hx pre post hL d₁ d₂, hΔ, hΘ =>
      have ho := Ctx.on_in Γ C hx
      (cutElim d₁ hΔ (HypsIn.cons (hx := ho) hΘ)).elim fun e₁ =>
        (cutElim d₂ (HypsIn.cons (hx := ho) hΔ) hΘ).map (.law hx hL e₁)
  | C, _, _, Der.Raw.cut (Γ := Γ) (φ := φ) _ hx d₁ d₂, hΔ, hΘ =>
      have ho := Ctx.on_in Γ C hx
      (cutElim d₁ hΔ (HypsIn.cons (hx := ho) hΘ)).elim fun e₁ =>
        (cutElim d₂ (HypsIn.cons (hx := ho) hΔ) hΘ).elim fun e₂ =>
          cutAdm (φ.sz + 1) ⟨Γ.on C hx, φ⟩ (Nat.lt_succ_self _) _ e₁ e₂ le_rfl ho hΔ hΘ
            (List.Subset.refl _) SubX.head SubX.head (List.Subset.refl _)

end Der.Raw

/-- ⭐⭐⭐**Natural deduction proofs have cut-free tree-sequent derivations.** -/
theorem Proof.cutFree {Γ : Ctx} {φ : WFF σ Γ} (p : Proof σ Γ [] φ) :
    Nonempty (Der σ false Γ [] [.here φ]) :=
  (Der.nd_iff.mp ⟨p⟩).elim fun d =>
    Der.Raw.cutElim d (fun _ h => by cases h) (Proof.Raw.in_one (Ctx.In.refl Γ))

/-- ⭐⭐⭐**Cut elimination**: every derivation with cut has a cut-free one. -/
theorem Der.cutElim {C : Ctx} {Δ Θ : List (HypAt σ C)} (d : Der σ true C Δ Θ) :
    Nonempty (Der σ false C Δ Θ) :=
  Der.Raw.cutElim d (HypsIn.toHyp Δ) (HypsIn.toHyp Θ)

end V14
