import QML.QML_v14_Full
import QML.QML_v14_MoveComp

/-!
# QML v14 — support for derivations exported from the web tool

The web tool (`web/`, plan `docs/web-tool-plan.md` §8 step 3) writes a derivation as a Lean file:
one `def` per line, each stating its context, hypotheses and conclusion, its body the rule applied
to the lines it cites.  Lean checks each step by unfolding: the formulas a rule computes (`WFF.move`
for `ν`-elimination, `WFF.wk` for hypotheses) reduce on concrete formulas.

The contexts of a stage-1 derivation (propositional: no variables, slots or openings) are trees of
empty layers.  ⭐`Ctx.ofPos ps bd f` is the one with layers at the positions `ps` (in that order),
`bd` branches opened and the focus at `f`; its side conditions are decidable.  `ν`'s body and
`goto`'s are again of this form, definitionally, so the exported contexts are built by `Ctx.ofPos`
alone, and the conclusion's is `Ctx.root` (`Ctx.ofPos_root`).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Empty layers at the given positions. -/
def Tree.ofPos (ps : List Pos) : Tree := ps.map fun p => (p, {})

theorem Tree.ofPos_at {ps : List Pos} {p : Pos} {ℓ : Layer} (h : (Tree.ofPos ps).at p = some ℓ) :
    p ∈ ps ∧ ℓ = {} := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.ofPos, List.map_cons, Tree.at] at h
      split_ifs at h with e
      · exact ⟨e ▸ List.mem_cons_self, (Option.some.inj h).symm⟩
      · exact (ih h).imp_left (List.mem_cons_of_mem _)

theorem Tree.ofPos_has {ps : List Pos} {p : Pos} (h : p ∈ ps) : (Tree.ofPos ps).Has p := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.Has, Tree.ofPos, List.map_cons, Tree.at]
      by_cases e : p = q
      · exact ⟨{}, if_pos e⟩
      · rw [if_neg e]
        exact ih ((List.mem_cons.mp h).resolve_left e)

theorem Tree.ofPos_entry (ps : List Pos) (r : Root) : (Tree.ofPos ps).entry r = none := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry] <;>
    cases h : (Tree.ofPos ps).at p with
    | none => rfl
    | some ℓ => rw [(Tree.ofPos_at h).2]; rfl

theorem Tree.ofPos_good {ps : List Pos} {bd : ℕ} (h : ∀ p ∈ ps, ∀ d ∈ p, d < bd) :
    (Tree.ofPos ps).Good bd where
  boxes := fun _ ⟨_, hp⟩ d hd => h _ (Tree.ofPos_at hp).1 d hd
  opened := fun _ _ hp y hy => by rw [(Tree.ofPos_at hp).2] at hy; cases hy
  supp := fun r T hr => by rw [Tree.ofPos_entry] at hr; cases hr
  wf := fun r T hr => by rw [Tree.ofPos_entry] at hr; cases hr

theorem Tree.ofPos_nextSlot : ∀ ps : List Pos, (Tree.ofPos ps).nextSlot = 0
  | [] => rfl
  | _ :: ps => by
      simp only [Tree.ofPos, List.map_cons, Tree.nextSlot]
      exact Tree.ofPos_nextSlot ps

/-- ⭐**A stage-1 context**: empty layers at `ps`, `bd` branches opened, the focus at `f`. -/
def Ctx.ofPos (ps : List Pos) (bd : ℕ) (f : Pos) (hb : ∀ p ∈ ps, ∀ d ∈ p, d < bd) (hf : f ∈ ps) :
    Ctx where
  tree := Tree.ofPos ps
  bd := bd
  focus := f
  good := Tree.ofPos_good hb
  here := Tree.ofPos_has hf
  thawed := fun _ ⟨_, hp⟩ => ⟨_, hp, by rw [(Tree.ofPos_at hp).2]⟩

/-- The root context is of this form. -/
theorem Ctx.ofPos_root (hb : ∀ p ∈ [([] : Pos)], ∀ d ∈ p, d < 0) (hf : ([] : Pos) ∈ [[]]) :
    Ctx.ofPos [[]] 0 [] hb hf = Ctx.root := rfl

theorem Tree.ofPos_le {ps ps' : List Pos} (h : ∀ p ∈ ps, p ∈ ps') :
    (Tree.ofPos ps).Le (Tree.ofPos ps') := fun _ _ hp => by
  obtain ⟨hmem, e⟩ := Tree.ofPos_at hp
  obtain ⟨ℓ', hℓ'⟩ := Tree.ofPos_has (h _ hmem)
  exact ⟨ℓ', hℓ', by rw [e, (Tree.ofPos_at hℓ').2]; exact .refl _⟩

/-- ⭐**Inclusion** of stage-1 contexts with one focus: the positions included. -/
theorem Ctx.ofPos_inc {ps ps' : List Pos} {bd bd' : ℕ} {f : Pos} {hb hf hb' hf'}
    (h : ∀ p ∈ ps, p ∈ ps') : (Ctx.ofPos ps bd f hb hf).Inc (Ctx.ofPos ps' bd' f hb' hf') :=
  ⟨Tree.ofPos_le h, rfl, by
    change (Tree.ofPos ps).nextSlot = (Tree.ofPos ps').nextSlot
    rw [Tree.ofPos_nextSlot, Tree.ofPos_nextSlot]⟩

/-- The tree of one stage-1 context within another's. -/
theorem Ctx.ofPos_in {ps ps' : List Pos} {bd bd' : ℕ} {f f' : Pos} {hb hf hb' hf'}
    (h : ∀ p ∈ ps, p ∈ ps') : (Ctx.ofPos ps bd f hb hf).In (Ctx.ofPos ps' bd' f' hb' hf') :=
  ⟨Tree.ofPos_le h, by
    change (Tree.ofPos ps).nextSlot = (Tree.ofPos ps').nextSlot
    rw [Tree.ofPos_nextSlot, Tree.ofPos_nextSlot]⟩

/-- ⭐**Inclusion**, for any contexts on stage-1 trees with one focus (the exporter's form: the
    positions given, the trees checked by `rfl`, the inclusion by `decide`). -/
theorem Ctx.inc_of_ofPos {Δ Γ : Ctx} {ps ps' : List Pos} (hΔ : Δ.tree = Tree.ofPos ps)
    (hΓ : Γ.tree = Tree.ofPos ps') (hf : Γ.focus = Δ.focus) (h : ∀ p ∈ ps, p ∈ ps') : Δ.Inc Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofPos_le h, hf, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofPos_nextSlot, Tree.ofPos_nextSlot]⟩

/-- The tree of one context within another's, on stage-1 trees. -/
theorem Ctx.in_of_ofPos {Δ Γ : Ctx} {ps ps' : List Pos} (hΔ : Δ.tree = Tree.ofPos ps)
    (hΓ : Γ.tree = Tree.ofPos ps') (h : ∀ p ∈ ps, p ∈ ps') : Δ.In Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofPos_le h, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofPos_nextSlot, Tree.ofPos_nextSlot]⟩

theorem HypsIn.nil (Γ : Ctx) : HypsIn ([] : List (Hyp σ)) Γ := fun _ h => by cases h

/-- Weakening twice is weakening once (as `QML_v14_Limit`'s, which this module does not import). -/
theorem WFF.wk_wk' {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') (φ : WFF σ Γ) :
    (φ.wk h).wk h' = φ.wk (h.trans h') :=
  eq_of_heq (WFF.move_move h.moves h'.moves (h.trans h').moves rfl (fun _ _ => rfl)
    (fun _ _ => rfl) φ)

/-- ⭐**A hypothesis re-homed before it is discharged**: `⟨Δ, ψ⟩`, at the focus of `Γ` and within
    its tree, becomes `⟨Γ, φ⟩` with `φ` its weakening, put first, as `→`-introduction and
    `∨`-elimination take it.  The other hypotheses must be in `H`.  (The exporter keeps each
    hypothesis at the smallest context it needs, so the same hypothesis is the same term on every
    line.) -/
def Proof.Raw.rehome {Γ Δ : Ctx} {H H' : List (Hyp σ)} {ψ : WFF σ Δ} {φ χ : WFF σ Γ}
    (hΔ : Δ.Inc Γ) (e : ψ.wk hΔ = φ) (hin : HypsIn H Γ) (hs : ∀ x ∈ H', x = ⟨Δ, ψ⟩ ∨ x ∈ H)
    (p : Proof.Raw σ Γ H' χ) : Proof.Raw σ Γ (⟨Γ, φ⟩ :: H) χ :=
  have p' : Proof.Raw σ Γ (⟨Δ, ψ⟩ :: H) χ := p.addHyps fun x hx =>
    (hs x hx).elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
  Proof.Raw.cast (WFF.wk_self _ _) (.use (Ctx.Inc.refl Γ) (hin.cons hΔ.in) (fun i x hi hx =>
    match i, hi with
    | 0, hi => by
        cases Option.some.inj hi
        subst e
        have hI : Γ.Inc (Δ.on Γ hx) := ⟨Tree.Le.refl _, hΔ.focus.symm, rfl⟩
        have q := Proof.Raw.ax (H := ⟨Γ, ψ.wk hΔ⟩ :: H) List.mem_cons_self hI
        rw [WFF.wk_wk'] at q
        exact q
    | k + 1, hi => .ax (List.mem_cons_of_mem _ (List.mem_of_getElem? (l := H) (i := k) hi))
        (Ctx.inc_on hx)) p')

end V14
