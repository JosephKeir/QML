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

Stage 2 (first order at `base`, plan §9) adds base entries: ⭐`Ctx.ofEnt ps bd f` has `n` of them
at each listed `(p, n)`.  Lean then computes `WFF.inst` and `WFF.instFresh` on concrete formulas
as it does `WFF.move`, provided each term is a `def` of its own (the exporter's term lines): left
inside a rule's arguments, its symbol is still a metavariable when the instance is unfolded.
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

/-! ## Stage 2: contexts with base entries -/

/-- A layer with `n` base entries. -/
def Layer.ofN (n : ℕ) : Layer := { entries := List.replicate n .base }

/-- Layers with base entries at the given positions. -/
def Tree.ofEnt (ps : List (Pos × ℕ)) : Tree := ps.map fun q => (q.1, Layer.ofN q.2)

theorem Tree.ofEnt_at {ps : List (Pos × ℕ)} {p : Pos} {ℓ : Layer}
    (h : (Tree.ofEnt ps).at p = some ℓ) : ∃ n, (p, n) ∈ ps ∧ ℓ = Layer.ofN n := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.ofEnt, List.map_cons, Tree.at] at h
      split_ifs at h with e
      · exact ⟨q.2, e ▸ List.mem_cons_self, (Option.some.inj h).symm⟩
      · obtain ⟨n, hn, e'⟩ := ih h
        exact ⟨n, List.mem_cons_of_mem _ hn, e'⟩

theorem Tree.ofEnt_has {ps : List (Pos × ℕ)} {p : Pos} (h : p ∈ ps.map Prod.fst) :
    (Tree.ofEnt ps).Has p := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.Has, Tree.ofEnt, List.map_cons, Tree.at]
      by_cases e : p = q.1
      · exact ⟨_, if_pos e⟩
      · rw [if_neg e]
        exact ih ((List.mem_cons.mp h).resolve_left e)

theorem Tree.ofEnt_entry {ps : List (Pos × ℕ)} {r : Root} {T : Ty}
    (h : (Tree.ofEnt ps).entry r = some T) : T = .base := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry] at h <;>
    cases hp : (Tree.ofEnt ps).at p with
    | none => rw [hp] at h; cases h
    | some ℓ =>
        rw [hp] at h
        obtain ⟨k, _, rfl⟩ := Tree.ofEnt_at hp
        first
        | exact List.eq_of_mem_replicate (List.mem_of_getElem? h)
        | cases h

theorem Tree.ofEnt_good {ps : List (Pos × ℕ)} {bd : ℕ} (h : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd) :
    (Tree.ofEnt ps).Good bd where
  boxes := fun _ ⟨_, hp⟩ d hd =>
    let ⟨_, hn, _⟩ := Tree.ofEnt_at hp
    h _ hn d hd
  opened := fun _ _ hp y hy => by
    obtain ⟨_, _, rfl⟩ := Tree.ofEnt_at hp
    cases hy
  supp := fun r T hr => by
    rw [Tree.ofEnt_entry hr]
    trivial
  wf := fun r T hr => by
    rw [Tree.ofEnt_entry hr]
    exact .base

theorem Tree.ofEnt_nextSlot : ∀ ps : List (Pos × ℕ), (Tree.ofEnt ps).nextSlot = 0
  | [] => rfl
  | _ :: ps => by
      simp only [Tree.ofEnt, List.map_cons, Tree.nextSlot]
      exact Tree.ofEnt_nextSlot ps

/-- ⭐**A stage-2 context**: `n` base entries at each listed position `(p, n)`, `bd` branches
    opened, the focus at `f`.  `∀`-introduction's and `∃`-elimination's premise context
    (`Ctx.addEntry`) is again of this form, definitionally. -/
def Ctx.ofEnt (ps : List (Pos × ℕ)) (bd : ℕ) (f : Pos) (hb : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd)
    (hf : f ∈ ps.map Prod.fst) : Ctx where
  tree := Tree.ofEnt ps
  bd := bd
  focus := f
  good := Tree.ofEnt_good hb
  here := Tree.ofEnt_has hf
  thawed := fun _ ⟨_, hp⟩ => ⟨_, hp, by obtain ⟨_, _, rfl⟩ := Tree.ofEnt_at hp; rfl⟩

/-- The number of entries at a position, as `Tree.at` finds it. -/
def Tree.entAt : List (Pos × ℕ) → Pos → Option ℕ
  | [], _ => none
  | (q, n) :: ps, p => if p = q then some n else Tree.entAt ps p

/-- Entries included: each position of `ps` is in `ps'`, with at least as many entries. -/
def Tree.entLe (ps ps' : List (Pos × ℕ)) : Bool :=
  ps.all fun q => match Tree.entAt ps' q.1 with
    | some n' => decide (q.2 ≤ n')
    | none => false

theorem Tree.ofEnt_at_eq : ∀ (ps : List (Pos × ℕ)) (p : Pos),
    (Tree.ofEnt ps).at p = (Tree.entAt ps p).map Layer.ofN
  | [], _ => rfl
  | (q, n) :: ps, p => by
      change (if p = q then some (Layer.ofN n) else (Tree.ofEnt ps).at p) =
        (if p = q then some n else Tree.entAt ps p).map Layer.ofN
      match decEq p q with
      | isTrue e => rw [if_pos e, if_pos e]; rfl
      | isFalse e => rw [if_neg e, if_neg e]; exact Tree.ofEnt_at_eq ps p

theorem Layer.ofN_le {n n' : ℕ} (h : n ≤ n') : (Layer.ofN n).Le (Layer.ofN n') :=
  ⟨⟨List.replicate (n' - n) .base, by
      simp only [Layer.ofN]
      rw [← List.replicate_add, Nat.add_sub_cancel' h]⟩,
    fun _ _ h => h, fun _ h => h, fun h => h⟩

theorem Tree.ofEnt_le {ps ps' : List (Pos × ℕ)} (h : Tree.entLe ps ps' = true) :
    (Tree.ofEnt ps).Le (Tree.ofEnt ps') := fun p ℓ hp => by
  obtain ⟨n, hn, rfl⟩ := Tree.ofEnt_at hp
  have hq := List.all_eq_true.mp h _ hn
  simp only at hq
  split at hq
  · next n' e =>
      exact ⟨_, by rw [Tree.ofEnt_at_eq, e]; rfl, Layer.ofN_le (of_decide_eq_true hq)⟩
  · cases hq

/-- ⭐**Inclusion** of stage-2 contexts with one focus: positions included, each with at least as
    many entries (entries extend at the end, `Layer.Le`); the condition is checked by `rfl`. -/
theorem Ctx.inc_of_ofEnt {Δ Γ : Ctx} {ps ps' : List (Pos × ℕ)} (hΔ : Δ.tree = Tree.ofEnt ps)
    (hΓ : Γ.tree = Tree.ofEnt ps') (hf : Γ.focus = Δ.focus) (h : Tree.entLe ps ps' = true) :
    Δ.Inc Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofEnt_le h, hf, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofEnt_nextSlot, Tree.ofEnt_nextSlot]⟩

/-- The tree of one stage-2 context within another's. -/
theorem Ctx.in_of_ofEnt {Δ Γ : Ctx} {ps ps' : List (Pos × ℕ)} (hΔ : Δ.tree = Tree.ofEnt ps)
    (hΓ : Γ.tree = Tree.ofEnt ps') (h : Tree.entLe ps ps' = true) : Δ.In Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofEnt_le h, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofEnt_nextSlot, Tree.ofEnt_nextSlot]⟩

theorem HypsIn.nil (Γ : Ctx) : HypsIn ([] : List (Hyp σ)) Γ := fun _ h => by cases h

/-- Weakening twice is weakening once (as `QML_v14_Limit`'s, which this module does not import). -/
theorem WFF.wk_wk' {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') (φ : WFF σ Γ) :
    (φ.wk h).wk h' = φ.wk (h.trans h') :=
  eq_of_heq (WFF.move_move h.moves h'.moves (h.trans h').moves rfl (fun _ _ => rfl)
    (fun _ _ => rfl) φ)

/-- ⭐**A hypothesis re-seated**: `⟨Δ, ψ⟩` becomes `⟨Γ', φ⟩`, `φ` its weakening into `Γ'`, a
    context on `Γ`'s tree (at `Δ`'s focus), put first.  The other hypotheses must be in `H`.  (The
    exporter keeps each hypothesis at the smallest context it needs, so the same hypothesis is the
    same term on every line; `rehome` re-seats it at the focus before it is discharged, and an
    exported line with hypotheses re-seats each at its place of the line's tree, `Γ.atPos p`, as
    `Proof`'s `HypAt`s take them.) -/
def Proof.Raw.reseat {Γ Γ' Δ : Ctx} {H H' : List (Hyp σ)} {ψ : WFF σ Δ} {φ : WFF σ Γ'}
    {χ : WFF σ Γ} (hΔ : Δ.Inc Γ') (hΓ : Γ'.In Γ) (e : ψ.wk hΔ = φ) (hin : HypsIn H Γ)
    (hs : ∀ x ∈ H', x = ⟨Δ, ψ⟩ ∨ x ∈ H) (p : Proof.Raw σ Γ H' χ) :
    Proof.Raw σ Γ (⟨Γ', φ⟩ :: H) χ :=
  have p' : Proof.Raw σ Γ (⟨Δ, ψ⟩ :: H) χ := p.addHyps fun x hx =>
    (hs x hx).elim (fun h => h ▸ List.mem_cons_self) (List.mem_cons_of_mem _)
  Proof.Raw.cast (WFF.wk_self _ _) (.use (Ctx.Inc.refl Γ) (hin.cons (hΔ.in.trans hΓ))
    (fun i x hi hx =>
    match i, hi with
    | 0, hi => by
        cases Option.some.inj hi
        subst e
        have hI : Γ'.Inc (Δ.on Γ hx) := ⟨hΓ.tree, hΔ.focus.symm, hΓ.sd⟩
        have q := Proof.Raw.ax (H := ⟨Γ', ψ.wk hΔ⟩ :: H) List.mem_cons_self hI
        rw [WFF.wk_wk'] at q
        exact q
    | k + 1, hi => .ax (List.mem_cons_of_mem _ (List.mem_of_getElem? (l := H) (i := k) hi))
        (Ctx.inc_on hx)) p')

/-- ⭐**A hypothesis re-homed before it is discharged**: re-seated at the focus, as
    `→`-introduction, `∨`-elimination and `∃`-elimination take it. -/
def Proof.Raw.rehome {Γ Δ : Ctx} {H H' : List (Hyp σ)} {ψ : WFF σ Δ} {φ χ : WFF σ Γ}
    (hΔ : Δ.Inc Γ) (e : ψ.wk hΔ = φ) (hin : HypsIn H Γ) (hs : ∀ x ∈ H', x = ⟨Δ, ψ⟩ ∨ x ∈ H)
    (p : Proof.Raw σ Γ H' χ) : Proof.Raw σ Γ (⟨Γ, φ⟩ :: H) χ :=
  p.reseat hΔ (Ctx.In.refl Γ) e hin hs

end V14
