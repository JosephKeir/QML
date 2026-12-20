import QML.QML_v14_Full
import QML.QML_v14_MoveComp
import QML.QML_v14_EqHLaws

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

/-- ⭐**A list of positions closed under parents**, with the root: what a context's tree needs
    (`Tree.Good.root`, `Tree.Good.parent`); decidable, so the export proves it by `decide`. -/
abbrev PosClosed (ps : List Pos) : Prop := [] ∈ ps ∧ ∀ p ∈ ps, p.tail ∈ ps

/-- A tree whose positions are a closed list holds the root and every branch's parent. -/
theorem PosClosed.has {L : Tree} {ps : List Pos} (hc : PosClosed ps) (hat : ∀ p, L.Has p → p ∈ ps)
    (hhas : ∀ p ∈ ps, L.Has p) : L.Has [] ∧ ∀ b p, L.Has (b :: p) → L.Has p :=
  ⟨hhas _ hc.1, fun _ _ h => hhas _ (hc.2 _ (hat _ h))⟩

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

theorem Tree.ofPos_good {ps : List Pos} {bd : ℕ} (h : ∀ p ∈ ps, ∀ d ∈ p, d < bd)
    (hc : PosClosed ps) : (Tree.ofPos ps).Good bd where
  boxes := fun _ ⟨_, hp⟩ d hd => h _ (Tree.ofPos_at hp).1 d hd
  opened := fun _ _ hp y hy => by rw [(Tree.ofPos_at hp).2] at hy; cases hy
  supp := fun r T hr => by rw [Tree.ofPos_entry] at hr; cases hr
  wf := fun r T hr => by rw [Tree.ofPos_entry] at hr; cases hr
  root := (hc.has (fun _ ⟨_, hp⟩ => (Tree.ofPos_at hp).1) fun _ => Tree.ofPos_has).1
  parent := (hc.has (fun _ ⟨_, hp⟩ => (Tree.ofPos_at hp).1) fun _ => Tree.ofPos_has).2

theorem Tree.ofPos_nextSlot : ∀ ps : List Pos, (Tree.ofPos ps).nextSlot = 0
  | [] => rfl
  | _ :: ps => by
      simp only [Tree.ofPos, List.map_cons, Tree.nextSlot]
      exact Tree.ofPos_nextSlot ps

/-- ⭐**A stage-1 context**: empty layers at `ps`, `bd` branches opened, the focus at `f`. -/
def Ctx.ofPos (ps : List Pos) (bd : ℕ) (f : Pos) (hb : ∀ p ∈ ps, ∀ d ∈ p, d < bd) (hf : f ∈ ps)
    (hc : PosClosed ps) : Ctx where
  tree := Tree.ofPos ps
  bd := bd
  focus := f
  good := Tree.ofPos_good hb hc
  here := Tree.ofPos_has hf
  thawed := fun _ ⟨_, hp⟩ => ⟨_, hp, by rw [(Tree.ofPos_at hp).2]⟩

/-- The root context is of this form. -/
theorem Ctx.ofPos_root (hb : ∀ p ∈ [([] : Pos)], ∀ d ∈ p, d < 0) (hf : ([] : Pos) ∈ [[]])
    (hc : PosClosed [[]]) : Ctx.ofPos [[]] 0 [] hb hf hc = Ctx.root := rfl

theorem Tree.ofPos_le {ps ps' : List Pos} (h : ∀ p ∈ ps, p ∈ ps') :
    (Tree.ofPos ps).Le (Tree.ofPos ps') := fun _ _ hp => by
  obtain ⟨hmem, e⟩ := Tree.ofPos_at hp
  obtain ⟨ℓ', hℓ'⟩ := Tree.ofPos_has (h _ hmem)
  exact ⟨ℓ', hℓ', by rw [e, (Tree.ofPos_at hℓ').2]; exact .refl _⟩

/-- ⭐**Inclusion** of stage-1 contexts with one focus: the positions included. -/
theorem Ctx.ofPos_inc {ps ps' : List Pos} {bd bd' : ℕ} {f : Pos} {hb hf hc hb' hf' hc'}
    (h : ∀ p ∈ ps, p ∈ ps') : (Ctx.ofPos ps bd f hb hf hc).Inc (Ctx.ofPos ps' bd' f hb' hf' hc') :=
  ⟨Tree.ofPos_le h, rfl, by
    change (Tree.ofPos ps).nextSlot = (Tree.ofPos ps').nextSlot
    rw [Tree.ofPos_nextSlot, Tree.ofPos_nextSlot]⟩

/-- The tree of one stage-1 context within another's. -/
theorem Ctx.ofPos_in {ps ps' : List Pos} {bd bd' : ℕ} {f f' : Pos} {hb hf hc hb' hf' hc'}
    (h : ∀ p ∈ ps, p ∈ ps') :
    (Ctx.ofPos ps bd f hb hf hc).In (Ctx.ofPos ps' bd' f' hb' hf' hc') :=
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

theorem Tree.ofEnt_has_mem {ps : List (Pos × ℕ)} (p : Pos) (h : (Tree.ofEnt ps).Has p) :
    p ∈ ps.map Prod.fst :=
  let ⟨_, hp⟩ := h
  let ⟨_, hn, _⟩ := Tree.ofEnt_at hp
  List.mem_map_of_mem hn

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

theorem Tree.ofEnt_good {ps : List (Pos × ℕ)} {bd : ℕ} (h : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd)
    (hc : PosClosed (ps.map Prod.fst)) : (Tree.ofEnt ps).Good bd where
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
  root := (hc.has Tree.ofEnt_has_mem fun _ => Tree.ofEnt_has).1
  parent := (hc.has Tree.ofEnt_has_mem fun _ => Tree.ofEnt_has).2

theorem Tree.ofEnt_nextSlot : ∀ ps : List (Pos × ℕ), (Tree.ofEnt ps).nextSlot = 0
  | [] => rfl
  | _ :: ps => by
      simp only [Tree.ofEnt, List.map_cons, Tree.nextSlot]
      exact Tree.ofEnt_nextSlot ps

/-- ⭐**A stage-2 context**: `n` base entries at each listed position `(p, n)`, `bd` branches
    opened, the focus at `f`.  `∀`-introduction's and `∃`-elimination's premise context
    (`Ctx.addEntry`) is again of this form, definitionally. -/
def Ctx.ofEnt (ps : List (Pos × ℕ)) (bd : ℕ) (f : Pos) (hb : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd)
    (hf : f ∈ ps.map Prod.fst) (hc : PosClosed (ps.map Prod.fst)) : Ctx where
  tree := Tree.ofEnt ps
  bd := bd
  focus := f
  good := Tree.ofEnt_good hb hc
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

/-! ## Stage 3: typed entries (plan `docs/web-tool-plan.md` §10.6)

Variables of any type: a layer's entries are types.  ⭐`Ctx.ofTy ps bd f` has the entries listed
at each `(p, Ts)`; their types are checked well formed on the positions alone
(`Tree.ofPos`), since types mention no object and the context's own goodness cannot be used
while it is being built.  `Tree.WfTy`'s `ν` case quantifies over every fresh branch, so
⭐`Tree.WfTy.nu_of_bd` takes the body at the next branch `bd` alone (moved to any other, as
`Tree.WfTy.move` does), with the body supported in the tree.  Inclusion is checked by `rfl`
(`Tree.tyLe`, a prefix test by `decEq`).  Addresses through slots and steps, `nutm`/`atm`/`pair`
terms and instantiation through them all unfold on concrete formulas (the spike: converse Barcan
for necessary objects, `∀E` at `□c`, at an η-long variable and at a pair). -/

/-- `ν.B` well formed from its body at the next branch `bd` alone, the body supported in `L`. -/
theorem Tree.WfTy.nu_of_bd {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} (hp : L.Has p) {B : Ty}
    (hs : B.Supp L.Has L.HasRoot 1) (h : ∀ f, (L.add (bd :: p) f).WfTy p (B.inst 0 (bd :: p))) :
    L.WfTy p (.nu B) := by
  refine .nu fun b' hb' f => ?_
  have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
  have hold : ∀ q, L.Has q → upd (fun q => q) (bd :: p) (b' :: p) q = q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  have ih' := (h f).move ((Tree.Moves.of_le (Tree.Le.refl L)).addFreshB hg hb' hp (f := f)
    (f' := f) (fun e => e)) (hg.addB hp (Nat.le_refl _) f) (hg.addF hp hb' f)
    ((Tree.le_add hc f).sk.has _ hp)
  rw [hold p hp, Ty.inst_move, upd_self, Ty.move_congr (ρ' := fun q => q)
    (ν' := fun r => r.name) hold (fun r hr => ⟨hold _ hr.has, rfl⟩) hs, Ty.move_id] at ih'
  exact ih'

/-- A layer with the given entries. -/
def Layer.ofTys (Ts : List Ty) : Layer := { entries := Ts }

/-- Layers with typed entries at the given positions. -/
def Tree.ofTy (ps : List (Pos × List Ty)) : Tree := ps.map fun q => (q.1, Layer.ofTys q.2)

theorem Tree.ofTy_at {ps : List (Pos × List Ty)} {p : Pos} {ℓ : Layer}
    (h : (Tree.ofTy ps).at p = some ℓ) : ∃ Ts, (p, Ts) ∈ ps ∧ ℓ = Layer.ofTys Ts := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.ofTy, List.map_cons, Tree.at] at h
      split_ifs at h with e
      · exact ⟨q.2, e ▸ List.mem_cons_self, (Option.some.inj h).symm⟩
      · obtain ⟨Ts, hT, e'⟩ := ih h
        exact ⟨Ts, List.mem_cons_of_mem _ hT, e'⟩

theorem Tree.ofTy_has {ps : List (Pos × List Ty)} {p : Pos} (h : p ∈ ps.map Prod.fst) :
    (Tree.ofTy ps).Has p := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.Has, Tree.ofTy, List.map_cons, Tree.at]
      by_cases e : p = q.1
      · exact ⟨_, if_pos e⟩
      · rw [if_neg e]
        exact ih ((List.mem_cons.mp h).resolve_left e)

/-- The positions alone, with empty layers, are within the typed tree. -/
theorem Tree.ofPos_le_ofTy : ∀ ps : List (Pos × List Ty),
    (Tree.ofPos (ps.map Prod.fst)).Le (Tree.ofTy ps)
  | [], _, _, h => by cases h
  | q :: ps, p, ℓ, h => by
      simp only [Tree.ofPos, Tree.ofTy, List.map_cons, Tree.at] at h ⊢
      split_ifs at h ⊢ with e
      · cases h
        exact ⟨_, rfl, Layer.new_le false fun _ => rfl⟩
      · exact Tree.ofPos_le_ofTy ps p ℓ h

theorem Tree.ofTy_has_mem {ps : List (Pos × List Ty)} (p : Pos) (h : (Tree.ofTy ps).Has p) :
    p ∈ ps.map Prod.fst :=
  let ⟨_, hp⟩ := h
  let ⟨_, hn, _⟩ := Tree.ofTy_at hp
  List.mem_map_of_mem hn

theorem Tree.ofTy_entry {ps : List (Pos × List Ty)} {r : Root} {T : Ty}
    (h : (Tree.ofTy ps).entry r = some T) : ∃ Ts, (r.pos, Ts) ∈ ps ∧ T ∈ Ts := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry] at h <;>
    cases hp : (Tree.ofTy ps).at p with
    | none => rw [hp] at h; cases h
    | some ℓ =>
        rw [hp] at h
        obtain ⟨Ts, hT, rfl⟩ := Tree.ofTy_at hp
        first
        | exact ⟨Ts, hT, List.mem_of_getElem? h⟩
        | cases h

/-- ⭐A typed tree is good when its entries' types are well formed on its positions alone. -/
theorem Tree.ofTy_good {ps : List (Pos × List Ty)} {bd : ℕ} (hb : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd)
    (hc : PosClosed (ps.map Prod.fst))
    (hw : ∀ q ∈ ps, ∀ T ∈ q.2, (Tree.ofPos (ps.map Prod.fst)).WfTy q.1 T) :
    (Tree.ofTy ps).Good bd :=
  have hb' : ∀ p ∈ ps.map Prod.fst, ∀ d ∈ p, d < bd := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hb q hq
  { boxes := fun _ ⟨_, hp⟩ d hd =>
      let ⟨_, hn, _⟩ := Tree.ofTy_at hp
      hb _ hn d hd
    opened := fun _ _ hp y hy => by
      obtain ⟨_, _, rfl⟩ := Tree.ofTy_at hp
      cases hy
    supp := fun r T hr => by
      obtain ⟨Ts, hq, hT⟩ := Tree.ofTy_entry hr
      exact (Tree.ofPos_le_ofTy ps).suppTy ((hw _ hq T hT).supp (Tree.ofPos_good hb' hc)
        (Tree.ofPos_has (List.mem_map_of_mem hq)))
    wf := fun r T hr => by
      obtain ⟨Ts, hq, hT⟩ := Tree.ofTy_entry hr
      exact (hw _ hq T hT).mono (Tree.ofPos_le_ofTy ps)
    root := (hc.has Tree.ofTy_has_mem fun _ => Tree.ofTy_has).1
    parent := (hc.has Tree.ofTy_has_mem fun _ => Tree.ofTy_has).2 }

/-- ⭐**A stage-3 context**: typed entries at each listed position. -/
def Ctx.ofTy (ps : List (Pos × List Ty)) (bd : ℕ) (f : Pos) (hb : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd)
    (hf : f ∈ ps.map Prod.fst) (hc : PosClosed (ps.map Prod.fst))
    (hw : ∀ q ∈ ps, ∀ T ∈ q.2, (Tree.ofPos (ps.map Prod.fst)).WfTy q.1 T) : Ctx where
  tree := Tree.ofTy ps
  bd := bd
  focus := f
  good := Tree.ofTy_good hb hc hw
  here := Tree.ofTy_has hf
  thawed := fun _ ⟨_, hp⟩ => ⟨_, hp, by obtain ⟨_, _, rfl⟩ := Tree.ofTy_at hp; rfl⟩

/-- A prefix test on type lists, by `decEq`. -/
def Ty.preB : List Ty → List Ty → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a = b) && Ty.preB as bs

theorem Ty.preB_prefix : ∀ {l l' : List Ty}, Ty.preB l l' = true → l <+: l'
  | [], l', _ => List.nil_prefix
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
      simp only [Ty.preB, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact List.cons_prefix_cons.mpr ⟨rfl, Ty.preB_prefix h⟩

/-- The entries at a position, as `Tree.at` finds them. -/
def Tree.tyAt : List (Pos × List Ty) → Pos → Option (List Ty)
  | [], _ => none
  | (q, Ts) :: ps, p => if p = q then some Ts else Tree.tyAt ps p

/-- Typed entries included: each position of `ps` in `ps'`, its entries a prefix there. -/
def Tree.tyLe (ps ps' : List (Pos × List Ty)) : Bool :=
  ps.all fun q => match Tree.tyAt ps' q.1 with
    | some Ts' => Ty.preB q.2 Ts'
    | none => false

theorem Tree.ofTy_at_eq : ∀ (ps : List (Pos × List Ty)) (p : Pos),
    (Tree.ofTy ps).at p = (Tree.tyAt ps p).map Layer.ofTys
  | [], _ => rfl
  | (q, Ts) :: ps, p => by
      change (if p = q then some (Layer.ofTys Ts) else (Tree.ofTy ps).at p) =
        (if p = q then some Ts else Tree.tyAt ps p).map Layer.ofTys
      match decEq p q with
      | isTrue e => rw [if_pos e, if_pos e]; rfl
      | isFalse e => rw [if_neg e, if_neg e]; exact Tree.ofTy_at_eq ps p

theorem Tree.ofTy_le {ps ps' : List (Pos × List Ty)} (h : Tree.tyLe ps ps' = true) :
    (Tree.ofTy ps).Le (Tree.ofTy ps') := fun p ℓ hp => by
  obtain ⟨Ts, hn, rfl⟩ := Tree.ofTy_at hp
  have hq := List.all_eq_true.mp h _ hn
  simp only at hq
  split at hq
  · next Ts' e =>
      exact ⟨Layer.ofTys Ts', by rw [Tree.ofTy_at_eq, e]; rfl,
        ⟨Ty.preB_prefix hq, fun _ _ h => h, fun _ h => h, fun h => h⟩⟩
  · cases hq

theorem Tree.ofTy_nextSlot : ∀ ps : List (Pos × List Ty), (Tree.ofTy ps).nextSlot = 0
  | [] => rfl
  | _ :: ps => by
      simp only [Tree.ofTy, List.map_cons, Tree.nextSlot]
      exact Tree.ofTy_nextSlot ps

/-- ⭐**Inclusion** of stage-3 contexts with one focus, checked by `rfl`. -/
theorem Ctx.inc_of_ofTy {Δ Γ : Ctx} {ps ps' : List (Pos × List Ty)} (hΔ : Δ.tree = Tree.ofTy ps)
    (hΓ : Γ.tree = Tree.ofTy ps') (hf : Γ.focus = Δ.focus) (h : Tree.tyLe ps ps' = true) :
    Δ.Inc Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofTy_le h, hf, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofTy_nextSlot, Tree.ofTy_nextSlot]⟩

theorem Ctx.in_of_ofTy {Δ Γ : Ctx} {ps ps' : List (Pos × List Ty)} (hΔ : Δ.tree = Tree.ofTy ps)
    (hΓ : Γ.tree = Tree.ofTy ps') (h : Tree.tyLe ps ps' = true) : Δ.In Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofTy_le h, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofTy_nextSlot, Tree.ofTy_nextSlot]⟩

/-! ### Well-formed types at a view, for the exporter

The exporter writes a quantifier's `hT : Γ.toView.WfTy T` inside a formula, where the context has
no name: these forms find the view from the expected type, its goodness and next branch with it. -/

theorem View.wfTy_base {V : View} : V.WfTy .base := .base
theorem View.wfTy_unit {V : View} : V.WfTy .unit := .unit
theorem View.wfTy_prod {V : View} {A B : V14.Ty} (ha : V.WfTy A) (hb : V.WfTy B) :
    V.WfTy (.prod A B) :=
  .prod ha hb

/-- `@t A`: an arrow to `t`, and `A` at `t`. -/
theorem View.wfTy_at {V : View} {t : Pos} {A : V14.Ty} (ha : V.tree.Arrow V.focus t)
    (h : (V.at t ha.has.2).WfTy A) : V.WfTy (.at (.free t) A) :=
  .at ha h

/-- ⭐`ν.B`: the body at the next branch of the focus (frozen or not), supported in the tree. -/
theorem View.wfTy_nu {V : View} {B : V14.Ty} (hs : B.Supp V.tree.Has V.tree.HasRoot 1)
    (h : ∀ f, (V.addChild V.focus V.here f).WfTy (B.inst 0 (V.newAt V.focus))) : V.WfTy (.nu B) :=
  Tree.WfTy.nu_of_bd V.good V.here hs h

/-! ## Stage 4a: possible objects (plan `docs/web-tool-plan.md` §11.4)

`◇A` is well formed from its body at the next branch alone, read there (⭐`Tree.WfTy.dia_of_bd`,
`View.wfTy_dia`), as `ν.B` is.  ⭐`Ctx.ofTO ps bd f` adds the contents opened at each position (a
layer's `opened`); each must live there and be a possible content of the tree (`Tree.Wit`, which
does not need the tree's goodness).  Inclusion is checked by `rfl` (`Tree.toLe`: entries a prefix,
openings a subset, by `decEq`).  The spike: `◇⁰E` with `∃I` at an opened content, `◇⁰I`, and `∀E`
at a possible object written η-long (`Term.diatm`), all by unfolding (`propext`, `Quot.sound`). -/

/-- `◇A` well formed from its body at the next branch `bd` alone (the body read at the branch). -/
theorem Tree.WfTy.dia_of_bd {L : Tree} {bd : ℕ} (hg : L.Good bd) {p : Pos} (hp : L.Has p) {A : Ty}
    (hs : A.Supp L.Has L.HasRoot 1)
    (h : ∀ f, (L.add (bd :: p) f).WfTy (bd :: p) (A.inst 0 (bd :: p))) : L.WfTy p (.dia A) := by
  refine .dia fun b' hb' f => ?_
  have hc : ¬ L.Has (bd :: p) := fun h' => hg.freshB (Nat.le_refl _) _ h' List.mem_cons_self
  have hold : ∀ q, L.Has q → upd (fun q => q) (bd :: p) (b' :: p) q = q := fun q hq =>
    upd_ne fun e => hc (e ▸ hq)
  have ih' := (h f).move ((Tree.Moves.of_le (Tree.Le.refl L)).addFreshB hg hb' hp (f := f)
    (f' := f) (fun e => e)) (hg.addB hp (Nat.le_refl _) f) (hg.addF hp hb' f)
    ⟨Layer.new f, if_pos rfl⟩
  rw [upd_self, Ty.inst_move, upd_self, Ty.move_congr (ρ' := fun q => q)
    (ν' := fun r => r.name) hold (fun r hr => ⟨hold _ hr.has, rfl⟩) hs, Ty.move_id] at ih'
  exact ih'

/-- ⭐`◇A` at a view: the body at the next branch of the focus, read there. -/
theorem View.wfTy_dia {V : View} {A : V14.Ty} (hs : A.Supp V.tree.Has V.tree.HasRoot 1)
    (h : ∀ f, ((V.addChild V.focus V.here f).at (V.newAt V.focus)
      (V.arrow_addChild V.focus V.here f).has.2).WfTy (A.inst 0 (V.newAt V.focus))) :
    V.WfTy (.dia A) :=
  Tree.WfTy.dia_of_bd V.good V.here hs h

/-! ### Layers with openings -/

def Layer.ofTO (Ts : List Ty) (Os : List Addr) : Layer := { entries := Ts, opened := Os }
def Tree.ofTO (ps : List (Pos × List Ty × List Addr)) : Tree :=
  ps.map fun q => (q.1, Layer.ofTO q.2.1 q.2.2)

theorem Tree.ofTO_at {ps : List (Pos × List Ty × List Addr)} {p : Pos} {ℓ : Layer}
    (h : (Tree.ofTO ps).at p = some ℓ) : ∃ q ∈ ps, q.1 = p ∧ ℓ = Layer.ofTO q.2.1 q.2.2 := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.ofTO, List.map_cons, Tree.at] at h
      split_ifs at h with e
      · exact ⟨q, List.mem_cons_self, e.symm, (Option.some.inj h).symm⟩
      · obtain ⟨q', hq, e', e''⟩ := ih h
        exact ⟨q', List.mem_cons_of_mem _ hq, e', e''⟩

theorem Tree.ofTO_has {ps : List (Pos × List Ty × List Addr)} {p : Pos} (h : p ∈ ps.map Prod.fst) :
    (Tree.ofTO ps).Has p := by
  induction ps with
  | nil => cases h
  | cons q ps ih =>
      simp only [Tree.Has, Tree.ofTO, List.map_cons, Tree.at]
      by_cases e : p = q.1
      · exact ⟨_, if_pos e⟩
      · rw [if_neg e]
        exact ih ((List.mem_cons.mp h).resolve_left e)

theorem Tree.ofPos_le_ofTO : ∀ ps : List (Pos × List Ty × List Addr),
    (Tree.ofPos (ps.map Prod.fst)).Le (Tree.ofTO ps)
  | [], _, _, h => by cases h
  | q :: ps, p, ℓ, h => by
      simp only [Tree.ofPos, Tree.ofTO, List.map_cons, Tree.at] at h ⊢
      split_ifs at h ⊢ with e
      · cases h
        exact ⟨_, rfl, Layer.new_le false fun _ => rfl⟩
      · exact Tree.ofPos_le_ofTO ps p ℓ h

theorem Tree.ofTO_has_mem {ps : List (Pos × List Ty × List Addr)} (p : Pos)
    (h : (Tree.ofTO ps).Has p) : p ∈ ps.map Prod.fst :=
  let ⟨_, hp⟩ := h
  let ⟨_, hq, e, _⟩ := Tree.ofTO_at hp
  e ▸ List.mem_map_of_mem hq

theorem Tree.ofTO_entry {ps : List (Pos × List Ty × List Addr)} {r : Root} {T : Ty}
    (h : (Tree.ofTO ps).entry r = some T) : ∃ q ∈ ps, q.1 = r.pos ∧ T ∈ q.2.1 := by
  obtain ⟨p, n | d⟩ := r <;> simp only [Tree.entry] at h <;>
    cases hp : (Tree.ofTO ps).at p with
    | none => rw [hp] at h; cases h
    | some ℓ =>
        rw [hp] at h
        obtain ⟨q, hq, e, rfl⟩ := Tree.ofTO_at hp
        first
        | exact ⟨q, hq, e, List.mem_of_getElem? h⟩
        | cases h

/-- ⭐A tree with typed entries and opened contents is good when the entries' types are well
    formed on the positions alone and each opened content lives at its layer, a possible content
    of the tree. -/
theorem Tree.ofTO_good {ps : List (Pos × List Ty × List Addr)} {bd : ℕ}
    (hb : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd) (hc : PosClosed (ps.map Prod.fst))
    (hw : ∀ q ∈ ps, ∀ T ∈ q.2.1, (Tree.ofPos (ps.map Prod.fst)).WfTy q.1 T)
    (ho : ∀ q ∈ ps, ∀ y ∈ q.2.2, y.pos = .free q.1 ∧ ∃ X, (Tree.ofTO ps).Wit y X) :
    (Tree.ofTO ps).Good bd :=
  have hb' : ∀ p ∈ ps.map Prod.fst, ∀ d ∈ p, d < bd := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact hb q hq
  { boxes := fun _ ⟨_, hp⟩ d hd =>
      let ⟨q, hq, e, _⟩ := Tree.ofTO_at hp
      hb q hq d (e ▸ hd)
    opened := fun _ _ hp y hy => by
      obtain ⟨q, hq, rfl, rfl⟩ := Tree.ofTO_at hp
      exact ho q hq y hy
    supp := fun r T hr => by
      obtain ⟨q, hq, e, hT⟩ := Tree.ofTO_entry hr
      exact (Tree.ofPos_le_ofTO ps).suppTy ((hw q hq T hT).supp (Tree.ofPos_good hb' hc)
        (Tree.ofPos_has (List.mem_map_of_mem hq)))
    wf := fun r T hr => by
      obtain ⟨q, hq, e, hT⟩ := Tree.ofTO_entry hr
      exact e ▸ (hw q hq T hT).mono (Tree.ofPos_le_ofTO ps)
    root := (hc.has Tree.ofTO_has_mem fun _ => Tree.ofTO_has).1
    parent := (hc.has Tree.ofTO_has_mem fun _ => Tree.ofTO_has).2 }

def Ctx.ofTO (ps : List (Pos × List Ty × List Addr)) (bd : ℕ) (f : Pos)
    (hb : ∀ q ∈ ps, ∀ d ∈ q.1, d < bd) (hf : f ∈ ps.map Prod.fst)
    (hc : PosClosed (ps.map Prod.fst))
    (hw : ∀ q ∈ ps, ∀ T ∈ q.2.1, (Tree.ofPos (ps.map Prod.fst)).WfTy q.1 T)
    (ho : ∀ q ∈ ps, ∀ y ∈ q.2.2, y.pos = .free q.1 ∧ ∃ X, (Tree.ofTO ps).Wit y X) : Ctx where
  tree := Tree.ofTO ps
  bd := bd
  focus := f
  good := Tree.ofTO_good hb hc hw ho
  here := Tree.ofTO_has hf
  thawed := fun _ ⟨_, hp⟩ => ⟨_, hp, by obtain ⟨_, _, _, rfl⟩ := Tree.ofTO_at hp; rfl⟩

/-- Membership in a list of addresses, by `decEq`. -/
def Addr.memB (y : Addr) : List Addr → Bool
  | [] => false
  | z :: zs => decide (y = z) || Addr.memB y zs

theorem Addr.memB_mem {y : Addr} : ∀ {l : List Addr}, Addr.memB y l = true → y ∈ l
  | [], h => by cases h
  | z :: zs, h => by
      simp only [Addr.memB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (Addr.memB_mem h)

/-- The entries and openings at a position, as `Tree.at` finds them. -/
def Tree.toAt : List (Pos × List Ty × List Addr) → Pos → Option (List Ty × List Addr)
  | [], _ => none
  | (q, e) :: ps, p => if p = q then some e else Tree.toAt ps p

/-- Included: each position of `ps` in `ps'`, its entries a prefix there, its openings there. -/
def Tree.toLe (ps ps' : List (Pos × List Ty × List Addr)) : Bool :=
  ps.all fun q => match Tree.toAt ps' q.1 with
    | some e => Ty.preB q.2.1 e.1 && q.2.2.all fun y => Addr.memB y e.2
    | none => false

theorem Tree.ofTO_at_eq : ∀ (ps : List (Pos × List Ty × List Addr)) (p : Pos),
    (Tree.ofTO ps).at p = (Tree.toAt ps p).map fun e => Layer.ofTO e.1 e.2
  | [], _ => rfl
  | (q, e) :: ps, p => by
      change (if p = q then some (Layer.ofTO e.1 e.2) else (Tree.ofTO ps).at p) =
        (if p = q then some e else Tree.toAt ps p).map fun e => Layer.ofTO e.1 e.2
      match decEq p q with
      | isTrue h => rw [if_pos h, if_pos h]; rfl
      | isFalse h => rw [if_neg h, if_neg h]; exact Tree.ofTO_at_eq ps p

theorem Tree.ofTO_le {ps ps' : List (Pos × List Ty × List Addr)} (h : Tree.toLe ps ps' = true) :
    (Tree.ofTO ps).Le (Tree.ofTO ps') := fun p ℓ hp => by
  obtain ⟨q, hn, rfl, rfl⟩ := Tree.ofTO_at hp
  have hq := List.all_eq_true.mp h _ hn
  simp only at hq
  split at hq
  · next e he =>
      simp only [Bool.and_eq_true, List.all_eq_true] at hq
      exact ⟨Layer.ofTO e.1 e.2, by rw [Tree.ofTO_at_eq, he]; rfl,
        ⟨Ty.preB_prefix hq.1, fun _ _ h => h, fun y hy => Addr.memB_mem (hq.2 y hy), fun h => h⟩⟩
  · cases hq

theorem Tree.ofTO_nextSlot : ∀ ps : List (Pos × List Ty × List Addr), (Tree.ofTO ps).nextSlot = 0
  | [] => rfl
  | _ :: ps => by
      simp only [Tree.ofTO, List.map_cons, Tree.nextSlot]
      exact Tree.ofTO_nextSlot ps

theorem Ctx.inc_of_ofTO {Δ Γ : Ctx} {ps ps' : List (Pos × List Ty × List Addr)}
    (hΔ : Δ.tree = Tree.ofTO ps) (hΓ : Γ.tree = Tree.ofTO ps') (hf : Γ.focus = Δ.focus)
    (h : Tree.toLe ps ps' = true) : Δ.Inc Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofTO_le h, hf, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofTO_nextSlot, Tree.ofTO_nextSlot]⟩

theorem Ctx.in_of_ofTO {Δ Γ : Ctx} {ps ps' : List (Pos × List Ty × List Addr)}
    (hΔ : Δ.tree = Tree.ofTO ps) (hΓ : Γ.tree = Tree.ofTO ps') (h : Tree.toLe ps ps' = true) :
    Δ.In Γ :=
  ⟨hΔ ▸ hΓ ▸ Tree.ofTO_le h, by
    change Δ.tree.nextSlot = Γ.tree.nextSlot
    rw [hΔ, hΓ, Tree.ofTO_nextSlot, Tree.ofTO_nextSlot]⟩

/-! ## Stage 4b: `≡` and `Term.eta` that compute (plan §11.4 item 3)

`WFF.eqH` (`≡`) and `Term.eta` recurse on the type through `B.inst 0 c`, by well-founded
recursion, so Lean does not unfold them on concrete formulas.  Their copies with fuel recurse on a
natural number and do; with no fuel left they fall back on the originals, so each equals its
original for every fuel (⭐`WFF.eqH_eqHF`, ⭐`Term.eta_etaF`), and with the type's size as fuel
it computes all the way.  The exporter states a line with `≡` in full and bridges to Lean's
derived proofs (`Proof.Raw.eqH_refl`, `leibniz`, the laws' formulas) by casting along these.
-/

/-- ⭐**`≡` with fuel**: `WFF.eqH`'s recursion on a number; `WFF.eqH` itself when it runs out. -/
def WFF.eqHF : ℕ → (T : Ty) → {Γ : Ctx} → Term σ Γ.toView T → Term σ Γ.toView T → WFF σ Γ
  | 0, T, _, t, s => WFF.eqH T t s
  | _ + 1, .base, _, t, s => .eq t s
  | _ + 1, .unit, _, _, _ => .top
  | n + 1, .prod A B, _, .pair t₁ t₂, .pair s₁ s₂ =>
      .and (WFF.eqHF n A t₁ s₁) (WFF.eqHF n B t₂ s₂)
  | n + 1, .nu B, Γ, t, s =>
      .nu Γ.focus Γ.here (WFF.eqHF n (B.inst 0 Γ.toView.c)
        (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
          (Tree.le_add_thaw _ _) t.nuBody)
        (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
          (Tree.le_add_thaw _ _) s.nuBody))
  | n + 1, .at _ A, _, .atm p ha u, .atm _ _ v => .goto p ha (WFF.eqHF n A u v)
  | n + 1, .dia A, Γ, t, s =>
      .box (.imp (.or (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty) .top)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont s.diaHeld_ty) .top))
        (.opn (Γ.cont t.diaHeld) (Γ.wit_cont t.diaHeld_ty)
          (.opn (Γ.cont s.diaHeld) (Γ.wit_cont₂ t.diaHeld_ty s.diaHeld_ty)
            (WFF.eqHF n (A.inst 0 Γ.toView.c)
              (Term.wkTo (V := Γ.toView.diaBody _ t.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
                (Γ.le_diaXX₁ t.diaHeld_ty s.diaHeld_ty) t.diaBodyTm)
              (Term.wkTo (V := Γ.toView.diaBody _ s.diaHeld_ty)
                (W := (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).toView) rfl
                (Γ.le_diaXX₂ t.diaHeld_ty s.diaHeld_ty) s.diaBodyTm)))))

/-- ⭐**`≡` is `≡` with any fuel.** -/
theorem WFF.eqH_eqHF : ∀ (n : ℕ) (T : Ty) {Γ : Ctx} (t s : Term σ Γ.toView T),
    WFF.eqH T t s = WFF.eqHF n T t s
  | 0, _, _, _, _ => rfl
  | _ + 1, .base, _, _, _ => by rw [WFF.eqH]; rfl
  | _ + 1, .unit, _, _, _ => by rw [WFF.eqH]; rfl
  | n + 1, .prod A B, _, .pair t₁ t₂, .pair s₁ s₂ => by
      rw [WFF.eqH, WFF.eqH_eqHF n A, WFF.eqH_eqHF n B]; rfl
  | n + 1, .nu B, _, t, s => by
      rw [WFF.eqH_nu, WFF.eqHNu, WFF.eqH_eqHF n]; rfl
  | n + 1, .at _ A, _, .atm _ _ u, .atm _ _ v => by
      rw [WFF.eqH, WFF.eqH_eqHF n A]; rfl
  | n + 1, .dia A, _, t, s => by
      rw [WFF.eqH_dia_both, WFF.eqHDiaBoth, WFF.eqH_eqHF n]; rfl

/-- ⭐**`≡` computes with its type's size as fuel**: the exporter's cast for `≡`. -/
theorem WFF.eqH_size {T : Ty} {Γ : Ctx} (t s : Term σ Γ.toView T) :
    WFF.eqH T t s = WFF.eqHF T.size T t s :=
  WFF.eqH_eqHF _ _ _ _

/-- ⭐**`Term.eta` with fuel**: its recursion on a number; `Term.eta` itself when it runs out. -/
def Term.etaF {σ : Signature} : ℕ → (T : Ty) → {V : View} → (w : Addr) → V.Ty w T →
    V.tree.WfTy V.focus T → Term σ V T
  | 0, T, _, w, h, hT => Term.eta T w h hT
  | _ + 1, .base, _, w, h, _ => .var w h
  | _ + 1, .unit, _, _, _, _ => .unit
  | n + 1, .prod A B, _, w, h, hT =>
      .pair (Term.etaF n A (.step w .fst) ⟨h.1, B, h.2⟩ hT.prod_inv.1)
        (Term.etaF n B (.step w .snd) ⟨h.1, A, h.2⟩ hT.prod_inv.2)
  | n + 1, .nu B, V, w, h, hT =>
      have e : (B.inst 0 V.c).abst 0 V.c = B :=
        Ty.abst_inst (V.not_has_bd V.focus) 0 B (V.good.ref h.2).2
      e ▸ .nutm (Term.etaF n (B.inst 0 V.c) (V := V.child) (.step w (.app (.free V.c)))
        (View.ty_app h) (hT.nu_inv V.bd (V.good.freshB (Nat.le_refl _)) true))
  | n + 1, .at (.free t) A, V, w, h, hT =>
      .atm t hT.at_inv.1
        (Term.etaF n A (V := V.at t hT.at_inv.1.has.2) (.step w (.at (.free t))) ⟨rfl, h.2⟩
          hT.at_inv.2)
  | _ + 1, .at (.bnd _) _, _, _, _, hT => absurd hT Tree.WfTy.not_at_bnd
  | n + 1, .dia A, V, w, h, hT =>
      have hA := hT.dia_inv V.bd (V.good.freshB (Nat.le_refl _)) true
      have e : (A.inst 0 V.c).abst 0 V.c = A :=
        Ty.abst_inst (V.not_has_bd V.focus) 0 A (V.good.ref h.2).2
      e ▸ .diatm w ⟨A, h⟩ hA
        (Term.etaF n (A.inst 0 V.c) (V := V.diaBody w ⟨A, h⟩) (V.contC w) (View.ty_contC h)
          (hA.mono (Tree.le_openW V.child.tree (V.contC w))))

/-- ⭐**`Term.eta` is `Term.eta` with any fuel.** -/
theorem Term.eta_etaF {σ : Signature} : ∀ (n : ℕ) (T : Ty) {V : View} (w : Addr) (h : V.Ty w T)
    (hT : V.tree.WfTy V.focus T), (Term.eta T w h hT : Term σ V T) = Term.etaF n T w h hT
  | 0, _, _, _, _, _ => rfl
  | _ + 1, .base, _, _, _, _ => by rw [Term.eta]; rfl
  | _ + 1, .unit, _, _, _, _ => by rw [Term.eta]; rfl
  | n + 1, .prod A B, _, _, _, _ => by
      rw [Term.eta, Term.eta_etaF n A, Term.eta_etaF n B]; rfl
  | n + 1, .nu B, _, _, _, _ => by
      rw [Term.eta, Term.eta_etaF n]; rfl
  | n + 1, .at (.free t) A, _, _, _, _ => by
      rw [Term.eta, Term.eta_etaF n A]; rfl
  | _ + 1, .at (.bnd _) _, _, _, _, hT => absurd hT Tree.WfTy.not_at_bnd
  | n + 1, .dia A, _, _, _, _ => by
      rw [Term.eta, Term.eta_etaF n]; rfl

/-- ⭐**`Term.eta` computes with its type's size as fuel.** -/
theorem Term.eta_size {σ : Signature} {T : Ty} {V : View} (w : Addr) (h : V.Ty w T)
    (hT : V.tree.WfTy V.focus T) : (Term.eta T w h hT : Term σ V T) = Term.etaF T.size T w h hT :=
  Term.eta_etaF _ _ _ _ _

end V14
