import QML.QML_v14_EtaFresh
import QML.QML_v14_LinShrink

/-!
# QML v14 — linear trees: packing a tree sequent into a formula

The formula interpretation of a tree sequent, as for nested sequents (`docs/v14-plan.md` §7.2p,
Stage A): at each place, `∀` for its entries, `□⁰` for its openings, then
`⋀ left → ⋁ right ∨ ⋁ boxes`, a box per child.  Proved with linear contexts only: a box is
`ν`-introduced at the top of a path.

* `Hyp.strip`: a hypothesis with its top `goto`s gone, at the place it is about; `Hyps.at`: a
  side's hypotheses about a place.
* ⭐`Emb C P y x`: the leaf `y` at the packed context `P` is `x`, read on `C`'s tree, weakened.
* ⭐`Packs C Δ Θ P φ` (with `Boxes`): `φ` packs the sequent `C ⊢ Δ ⇒ Θ` from the place
  `P.focus` on.  Relational: the `∀`s and `□⁰`s are whatever brings `P`'s layer to `C`'s, and a
  box for the child `b :: q` is `□` formed with the next branch set to `b`
  (`Ctx.withBd`), so inside it positions are the tree's own, then weakened.
* `Packs.mono`: a packing of a sequent packs a larger one that agrees above the place.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Hypotheses and their places -/

/-- A formula with its top `goto`s stripped, at the place it is about. -/
def WFF.strip : {Γ : Ctx} → WFF σ Γ → Hyp σ
  | _, .goto _ _ φ => WFF.strip φ
  | Γ, .atom r => ⟨Γ, .atom r⟩
  | Γ, .eq s t => ⟨Γ, .eq s t⟩
  | Γ, .top => ⟨Γ, .top⟩
  | Γ, .bot => ⟨Γ, .bot⟩
  | Γ, .and φ ψ => ⟨Γ, .and φ ψ⟩
  | Γ, .or φ ψ => ⟨Γ, .or φ ψ⟩
  | Γ, .imp φ ψ => ⟨Γ, .imp φ ψ⟩
  | Γ, .all T hT φ => ⟨Γ, .all T hT φ⟩
  | Γ, .ex T hT φ => ⟨Γ, .ex T hT φ⟩
  | Γ, .nu m hm φ => ⟨Γ, .nu m hm φ⟩
  | Γ, .opn y hy φ => ⟨Γ, .opn y hy φ⟩

/-- A hypothesis with its top `goto`s stripped. -/
abbrev Hyp.strip (x : Hyp σ) : Hyp σ := x.2.strip

/-- ⭐**A side's hypotheses about a place**, stripped, in order. -/
def Hyps.at (Δ : List (Hyp σ)) (q : Pos) : List (Hyp σ) :=
  (Δ.map Hyp.strip).filter fun x => decide (x.1.focus = q)

theorem Hyps.at_cons_of (x : Hyp σ) (Δ : List (Hyp σ)) {q : Pos} (h : x.strip.1.focus = q) :
    Hyps.at (x :: Δ) q = x.strip :: Hyps.at Δ q := by
  simp only [Hyps.at, List.map_cons, List.filter_cons, h, decide_true, if_true]

theorem Hyps.at_cons_ne (x : Hyp σ) (Δ : List (Hyp σ)) {q : Pos} (h : x.strip.1.focus ≠ q) :
    Hyps.at (x :: Δ) q = Hyps.at Δ q := by
  simp only [Hyps.at, List.map_cons, List.filter_cons, h, decide_false]
  rfl

/-- The branch numbers of a place's children, in the tree's order, each once. -/
def Tree.kids (L : Tree) (q : Pos) : List ℕ :=
  (L.filterMap fun e => match e.1 with
    | b :: r => if r = q then some b else none
    | [] => none).dedup

theorem Tree.kids_nodup (L : Tree) (q : Pos) : (L.kids q).Nodup := List.nodup_dedup _

theorem Tree.mem_kids {L : Tree} {q : Pos} {b : ℕ} : b ∈ L.kids q ↔ L.Has (b :: q) := by
  unfold Tree.kids
  rw [List.mem_dedup]
  induction L with
  | nil => simp [Tree.Has, Tree.at]
  | cons e L ih =>
      obtain ⟨r, ℓ⟩ := e
      rw [List.filterMap_cons]
      have hH : Tree.Has ((r, ℓ) :: L) (b :: q) ↔ b :: q = r ∨ Tree.Has L (b :: q) := by
        unfold Tree.Has
        simp only [Tree.at]
        split_ifs with e
        · simp [e]
        · simp [e]
      rw [hH, ← ih]
      cases r with
      | nil => simp
      | cons c r =>
          simp only
          split_ifs with e
          · subst e
            simp [List.mem_cons, eq_comm]
          · have : ¬ q = r := fun h => e h.symm
            simp only [List.cons.injEq, this, and_false, false_or]

theorem Tree.kids_add (L : Tree) (b : ℕ) (m : Pos) (f : Bool) (q : Pos)
    (hb : ¬ L.Has (b :: m)) :
    (L.add (b :: m) f).kids q = (if m = q then [b] else []) ++ L.kids q := by
  have e : (L.add (b :: m) f).kids q = ((if m = q then [b] else []) ++
      (L.filterMap fun e => match e.1 with
        | b :: r => if r = q then some b else none
        | [] => none)).dedup := by
    simp only [Tree.kids, Tree.add, List.filterMap_cons]
    split_ifs <;> rfl
  rw [e]
  split_ifs with h
  · subst h
    rw [List.singleton_append, List.dedup_cons_of_notMem]
    · rfl
    · rw [← List.mem_dedup]
      exact fun h => hb (Tree.mem_kids.mp h)
  · rfl

theorem Tree.kids_modify (L : Tree) (g : Layer → Layer) (p q : Pos) :
    (L.modify g p).kids q = L.kids q := by
  unfold Tree.kids
  congr 1
  induction L with
  | nil => rfl
  | cons e L ih =>
      obtain ⟨r, ℓ⟩ := e
      simp only [Tree.modify]
      split_ifs
      · rfl
      · simp only [List.filterMap_cons] at ih ⊢
        rw [ih]

/-! ## Formulas of lists -/

/-- A conjunction of a list. -/
def WFF.conj {Γ : Ctx} : List (WFF σ Γ) → WFF σ Γ
  | [] => .top
  | φ :: l => .and φ (WFF.conj l)

/-- A disjunction of a list. -/
def WFF.disj {Γ : Ctx} : List (WFF σ Γ) → WFF σ Γ
  | [] => .bot
  | φ :: l => .or φ (WFF.disj l)

/-- ⭐**`□⁰ y φ := ¬◇⁰ y ¬φ`**: if the content is there, `φ` once it is opened. -/
abbrev WFF.boxW {Γ : Ctx} (y : Addr) (hy : ∃ X, Γ.tree.Wit y X) (φ : WFF σ (Γ.openW y hy)) :
    WFF σ Γ :=
  (WFF.opn y hy φ.neg).neg

/-! ## Packed contexts -/

/-- ⭐**The context with another next branch**, for a box at an existing child. -/
def Ctx.withBd (P : Ctx) (b : ℕ) (hb : P.tree.Good b) : Ctx :=
  ⟨⟨P.tree, b, P.focus, hb, P.here⟩, P.thawed⟩

theorem Ctx.inc_withBd (P : Ctx) (b : ℕ) (hb : P.tree.Good b) : (P.withBd b hb).Inc P :=
  ⟨Tree.Le.refl _, rfl, rfl⟩

/-- ⭐**A packed box for the child `b :: P.focus`**: `□` with the next branch `b`, weakened. -/
abbrev Ctx.pbox (P : Ctx) (b : ℕ) (hb : P.tree.Good b) (ψ : WFF σ (WFF.boxCtx (P.withBd b hb))) :
    WFF σ P :=
  (WFF.box ψ).wk (P.inc_withBd b hb)

/-- ⭐**A leaf**: `y` at the packed context `P` is the hypothesis `x`, read on `C`'s tree,
    weakened. -/
def Emb (C P : Ctx) (y : WFF σ P) (x : Hyp σ) : Prop :=
  ∃ (hx : x.1.In C) (h : P.Inc (x.1.on C hx)), y.wk h = x.2.wk (Ctx.inc_on hx)

mutual
  /-- ⭐⭐**`φ` packs the sequent `C ⊢ Δ ⇒ Θ` from the place `P.focus` on.** -/
  inductive Packs (C : Ctx) (Δ Θ : List (Hyp σ)) : (P : Ctx) → WFF σ P → Prop
    /-- `∀` for an entry of the place. -/
    | ent {P : Ctx} {T : Ty} {hT : P.toView.WfTy T} {φ : WFF σ (P.bind T hT)} :
        Packs C Δ Θ (P.addEntry T hT) φ.instFresh → Packs C Δ Θ P (.all T hT φ)
    /-- `□⁰` for an opening of the place. -/
    | opn {P : Ctx} {y : Addr} {hy : ∃ X, P.tree.Wit y X} {φ : WFF σ (P.openW y hy)} :
        y.pos = P.focus → Packs C Δ Θ (P.openW y hy) φ → Packs C Δ Θ P (WFF.boxW y hy φ)
    /-- The body, once the place's layer is `C`'s: left formulas, right formulas, boxes. -/
    | body {P : Ctx} {ls rs bs : List (WFF σ P)} :
        P.tree.at P.focus = C.tree.at P.focus →
        List.Forall₂ (Emb C P) ls (Hyps.at Δ P.focus) →
        List.Forall₂ (Emb C P) rs (Hyps.at Θ P.focus) →
        Boxes C Δ Θ P (C.tree.kids P.focus) bs →
        Packs C Δ Θ P ((WFF.conj ls).imp (WFF.disj (rs ++ bs)))

  /-- ⭐**The boxes of a place's children.** -/
  inductive Boxes (C : Ctx) (Δ Θ : List (Hyp σ)) : (P : Ctx) → List ℕ → List (WFF σ P) → Prop
    | nil {P : Ctx} : Boxes C Δ Θ P [] []
    | cons {P : Ctx} {b : ℕ} {cs : List ℕ} {bs : List (WFF σ P)} (hb : P.tree.Good b)
        {ψ : WFF σ (WFF.boxCtx (P.withBd b hb))} :
        Packs C Δ Θ (WFF.boxCtx (P.withBd b hb)) ψ → Boxes C Δ Θ P cs bs →
        Boxes C Δ Θ P (b :: cs) (P.pbox b hb ψ :: bs)
end

/-! ## Larger sequents -/

/-- Weakening twice is weakening once. -/
theorem WFF.wk_trans {Γ Γ' Γ'' : Ctx} (h : Γ.Inc Γ') (h' : Γ'.Inc Γ'') (φ : WFF σ Γ) :
    (φ.wk h).wk h' = φ.wk (h.trans h') :=
  eq_of_heq (WFF.move_move h.moves h'.moves (h.trans h').moves rfl (fun _ _ => rfl)
    (fun _ _ => rfl) φ)

/-- A place of a tree, on a larger tree. -/
theorem Ctx.on_mono {Δ C C' : Ctx} (hx : Δ.In C) (h : C.In C') :
    (Δ.on C hx).Inc (Δ.on C' (hx.trans h)) := ⟨h.tree, rfl, h.sd⟩

/-- A leaf of a sequent is a leaf of a larger one. -/
theorem Emb.mono {C C' P : Ctx} {y : WFF σ P} {x : Hyp σ} (h : Emb C P y x) (hC : C.In C') :
    Emb C' P y x := by
  obtain ⟨hx, hi, e⟩ := h
  refine ⟨hx.trans hC, hi.trans (Ctx.on_mono hx hC), ?_⟩
  rw [← WFF.wk_trans hi (Ctx.on_mono hx hC), e, WFF.wk_trans]

/-- ⭐**Two sequents agree from a place on**: the second's tree contains the first's, with the
    same layers, children and hypotheses at the place and above it. -/
structure SeqAgree (C C' : Ctx) (Δ Θ Δ' Θ' : List (Hyp σ)) (q : Pos) : Prop where
  inc : C.In C'
  lay : ∀ r, q <:+ r → C'.tree.at r = C.tree.at r
  kids : ∀ r, q <:+ r → C'.tree.kids r = C.tree.kids r
  left : ∀ r, q <:+ r → Hyps.at Δ' r = Hyps.at Δ r
  right : ∀ r, q <:+ r → Hyps.at Θ' r = Hyps.at Θ r

theorem SeqAgree.up {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} {q : Pos}
    (h : SeqAgree C C' Δ Θ Δ' Θ' q) (b : ℕ) : SeqAgree C C' Δ Θ Δ' Θ' (b :: q) :=
  have hs : ∀ r, b :: q <:+ r → q <:+ r := fun _ hr => (List.suffix_cons b q).trans hr
  ⟨h.inc, fun r hr => h.lay r (hs r hr), fun r hr => h.kids r (hs r hr),
    fun r hr => h.left r (hs r hr), fun r hr => h.right r (hs r hr)⟩

mutual
  /-- ⭐**A packing of a sequent packs a larger one** that agrees from the place on. -/
  theorem Packs.mono {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} :
      ∀ {P : Ctx} {φ : WFF σ P}, Packs C Δ Θ P φ → SeqAgree C C' Δ Θ Δ' Θ' P.focus →
        Packs C' Δ' Θ' P φ
    | _, _, .ent h, hA => .ent (Packs.mono h hA)
    | _, _, .opn hy h, hA => .opn hy (Packs.mono h hA)
    | P, _, .body hl hls hrs hbs, hA => by
        have hq := List.suffix_refl P.focus
        refine .body (by rw [hA.lay _ hq]; exact hl) ?_ ?_ ?_
        · rw [hA.left _ hq]
          exact hls.imp fun _ _ h => Emb.mono h hA.inc
        · rw [hA.right _ hq]
          exact hrs.imp fun _ _ h => Emb.mono h hA.inc
        · rw [hA.kids _ hq]
          exact Boxes.mono hbs hA

  theorem Boxes.mono {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} :
      ∀ {P : Ctx} {cs : List ℕ} {bs : List (WFF σ P)}, Boxes C Δ Θ P cs bs →
        SeqAgree C C' Δ Θ Δ' Θ' P.focus → Boxes C' Δ' Θ' P cs bs
    | _, _, _, .nil, _ => .nil
    | _, b :: _, _, .cons hb h hbs, hA => .cons hb (Packs.mono h (hA.up b)) (Boxes.mono hbs hA)
end

end V14
