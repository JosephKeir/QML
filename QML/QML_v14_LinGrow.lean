import QML.QML_v14_LinBranch

/-!
# QML v14 — linear trees: packings along a grown layer

A rule that grows a layer (`∀R`, `∃L`, `◇⁰L`, `◇⁰R`) has a premise whose packed contexts see
one more entry or opening at the rule's place.  ⭐`Packs.grow`: a packing of the conclusion at a
context above that place, weakened, packs the premise (`Grow`: the packed contexts included,
with the same layer at the focus and the same positions; the sequents agreeing from the focus
on).  `docs/v14-plan.md` §7.2p, Stage A.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Stacked formulas, substituted -/

/-- ⭐**Substitutions keep formulas stacked.** -/
theorem WFF.Stk.subst : {Γ Δ : Ctx} → {θ : Subst σ} → (h : θ.OnC Γ Δ) → (φ : WFF σ Γ) →
    φ.Stk → (φ.subst h).Stk
  | _, _, _, _, .atom _, _ => trivial
  | _, _, _, _, .eq _ _, _ => trivial
  | _, _, _, _, .top, _ => trivial
  | _, _, _, _, .bot, _ => trivial
  | _, _, _, h, .and φ ψ, hs => And.intro (WFF.Stk.subst h φ hs.1) (WFF.Stk.subst h ψ hs.2)
  | _, _, _, h, .or φ ψ, hs => And.intro (WFF.Stk.subst h φ hs.1) (WFF.Stk.subst h ψ hs.2)
  | _, _, _, h, .imp φ ψ, hs => And.intro (WFF.Stk.subst h φ hs.1) (WFF.Stk.subst h ψ hs.2)
  | _, _, _, _, .all _ _ φ, hs => And.intro hs.1 (WFF.Stk.subst _ φ hs.2)
  | _, _, _, _, .ex _ _ φ, hs => And.intro hs.1 (WFF.Stk.subst _ φ hs.2)
  | _, _, _, h, .nu m _ (.goto _ _ ψ), hs =>
      And.intro (by rw [hs.1]; exact h.view.focus.symm)
        (And.intro (by rw [hs.2.1]; exact congrArg (· :: m) h.view.bd.symm)
          (WFF.Stk.subst _ ψ hs.2.2))
  | _, _, _, _, .nu _ _ (.atom _), hs => False.elim hs
  | _, _, _, _, .nu _ _ (.eq _ _), hs => False.elim hs
  | _, _, _, _, .nu _ _ .top, hs => False.elim hs
  | _, _, _, _, .nu _ _ .bot, hs => False.elim hs
  | _, _, _, _, .nu _ _ (.and _ _), hs => False.elim hs
  | _, _, _, _, .nu _ _ (.or _ _), hs => False.elim hs
  | _, _, _, _, .nu _ _ (.imp _ _), hs => False.elim hs
  | _, _, _, _, .nu _ _ (.all _ _ _), hs => False.elim hs
  | _, _, _, _, .nu _ _ (.ex _ _ _), hs => False.elim hs
  | _, _, _, _, .nu _ _ (.nu _ _ _), hs => False.elim hs
  | _, _, _, _, .nu _ _ (.opn _ _ _), hs => False.elim hs
  | _, _, _, _, .goto _ _ _, hs => False.elim hs
  | Γ, Δ, _, h, .opn y hy φ, hs =>
      And.intro (by
          obtain ⟨X, hX⟩ := hy
          rw [(h.view.ok.fitsW Γ.good Δ.good hX).wit.1, hs.1, h.view.focus])
        (WFF.Stk.subst _ φ hs.2)

theorem WFF.Stk.instFresh {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {φ : WFF σ (Γ.bind T hT)}
    (hs : φ.Stk) : φ.instFresh.Stk :=
  WFF.Stk.subst _ φ hs

/-! ## Trees and contexts -/

theorem Tree.Le.modify_of_eq {L L' : Tree} (h : L.Le L') {p : Pos} (e : L.at p = L'.at p)
    (f : Layer → Layer) : (L.modify f p).Le (L'.modify f p) := fun q ℓ hq => by
  rw [Tree.at_modify] at hq ⊢
  by_cases eq : q = p
  · subst eq
    rw [if_pos rfl] at hq ⊢
    rw [← e]
    exact ⟨ℓ, hq, .refl ℓ⟩
  · rw [if_neg eq] at hq ⊢
    exact h q ℓ hq

theorem Tree.Good.of_boxes {L : Tree} {bd b : ℕ} (h : L.Good bd)
    (hb : ∀ p, L.Has p → ∀ d ∈ p, d < b) : L.Good b :=
  { h with boxes := hb }

theorem Tree.has_add_of {L : Tree} {p : Pos} {f : Bool} {q : Pos} (h : L.Has q) :
    (L.add p f).Has q := by
  by_cases e : q = p
  · exact ⟨_, by rw [Tree.at_add, if_pos e]⟩
  · obtain ⟨ℓ, hℓ⟩ := h
    exact ⟨ℓ, by rw [Tree.at_add, if_neg e]; exact hℓ⟩

theorem Tree.has_add_self (L : Tree) (p : Pos) (f : Bool) : (L.add p f).Has p :=
  ⟨_, by rw [Tree.at_add, if_pos rfl]⟩

theorem Ctx.nextEntry_eq {Γ Γ' : Ctx} (e : Γ'.tree.at Γ'.focus = Γ.tree.at Γ.focus) :
    Γ'.nextEntry = Γ.nextEntry := by
  unfold Ctx.nextEntry View.nextEntry
  rw [e]

/-- Inclusion of contexts with a new free root, the layers at the focus the same. -/
theorem Ctx.Inc.addEntry {Γ Γ' : Ctx} (h : Γ.Inc Γ')
    (e : Γ'.tree.at Γ'.focus = Γ.tree.at Γ.focus) (T : Ty) (hT : Γ.toView.WfTy T)
    (hT' : Γ'.toView.WfTy T) : (Γ.addEntry T hT).Inc (Γ'.addEntry T hT') := by
  refine ⟨?_, h.focus,
    (Γ.inc_addEntry T hT).sd.symm.trans (h.sd.trans (Γ'.inc_addEntry T hT').sd)⟩
  change (Γ.tree.modify (Layer.addE T) Γ.focus).Le (Γ'.tree.modify (Layer.addE T) Γ'.focus)
  have e' := e
  rw [h.focus] at e' ⊢
  exact h.tree.modify_of_eq e'.symm _

/-! ## Weakening through the stages -/

/-- ⭐**Weakening through a quantifier**, the layers at the focus the same: a binder with the body
    weakened, whose fresh instance is the fresh instance weakened (`∀` and `∃` alike). -/
theorem WFF.wk_quant {Γ Γ' : Ctx} (h : Γ.Inc Γ') (e : Γ'.tree.at Γ'.focus = Γ.tree.at Γ.focus)
    {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    ∃ (hT' : Γ'.toView.WfTy T) (χ : WFF σ (Γ'.bind T hT')),
      (WFF.all T hT φ).wk h = .all T hT' χ ∧ (WFF.ex T hT φ).wk h = .ex T hT' χ ∧
      ∀ h₂ : (Γ.addEntry T hT).Inc (Γ'.addEntry T hT'), φ.instFresh.wk h₂ = χ.instFresh := by
  have key : ∀ (T' : Ty) (eT : T.move (fun p => p) (fun r => r.name) = T')
      (hT' : Γ'.toView.WfTy T'), ∃ χ : WFF σ (Γ'.bind T' hT'),
        HEq ((WFF.all T hT φ).wk h) (WFF.all T' hT' χ) ∧
        HEq ((WFF.ex T hT φ).wk h) (WFF.ex T' hT' χ) ∧
        ∀ h₂ : (Γ.addEntry T hT).Inc (Γ'.addEntry T' hT'),
          HEq (φ.instFresh.wk h₂) χ.instFresh := by
    intro T' eT hT'
    subst eT
    refine ⟨φ.move (h.moves.bind T hT hT'), HEq.rfl, HEq.rfl, fun h₂ => ?_⟩
    rw [← WFF.move_instFresh h.moves hT' φ]
    refine WFF.move_heq_of _ _ rfl (fun _ _ => rfl) (fun r _ => ?_) _
    unfold Ctx.freshNames
    split_ifs with hr
    · subst hr
      change Name.free Γ.nextEntry = Name.free Γ'.nextEntry
      rw [Ctx.nextEntry_eq e]
    · rfl
  obtain ⟨χ, h₁, h₁', h₂⟩ := key T (Ty.move_id T) (h.wfTy hT)
  exact ⟨h.wfTy hT, χ, eq_of_heq h₁, eq_of_heq h₁', fun h' => eq_of_heq (h₂ h')⟩

/-- ⭐**Weakening through `∀`** (`WFF.wk_quant`). -/
theorem WFF.wk_all {Γ Γ' : Ctx} (h : Γ.Inc Γ') (e : Γ'.tree.at Γ'.focus = Γ.tree.at Γ.focus)
    {T : Ty} {hT : Γ.toView.WfTy T} (φ : WFF σ (Γ.bind T hT)) :
    ∃ (hT' : Γ'.toView.WfTy T) (χ : WFF σ (Γ'.bind T hT')),
      (WFF.all T hT φ).wk h = .all T hT' χ ∧
      ∀ h₂ : (Γ.addEntry T hT).Inc (Γ'.addEntry T hT'), φ.instFresh.wk h₂ = χ.instFresh :=
  let ⟨hT', χ, h₁, _, h₂⟩ := WFF.wk_quant h e φ; ⟨hT', χ, h₁, h₂⟩

/-- ⭐**A leaf, weakened** to a larger packed context of a larger sequent. -/
theorem Emb.grow {C C' Q Q' : Ctx} {y : WFF σ Q} {x : Hyp σ} (h : Emb C Q y x) (hi : Q.Inc Q')
    (hC : C.In C') (hle : Q'.tree.Le C'.tree) : Emb C' Q' (y.wk hi) x := by
  obtain ⟨hx, hq, e⟩ := h
  have hq' : Q'.Inc (x.1.on C' (hx.trans hC)) :=
    ⟨hle, hq.focus.trans hi.focus.symm,
      hi.sd.symm.trans (hq.sd.trans (Ctx.on_mono hx hC).sd)⟩
  refine ⟨hx.trans hC, hq', ?_⟩
  calc (y.wk hi).wk hq' = y.wk (hq.trans (Ctx.on_mono hx hC)) := WFF.wk_wk hi hq' y
    _ = (y.wk hq).wk (Ctx.on_mono hx hC) := (WFF.wk_wk _ _ _).symm
    _ = _ := by rw [e, WFF.wk_wk]

/-! ## Packings, grown -/

/-- ⭐**A packed context grown**: `Q'` includes `Q`, with the same layer at the focus and the
    same positions, and lies on the path through `C'`'s tree; the sequents agree from the focus
    on. -/
structure Grow (C C' : Ctx) (Δ Θ Δ' Θ' : List (Hyp σ)) (Q Q' : Ctx) : Prop where
  inc : Q.Inc Q'
  path : PathOK C' Q'
  lay : Q'.tree.at Q'.focus = Q.tree.at Q.focus
  has : ∀ q, Q'.tree.Has q → Q.tree.Has q
  agree : SeqAgree C C' Δ Θ Δ' Θ' Q.focus

namespace Grow

variable {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} {Q Q' : Ctx}

theorem addEntry (g : Grow C C' Δ Θ Δ' Θ' Q Q') (T : Ty) (hT : Q.toView.WfTy T)
    (hT' : Q'.toView.WfTy T) : Grow C C' Δ Θ Δ' Θ' (Q.addEntry T hT) (Q'.addEntry T hT') where
  inc := g.inc.addEntry g.lay T hT hT'
  path := g.path.addEntry T hT'
  lay := by
    change (Q'.tree.modify (Layer.addE T) Q'.focus).at Q'.focus =
      (Q.tree.modify (Layer.addE T) Q.focus).at Q.focus
    rw [Tree.at_modify, Tree.at_modify, if_pos rfl, if_pos rfl, g.lay]
  has := fun q hq => Tree.has_modify_iff.mpr (g.has q (Tree.has_modify_iff.mp hq))
  agree := g.agree

theorem openW (g : Grow C C' Δ Θ Δ' Θ' Q Q') (y : Addr) (hy : ∃ X, Q.tree.Wit y X)
    (hy' : ∃ X, Q'.tree.Wit y X) (e : y.pos = Q.focus) :
    Grow C C' Δ Θ Δ' Θ' (Q.openW y hy) (Q'.openW y hy') where
  inc := g.inc.openW y hy hy'
  path := g.path.openW hy' (e.trans g.inc.focus.symm)
  lay := by
    change (Q'.tree.modify (Layer.openF y) y.pos).at Q'.focus =
      (Q.tree.modify (Layer.openF y) y.pos).at Q.focus
    have e' : Q'.focus = y.pos := g.inc.focus.trans e.symm
    have e₁ : Q'.tree.at y.pos = Q.tree.at y.pos := by rw [← e', g.lay, g.inc.focus]
    rw [Tree.at_modify, Tree.at_modify, if_pos e', if_pos e.symm, e₁]
  has := fun q hq => Tree.has_modify_iff.mpr (g.has q (Tree.has_modify_iff.mp hq))
  agree := g.agree

/-- A child's box contexts, grown: needs only the inclusion and the path, not the layer at
    the focus. -/
theorem box (hi : Q.Inc Q') (hP : PathOK C' Q')
    (hl : Q'.tree.at Q'.focus = C'.tree.at Q'.focus) (hhas : ∀ q, Q'.tree.Has q → Q.tree.Has q)
    {b : ℕ} (hA : SeqAgree C C' Δ Θ Δ' Θ' (b :: Q.focus)) (hb : Q.tree.Good b)
    (hb' : Q'.tree.Good b) :
    Grow C C' Δ Θ Δ' Θ' (WFF.boxCtx (Q.withBd b hb)) (WFF.boxCtx (Q'.withBd b hb')) where
  inc := (show (Q.withBd b hb).Inc (Q'.withBd b hb') from
    ⟨hi.tree, hi.focus, hi.sd⟩).boxCtx rfl
  path := hP.boxCtx hl b hb'
  lay := by
    change (Q'.tree.add (b :: Q'.focus) false).at (b :: Q'.focus) =
      (Q.tree.add (b :: Q.focus) false).at (b :: Q.focus)
    rw [Tree.at_add, Tree.at_add, if_pos rfl, if_pos rfl]
  has := fun q hq => by
    change (Q'.tree.add (b :: Q'.focus) false).Has q at hq
    change (Q.tree.add (b :: Q.focus) false).Has q
    rcases Tree.has_add hq with e | hq
    · rw [e, hi.focus]
      exact Tree.has_add_self _ _ _
    · exact Tree.has_add_of (hhas q hq)
  agree := hA

end Grow

mutual
  /-- ⭐⭐**A packing, grown**: weakened to a grown packed context, it packs the grown
      sequent. -/
  theorem Packs.grow {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} :
      ∀ {Q Q' : Ctx} {ψ : WFF σ Q}, Packs C Δ Θ Q ψ → (g : Grow C C' Δ Θ Δ' Θ' Q Q') →
        Packs C' Δ' Θ' Q' (ψ.wk g.inc)
    | _, _, _, .ent (T := T) (hT := hT) (φ := φ) h, g => by
        obtain ⟨hT', χ, e₁, e₂⟩ := WFF.wk_all g.inc g.lay φ
        have g' := g.addEntry T hT hT'
        have h' := Packs.grow h g'
        rw [e₂ g'.inc] at h'
        rw [e₁]
        exact .ent h'
    | _, Q', _, .opn (y := y) (hy := hy) hyp h, g => by
        have hy' : ∃ X, Q'.tree.Wit y X := hy.imp fun _ => g.inc.tree.wit
        rw [WFF.wk_boxW g.inc hy hy']
        exact .opn (hyp.trans g.inc.focus.symm) (Packs.grow h (g.openW y hy hy' hyp))
    | Q, Q', _, .body (ls := ls) (rs := rs) (bs := bs) hl hls hrs hbs, g => by
        have hq := List.suffix_refl Q.focus
        have hf : Q'.focus = Q.focus := g.inc.focus
        have hl' : Q'.tree.at Q'.focus = C'.tree.at Q'.focus := by
          rw [g.lay, hl, ← g.agree.lay _ hq, hf]
        have hle := g.path.le hl'
        have e : ((WFF.conj ls).imp (WFF.disj (rs ++ bs))).wk g.inc =
            (WFF.conj (ls.map (·.wk g.inc))).imp
              (WFF.disj (rs.map (·.wk g.inc) ++ bs.map (·.wk g.inc))) := by
          rw [← List.map_append, ← WFF.wk_conj, ← WFF.wk_disj]
          rfl
        rw [e]
        refine .body hl' ?_ ?_ ?_
        · rw [hf, g.agree.left _ hq, List.forall₂_map_left_iff]
          exact hls.imp fun _ _ h => h.grow g.inc g.agree.inc hle
        · rw [hf, g.agree.right _ hq, List.forall₂_map_left_iff]
          exact hrs.imp fun _ _ h => h.grow g.inc g.agree.inc hle
        · rw [hf, g.agree.kids _ hq]
          exact Boxes.grow hbs g.inc g.path hl' g.has fun b _ => g.agree.up b

  /-- ⭐**Boxes, grown**: the children's packings grown along with their packed contexts. -/
  theorem Boxes.grow {C C' : Ctx} {Δ Θ Δ' Θ' : List (Hyp σ)} :
      ∀ {Q Q' : Ctx} {cs : List ℕ} {bs : List (WFF σ Q)}, Boxes C Δ Θ Q cs bs →
        (hi : Q.Inc Q') → PathOK C' Q' → Q'.tree.at Q'.focus = C'.tree.at Q'.focus →
        (∀ q, Q'.tree.Has q → Q.tree.Has q) →
        (∀ b ∈ cs, SeqAgree C C' Δ Θ Δ' Θ' (b :: Q.focus)) →
        Boxes C' Δ' Θ' Q' cs (bs.map (·.wk hi))
    | _, _, _, _, .nil, _, _, _, _, _ => .nil
    | Q, Q', b :: _, _, @Boxes.cons _ _ _ _ _ _ _ _ _ hb ψ h hbs, hi, hP, hl, hhas, hA => by
        have hb' : Q'.tree.Good b := Q'.good.of_boxes fun p hp => hb.boxes p (hhas p hp)
        have hi₀ : (Q.withBd b hb).Inc (Q'.withBd b hb') := ⟨hi.tree, hi.focus, hi.sd⟩
        have g := Grow.box hi hP hl hhas (hA b List.mem_cons_self) hb hb'
        have e : (Q.pbox b hb ψ).wk hi = Q'.pbox b hb' (ψ.wk g.inc) := by
          change ((WFF.box ψ).wk _).wk hi = (WFF.box (ψ.wk g.inc)).wk _
          rw [← WFF.wk_box hi₀ rfl, WFF.wk_wk, WFF.wk_wk]
        rw [List.map_cons, e]
        exact .cons hb' (Packs.grow h g)
          (Boxes.grow hbs hi hP hl hhas fun c hc => hA c (List.mem_cons_of_mem _ hc))
end

end V14
