import QML.QML_v13_Derived

/-!
# QML v13 — related substitutions, for Leibniz

Spec §5.11, §5.17.  Leibniz's induction compares two substitutions `θ₁`, `θ₂` whose entries are
provably `≡`.  An entry is read as a term of the target (`SubE.toTerm`).

* `SubstRel E` relates the substitutions root by root: the two entries are equal, or their `≡` is a
  member of the list `E` (`EntRel`), at a context of its own.  The proofs of `E`'s members, in the
  current tree, are carried separately (`Supply`), so the relation does not change when the target
  or the hypotheses do.
* A **fact** (`EqFact`) is `≡` proved at a position of the target's tree, with no route
  (`Ctx.lone`):
  `≡` never looks back, so a fact holds at every visit (`Proof.reroute`).
* ⭐`addrFact` derives `≡` at every address, by one elimination per step: `∧`-elimination for
  components and `□`-elimination along the step's move for `□`'s values.  There is no truncation: a
  fact at one position is read at another by moving.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Entries as terms -/

namespace SubE

/-- ⭐**An entry's term, moved along a map that fixes the target's positions**, is its term. -/
theorem move_toTerm {W W' : View} {ρ : Pos → Pos} (hm : W.Moves ρ W')
    (hid : ∀ p, W.tree.Has p → ρ p = p) {T : VarType} (e : SubE σ)
    (hf : e.Fits W.tree W.focus T) (hf' : e.Fits W'.tree W'.focus T) :
    Term.move hm (e.toTerm W T hf) = e.toTerm W' T hf' := by
  cases e with
  | ren w =>
      exact (Term.move_eta T hm w hf).trans
        (Term.eta_congr T (VarSymb.move_id (hf.2.all.imp fun p hp => hid p hp)) _ _)
  | tm V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀⟩ := hf
      exact Term.move_move _ _ _ (fun p hp => hid _ (h₀.has hp)) t
  | body z V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀, -⟩ := hf
      exact Term.move_move _ _ _ (fun p hp => hid _ (h₀.has hp)) t
  | hide => exact hf.elim

/-- A pair entry's term is the pair of its components'. -/
theorem toTerm_pair {W : View} {A B : VarType} (e : SubE σ)
    (he : e.Fits W.tree W.focus (.VTypeProd A B)) :
    e.toTerm W _ he = .pair ((e.proj .fst).toTerm W A he.fst) ((e.proj .snd).toTerm W B
        he.snd) := by
  cases e with
  | ren w => rfl
  | tm V U t ρ ν => obtain ⟨rfl, _, _⟩ := he; cases t; rfl
  | body z V U t ρ ν => obtain ⟨rfl, _, _, _⟩ := he; cases t; rfl
  | hide => exact he.elim

/-- A `□` entry's term is `boxtm` of its value's term, up a term's own branch. -/
theorem toTerm_box {W : View} {A : VarType} (e : SubE σ) (he : e.Fits W.tree W.focus (.VTypeBox A))
    (hk : (e.proj (.box W.new)).Fits (W.push true).tree W.new A) :
    e.toTerm W _ he = .boxtm ((e.proj (.box W.new)).toTerm (W.push true) A hk) := by
  cases e with
  | ren w => rfl
  | tm V U t ρ ν => obtain ⟨rfl, _, _⟩ := he; cases t; rfl
  | body z V U t ρ ν => obtain ⟨rfl, _, _, _⟩ := he; cases t; rfl
  | hide => exact he.elim

/-- A `◇` entry's term is `diatm` of its content's term. -/
theorem toTerm_dia {W : View} {A : VarType} (e : SubE σ) (he : e.Fits W.tree W.focus (.VTypeDia A))
    (hy : ∃ X, W.Poss (e.proj (.dia W.new)).wIdx X)
    (hk : (e.proj (.dia W.new)).Fits (W.pushW _ hy).tree W.new A) :
    e.toTerm W _ he = .diatm _ hy ((e.proj (.dia W.new)).toTerm _ A hk) := by
  cases e with
  | ren w => rfl
  | tm V U t ρ ν => obtain ⟨rfl, _, _⟩ := he; cases t; rfl
  | body z V U t ρ ν => obtain ⟨rfl, _, _, _⟩ := he; cases t; rfl
  | hide => exact he.elim

/-- ⭐**A `□` entry's value up a new branch, moved to `l`, is its value at `l`.** -/
theorem move_toTerm_box {W X : View} {A : VarType} {ρ : Pos → Pos} {l : Pos}
    (hm : (W.push false).Moves ρ X) (hid : ∀ p, W.tree.Has p → ρ p = p) (hl : ρ W.new = l)
    (e : SubE σ) (he : e.Fits W.tree W.focus (.VTypeBox A))
    (k : (e.proj (.box W.new)).Fits (W.push true).tree W.new A)
    (k' : (e.proj (.box l)).Fits X.tree X.focus A) :
    Term.move hm (Term.mono W.thaw ((e.proj (.box W.new)).toTerm (W.push true) A k)) =
      (e.proj (.box l)).toTerm X A k' := by
  subst hl
  rw [Term.move_mono]
  cases e with
  | ren w =>
      refine (Term.move_eta A (V := W.push true) _ (.step w (.box W.new)) k).trans
        (Term.eta_congr A ?_ _ _)
      simp only [VarSymb.move, Step.move]
      rw [VarSymb.move_id (he.2.all.imp fun p hp => hid p hp)]
  | tm V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀⟩ := he
      cases t with
      | boxtm a =>
          exact Term.move_move _ _ _ (fun p hp => by
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self]
            · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), hid _ (h₀.has hp)]) a
  | body z V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀, -⟩ := he
      cases t with
      | boxtm a =>
          exact Term.move_move _ _ _ (fun p hp => by
            rcases Tree.has_add hp with rfl | hp
            · rw [upd_self, upd_self]
            · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), hid _ (h₀.has hp)]) a
  | hide => exact he.elim

/-- A `◇` entry's content's witness, moved to `l`, is its witness at `l`. -/
theorem wIdx_move {W : View} {A : VarType} {ρ : Pos → Pos} {l : Pos}
    (hid : ∀ p, W.tree.Has p → ρ p = p) (hl : ρ W.new = l) (e : SubE σ)
    (he : e.Fits W.tree W.focus (.VTypeDia A)) :
    (e.proj (.dia W.new)).wIdx.move ρ = (e.proj (.dia l)).wIdx := by
  subst hl
  cases e with
  | ren w =>
      simp only [SubE.proj, SubE.wIdx, VarSymb.move, Step.move]
      rw [VarSymb.move_id (he.2.all.imp fun p hp => hid p hp)]
  | tm V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀⟩ := he
      cases t with
      | diatm y hy a =>
          simp only [SubE.proj, SubE.projTm, SubE.wIdx]
          rw [VarSymb.move_move']
          refine VarSymb.move_congr ?_
          obtain ⟨X, hX⟩ := hy
          refine hX.1.2.all.imp fun p hp => ?_
          rcases Tree.has_add hp with rfl | hp
          · rw [upd_self, upd_self]
          · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), hid _ (h₀.has hp)]
  | body z V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀, -⟩ := he
      cases t with
      | diatm y hy a =>
          simp only [SubE.proj, SubE.projTm, SubE.wIdx]
          rw [VarSymb.move_move']
          refine VarSymb.move_congr ?_
          obtain ⟨X, hX⟩ := hy
          refine hX.1.2.all.imp fun p hp => ?_
          rcases Tree.has_add hp with rfl | hp
          · rw [upd_self, upd_self]
          · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), hid _ (h₀.has hp)]
  | hide => exact he.elim

/-- ⭐**A `◇` entry's content up a new branch, moved to `l`, is its content at `l`.** -/
theorem move_toTerm_dia {W V₁ X : View} {A : VarType} {ρ : Pos → Pos} {l : Pos}
    (hid : ∀ p, W.tree.Has p → ρ p = p) (hl : ρ W.new = l) (e : SubE σ)
    (he : e.Fits W.tree W.focus (.VTypeDia A)) (hy : ∃ X, W.Poss (e.proj (.dia W.new)).wIdx X)
    (k : (e.proj (.dia W.new)).Fits (W.pushW _ hy).tree W.new A)
    (hle : (W.pushW _ hy).Le V₁) (hm : V₁.Moves ρ X)
    (k' : (e.proj (.dia l)).Fits X.tree X.focus A) :
    Term.move hm (Term.mono hle ((e.proj (.dia W.new)).toTerm _ A k)) =
      (e.proj (.dia l)).toTerm X A k' := by
  subst hl
  rw [Term.move_mono]
  cases e with
  | ren w =>
      refine (Term.move_eta A (V := W.pushW _ hy) _ (.step w (.dia W.new)) k).trans
        (Term.eta_congr A ?_ _ _)
      simp only [VarSymb.move, Step.move]
      rw [VarSymb.move_id (he.2.all.imp fun p hp => hid p hp)]
  | tm V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀⟩ := he
      cases t with
      | diatm y hy₀ a =>
          exact Term.move_move _ _ _ (fun p hp => by
            rcases Tree.has_add (View.has_openW hp) with rfl | hp
            · rw [upd_self, upd_self]
            · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), hid _ (h₀.has hp)]) a
  | body z V U t ρ₀ ν =>
      obtain ⟨rfl, -, h₀, -⟩ := he
      cases t with
      | diatm y hy₀ a =>
          exact Term.move_move _ _ _ (fun p hp => by
            rcases Tree.has_add (View.has_openW hp) with rfl | hp
            · rw [upd_self, upd_self]
            · rw [upd_ne (V.ne_new hp), upd_ne (V.ne_new hp), hid _ (h₀.has hp)]) a
  | hide => exact he.elim

end SubE

/-! ## Structural helpers -/

namespace Proof

variable {Γ : Ctx} {H : List (Hyp σ)}

/-- ⭐**Weakening** into a context with more branches. -/
def wkTo {Γ' : Ctx} (h : Γ.Inc Γ') (hin : HypsIn H Γ) {φ : WFF σ Γ} (p : Proof σ Γ H φ) :
    Proof σ Γ' H (φ.wk h) :=
  .use h hin (supply fun _ h => h) p

/-- ⭐**`□`, read up its own new branch.** -/
def box_up (hin : HypsIn H Γ) {φ : WFF σ Γ.push} (p : Proof σ Γ H (.box φ)) :
    Proof σ Γ.push H φ :=
  have hg := Γ.inc_grow Γ.focus Γ.here
  have ha : (Γ.grow Γ.focus Γ.here).tree.Arrow (Γ.grow Γ.focus Γ.here).focus Γ.new :=
    .up (hg.view.tree.sk.has _ Γ.here) ⟨_, if_pos rfl⟩
  have q : Proof σ Γ.push H (WFF.goto (φ.move hg.moves.push) (.refl _) ha
      ((Γ.grow Γ.focus Γ.here).thawed _ ha.has.2)) :=
    Proof.box_elim ha (wkTo hg hin p)
  cast (by
      unfold WFF.goto
      rw [WFF.move_move φ hg.moves.push _ (Ctx.Inc.refl Γ.push).moves fun p hp => ?_,
        WFF.move_id φ _ (.refl _) fun _ _ => rfl, WFF.mono_self]
      rcases Tree.has_add hp with rfl | hp
      · rw [upd_self, upd_self]
      · rw [upd_ne (Γ.ne_new hp), upd_ne ((Γ.grow Γ.focus Γ.here).toView.ne_new
          (hg.view.tree.sk.has _ hp))]) q

end Proof

/-! ## Supplies -/

/-- More hypotheses. -/
def Supply.lift {E H H' : List (Hyp σ)} {Δ : Ctx} (S : Supply E Δ H) (hs : ∀ x ∈ H, x ∈ H') :
    Supply E Δ H' := fun i x hi hx => (S i x hi hx).addHyps hs

/-- ⭐**A supply in a larger tree.** -/
def Supply.mono {E H : List (Hyp σ)} {Δ Δ' : Ctx} (S : Supply E Δ H) (hle : Δ.In Δ')
    (hE : HypsIn E Δ) (hin : HypsIn H Δ) : Supply E Δ' H := fun i x hi hx' =>
  have hx := hE x (List.mem_of_getElem? hi)
  Proof.cast (WFF.wk_wk _ _ _)
    (.use (Γ := x.1.on Δ hx) (Γ' := x.1.on Δ' hx') ⟨⟨hle.tree, rfl⟩, hle.sd, List.prefix_refl _⟩
      (fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩) (Proof.supply fun _ h => h) (S i x hi hx))

theorem HypsIn.mono {E : List (Hyp σ)} {Δ Δ' : Ctx} (h : HypsIn E Δ) (hle : Δ.In Δ') :
    HypsIn E Δ' := fun x hx => (h x hx).trans hle

/-! ## Facts -/

/-- ⭐**A fact**: `≡` between two entries' terms at the position `p` of the target's tree. -/
def EqFact (H : List (Hyp σ)) (Δ : Ctx) (p : Pos) (U : VarType) (e₁ e₂ : SubE σ) : Type :=
  ∀ (hp : Δ.tree.Has p) (h₁ : e₁.Fits Δ.tree p U) (h₂ : e₂.Fits Δ.tree p U),
    Proof σ (Δ.lone p hp) H
      (WFF.eqH U (e₁.toTerm (Δ.lone p hp).toView U h₁) (e₂.toTerm (Δ.lone p hp).toView U h₂))

namespace EqFact

variable {H : List (Hyp σ)} {Δ : Ctx} {p : Pos} {e₁ e₂ : SubE σ}

/-- The first components: `∧`-elimination. -/
def fst {A B : VarType} (F : EqFact H Δ p (.VTypeProd A B) e₁ e₂)
    (k₁ : e₁.Fits Δ.tree p (.VTypeProd A B)) (k₂ : e₂.Fits Δ.tree p (.VTypeProd A B)) :
    EqFact H Δ p A (e₁.proj .fst) (e₂.proj .fst) := fun hp _ _ =>
  Proof.and_elim1 (ψ := WFF.eqH B ((e₁.proj .snd).toTerm (Δ.lone p hp).toView B k₁.snd)
      ((e₂.proj .snd).toTerm (Δ.lone p hp).toView B k₂.snd))
    (Proof.cast (by rw [SubE.toTerm_pair e₁ k₁, SubE.toTerm_pair e₂ k₂]; rfl) (F hp k₁ k₂))

/-- The second components: `∧`-elimination. -/
def snd {A B : VarType} (F : EqFact H Δ p (.VTypeProd A B) e₁ e₂)
    (k₁ : e₁.Fits Δ.tree p (.VTypeProd A B)) (k₂ : e₂.Fits Δ.tree p (.VTypeProd A B)) :
    EqFact H Δ p B (e₁.proj .snd) (e₂.proj .snd) := fun hp _ _ =>
  Proof.and_elim2 (φ := WFF.eqH A ((e₁.proj .fst).toTerm (Δ.lone p hp).toView A k₁.fst)
      ((e₂.proj .fst).toTerm (Δ.lone p hp).toView A k₂.fst))
    (Proof.cast (by rw [SubE.toTerm_pair e₁ k₁, SubE.toTerm_pair e₂ k₂]; rfl) (F hp k₁ k₂))

/-- ⭐**`□`'s values along a move**: `□`-elimination, then the same fact at the move's end. -/
def box {A : VarType} {l : Pos} (F : EqFact H Δ p (.VTypeBox A) e₁ e₂)
    (k₁ : e₁.Fits Δ.tree p (.VTypeBox A)) (k₂ : e₂.Fits Δ.tree p (.VTypeBox A))
    (ha : Δ.tree.Arrow p l) : EqFact H Δ l A (e₁.proj (.box l)) (e₂.proj (.box l)) :=
  fun hl h₁ h₂ =>
    have hp := ha.has.1
    have q₁ : (e₁.proj (.box (Δ.lone p hp).new)).Fits ((Δ.lone p hp).toView.push true).tree
        (Δ.lone p hp).new A :=
      (k₁.mono ((Δ.lone p hp).toView.tree_push true)).box ((Δ.lone p hp).toView.arrow_push true)
    have q₂ : (e₂.proj (.box (Δ.lone p hp).new)).Fits ((Δ.lone p hp).toView.push true).tree
        (Δ.lone p hp).new A :=
      (k₂.mono ((Δ.lone p hp).toView.tree_push true)).box ((Δ.lone p hp).toView.arrow_push true)
    have P := Proof.cast (by rw [SubE.toTerm_box e₁ k₁ q₁, SubE.toTerm_box e₂ k₂ q₂]; rfl)
      (F hp k₁ k₂)
    have hid : ∀ q, (Δ.lone p hp).tree.Has q → upd (fun q => q) (Δ.lone p hp).new l q = q :=
      fun q hq => upd_ne ((Δ.lone p hp).toView.ne_new hq)
    Proof.reroute (Γ := Δ.lone l hl) (Δ := (Δ.lone p hp).go l ha)
      ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩ rfl
      (Proof.cast (by
          unfold WFF.goto
          rw [WFF.eqH_move, WFF.eqH_mono, SubE.move_toTerm_box _ hid (upd_self _ _ _) e₁ k₁ q₁ h₁,
            SubE.move_toTerm_box _ hid (upd_self _ _ _) e₂ k₂ q₂ h₂, SubE.mono_toTerm _ rfl _ h₁,
            SubE.mono_toTerm _ rfl _ h₂])
        (Proof.box_elim ha P))

end EqFact

/-! ## Related entries and substitutions -/

/-- ⭐**Related entries** at `p`: equal, or with their `≡` in `E`, at a context of its own. -/
inductive EntRel (E : List (Hyp σ)) (p : Pos) (U : VarType) (e₁ e₂ : SubE σ) : Type where
  | refl (he : e₁ = e₂)
  | fact (i : ℕ) (X : Ctx) (hf : X.focus = p) (h₁ : e₁.Fits X.tree X.focus U)
      (h₂ : e₂.Fits X.tree X.focus U)
      (hi : E[i]? = some ⟨X, WFF.eqH U (e₁.toTerm X.toView U h₁) (e₂.toTerm X.toView U h₂)⟩)

/-- Related entries' `≡`, proved from the supply. -/
def EntRel.toFact {E H : List (Hyp σ)} {Δ : Ctx} {p : Pos} {U : VarType} {e₁ e₂ : SubE σ}
    (S : Supply E Δ H) (hE : HypsIn E Δ) : EntRel E p U e₁ e₂ → EqFact H Δ p U e₁ e₂
  | .refl he => fun _ _ _ => by
      subst he
      exact Proof.eqH_refl U _
  | .fact i X hf k₁ k₂ hi => fun hp h₁ h₂ =>
      have hx := hE _ (List.mem_of_getElem? hi)
      have hle : (Δ.lone p hp).Le (X.on Δ hx) := ⟨⟨.refl _, rfl, hf.symm⟩, rfl, List.nil_prefix⟩
      Proof.reroute hle rfl (Proof.cast (by
          simp only [WFF.wk]
          rw [WFF.eqH_move, WFF.eqH_mono, SubE.mono_toTerm _ rfl _ (hf ▸ h₁),
            SubE.mono_toTerm _ rfl _ (hf ▸ h₂), SubE.move_toTerm _ (fun _ _ => rfl) _ _ (hf ▸ h₁),
            SubE.move_toTerm _ (fun _ _ => rfl) _ _ (hf ▸ h₂)])
        (S i _ hi hx))

/-- ⭐**Related substitutions** from the source tree `L`, with facts in `E`: related entries at every
    declared root and every opened witness, and the same entry at every witness root. -/
structure SubstRel (E : List (Hyp σ)) (θ₁ θ₂ : Subst σ) (L : Tree) : Type where
  decl : ∀ r U, L.entry r = some (.decl U) → EntRel E r.pos U (θ₁.root r) (θ₂.root r)
  wroot : ∀ r X, L.entry r = some (.wit X) → θ₁.root r = θ₂.root r
  opened : ∀ y X, L.Opened y → L.Wit y X → EntRel E y.pos X (θ₁.at y) (θ₂.at y)

/-! ## Facts at every address -/

/-- The type an address would have, read off its root's entry and its steps. -/
def Tree.tyOf (L : Tree) : VarSymb → Option VarType
  | .root r => (L.entry r).map fun | .decl T => T | .wit X => X
  | .step v .fst => match L.tyOf v with | some (.VTypeProd A _) => some A | _ => none
  | .step v .snd => match L.tyOf v with | some (.VTypeProd _ B) => some B | _ => none
  | .step v (.box _) => match L.tyOf v with | some (.VTypeBox A) => some A | _ => none
  | .step v (.dia _) => match L.tyOf v with | some (.VTypeDia A) => some A | _ => none

theorem Tree.Ref.tyOf {L : Tree} : ∀ {v : VarSymb} {T : VarType}, L.Ref v T → L.tyOf v = some T
  | .root r, T, h => by
      rcases h with h | ⟨h, -⟩ <;> simp only [Tree.tyOf, h, Option.map_some]
  | .step v .fst, _, ⟨_, h⟩ => by simp only [Tree.tyOf, Tree.Ref.tyOf h]
  | .step v .snd, _, ⟨_, h⟩ => by simp only [Tree.tyOf, Tree.Ref.tyOf h]
  | .step v (.box _), _, h => by simp only [Tree.tyOf, Tree.Ref.tyOf h.1]
  | .step v (.dia _), _, h => by simp only [Tree.tyOf, Tree.Ref.tyOf h.1]

/-- ⭐**A fact at every address of the source**: by `∧`-elimination for components and
    `□`-elimination for `□`'s values, down to a root or an opened witness. -/
def addrFact {E H : List (Hyp σ)} {Δ : Ctx} {θ₁ θ₂ : Subst σ} {L : Tree}
    (hθ₁ : θ₁.Ok L Δ.tree) (hθ₂ : θ₂.Ok L Δ.tree) (R : SubstRel E θ₁ θ₂ L) (S : Supply E Δ H)
    (hE : HypsIn E Δ) : (v : VarSymb) → (U : VarType) → L.Ref v U →
      EqFact H Δ v.pos U (θ₁.at v) (θ₂.at v)
  | .root r, U, hv => by
      cases he : L.entry r with
      | none => exact absurd hv (by rintro (h | ⟨h, -⟩) <;> rw [he] at h <;> cases h)
      | some en =>
          cases en with
          | decl T =>
              obtain rfl : T = U := by
                rcases hv with h | ⟨h, -⟩ <;> rw [he] at h <;> cases h; rfl
              exact (R.decl r T he).toFact S hE
          | wit X =>
              have hw : L.entry r = some (.wit U) ∧ L.Opened (.root r) := by
                rcases hv with h | h
                · rw [he] at h; cases h
                · exact h
              exact (R.opened (.root r) U hw.2 hw.1).toFact S hE
  | .step v .fst, U, hv => by
      cases ht : L.tyOf v with
      | none => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
      | some W =>
          cases W with
          | VTypeProd A B =>
              obtain rfl : A = U := by
                obtain ⟨_, h⟩ := hv; rw [h.tyOf] at ht; cases ht; rfl
              have hr : L.Ref v (.VTypeProd A B) := by
                obtain ⟨_, h⟩ := hv; have := h.tyOf; rw [ht] at this; cases this; exact h
              exact (addrFact hθ₁ hθ₂ R S hE v _ hr).fst (hθ₁.fits hr) (hθ₂.fits hr)
          | _ => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
  | .step v .snd, U, hv => by
      cases ht : L.tyOf v with
      | none => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
      | some W =>
          cases W with
          | VTypeProd A B =>
              obtain rfl : B = U := by
                obtain ⟨_, h⟩ := hv; rw [h.tyOf] at ht; cases ht; rfl
              have hr : L.Ref v (.VTypeProd A B) := by
                obtain ⟨_, h⟩ := hv; have := h.tyOf; rw [ht] at this; cases this; exact h
              exact (addrFact hθ₁ hθ₂ R S hE v _ hr).snd (hθ₁.fits hr) (hθ₂.fits hr)
          | _ => exact absurd hv (by rintro ⟨_, h⟩; rw [h.tyOf] at ht; cases ht)
  | .step v (.box l), U, hv =>
      (addrFact hθ₁ hθ₂ R S hE v _ hv.1).box (hθ₁.fits hv.1) (hθ₂.fits hv.1) (hθ₁.sk.arrow hv.2)
  | .step v (.dia l), U, hv => (R.opened (.step v (.dia l)) U hv.2.2 ⟨hv.1, hv.2.1⟩).toFact S hE

end V13
