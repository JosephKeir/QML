import QML.QML_v13_SeqCraig
import QML.QML_v13_SeqSound

/-!
# QML v13 — tree interpolants

Spec §5.19-§5.20, milestone 1, steps 1-3.  Craig **tree to tree**: a split `Δ₁ ; Θ₁ | Δ₂ ; Θ₂`
of a tree sequent on `C` has an interpolant on the same tree.

The interpolant is a multiformula with **binders annotated by their eigen formulas** (`MFB`): an
eigen rule binds its root at once (scopes stay those of the rules, so empty domains do no harm),
and keeps its eigen formula.  In its own part a binder is read **per object**: some object
satisfies the eigen formula, and every such object works (step 3: this is what lets the
conversion at the end move binders out of a branch's scope).  Three readings:
* `satL`: the first part's binders `∃x e(x) ∧ ∀x (e(x) → B)`, the second's `∀x B`;
* `satR`: the first part's binders `∃x B`, the second's `(∀x ¬e(x)) ∨ ∃x (e(x) ∧ B)`, the failure
  of the negation's `satL` (`neg_sat`);
* `satP`: plain, `∃x B` and `∀x B`, between the two (`satL_P`, `satP_R`).

An opening of a witness `y` (from `◇⁰L`) reads `◇⁰_y B` in the first part and `◇⁰_y ⊤ → B` in the
second; a closed **branch** (from `□R`, or D's branch) reads `◇` in its owner's part and `□` in the
other's, the same in every reading.

`TItp` holds `Δ₁ ⊢ M^L, Θ₁` and `M^R, Δ₂ ⊢ Θ₂` on the models completeness uses (`Model.{0}`).  At
the end the plain reading is a formula (`MFB.conv`, by abstracting each bound root into its binder's
slot, a branch whose body is its node's alone as `◇`/`□`), and it is the interpolant
(`TItp.formula`).  Pieces of other nodes inside a branch's scope are moved out first (step 4).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Multiformulas with annotated binders -/

/-- ⭐**A multiformula with binders**: hypotheses combined by `∧`, `∨`, and binders of a root of a
    type, belonging to the first part (`∃`) or the second (`∀`), with the eigen formula of the rule
    that made it. -/
inductive MFB (σ : Signature) : Type where
  | atom (x : Hyp σ)
  | top
  | bot
  | and (A B : MFB σ)
  | or (A B : MFB σ)
  | bind (r : Root) (T : VarType) (first : Bool) (e : Hyp σ) (B : MFB σ)
  /-- An opening of the witness `y`: in the first part `◇⁰_y B`, in the second `◇⁰_y ⊤ → B`. -/
  | opn (y : VarSymb) (first : Bool) (B : MFB σ)
  /-- A closed branch: the world at `c`, a new child of `p`; in its owner's part `◇`, in the
      other's `□`. -/
  | branch (p c : Pos) (first : Bool) (B : MFB σ)

namespace MFB

/-- Its hypotheses (eigen formulas aside). -/
def atoms : MFB σ → List (Hyp σ)
  | atom x => [x]
  | top => []
  | bot => []
  | and A B => A.atoms ++ B.atoms
  | or A B => A.atoms ++ B.atoms
  | bind _ _ _ _ B => B.atoms
  | opn _ _ B => B.atoms
  | branch _ _ _ B => B.atoms

/-- The relation symbol `r` occurs in a multiformula's hypotheses. -/
def Occ (r : σ.RelSyms) (M : MFB σ) : Prop := Hyps.Occ r M.atoms

/-- Its negation: the dual, each hypothesis negated, each binder passed to the other part. -/
def neg : MFB σ → MFB σ
  | atom x => atom x.neg
  | top => bot
  | bot => top
  | and A B => or A.neg B.neg
  | or A B => and A.neg B.neg
  | bind r T f e B => bind r T (!f) e B.neg
  | opn y f B => opn y (!f) B.neg
  | branch p c f B => branch p c (!f) B.neg

theorem atoms_neg : ∀ M : MFB σ, M.neg.atoms = M.atoms.map Hyp.neg
  | atom _ => rfl
  | top => rfl
  | bot => rfl
  | and A B => by simp only [neg, atoms, atoms_neg A, atoms_neg B, List.map_append]
  | or A B => by simp only [neg, atoms, atoms_neg A, atoms_neg B, List.map_append]
  | bind _ _ _ _ B => by simp only [neg, atoms, atoms_neg B]
  | opn _ _ B => by simp only [neg, atoms, atoms_neg B]
  | branch _ _ _ B => by simp only [neg, atoms, atoms_neg B]

/-- The negation uses the same relation symbols. -/
theorem occ_neg (r : σ.RelSyms) (M : MFB σ) : M.neg.Occ r ↔ M.Occ r := by
  simp only [Occ, Hyps.Occ, atoms_neg, List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, ho⟩
    exact ⟨y, hy, by simpa [Hyp.neg, WFF.Occ] using ho⟩
  · rintro ⟨y, hy, ho⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by simpa [Hyp.neg, WFF.Occ] using ho⟩

variable {Mdl : Model.{0} σ}

/-- ⭐**The first part's reading**: its binders witnessed by their eigen formulas. -/
def satL : MFB σ → Env Mdl → Prop
  | atom x, η => sat η x.2
  | top, _ => True
  | bot, _ => False
  | and A B, η => A.satL η ∧ B.satL η
  | or A B, η => A.satL η ∨ B.satL η
  | bind r T true e B, η =>
      (∃ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2) ∧
        ∀ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2 →
          B.satL (η.set r ⟨_, T, o⟩)
  | bind r T false _ B, η => ∀ o : Mdl.frame.Dom T (η.world r.pos), B.satL (η.set r ⟨_, T, o⟩)
  | opn y true B, η => (η.get y).isSome ∧ B.satL η
  | opn y false B, η => (η.get y).isSome → B.satL η
  | branch p c true B, η => ∃ v, Mdl.frame.R (η.world p) v ∧ B.satL (η.push c v)
  | branch p c false B, η => ∀ v, Mdl.frame.R (η.world p) v → B.satL (η.push c v)

/-- ⭐**The second part's reading**: its binders restricted by their eigen formulas. -/
def satR : MFB σ → Env Mdl → Prop
  | atom x, η => sat η x.2
  | top, _ => True
  | bot, _ => False
  | and A B, η => A.satR η ∧ B.satR η
  | or A B, η => A.satR η ∨ B.satR η
  | bind r T true _ B, η => ∃ o : Mdl.frame.Dom T (η.world r.pos), B.satR (η.set r ⟨_, T, o⟩)
  | bind r T false e B, η =>
      (∀ o : Mdl.frame.Dom T (η.world r.pos), ¬ sat (η.set r ⟨_, T, o⟩) e.2) ∨
        ∃ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2 ∧
          B.satR (η.set r ⟨_, T, o⟩)
  | opn y true B, η => (η.get y).isSome ∧ B.satR η
  | opn y false B, η => (η.get y).isSome → B.satR η
  | branch p c true B, η => ∃ v, Mdl.frame.R (η.world p) v ∧ B.satR (η.push c v)
  | branch p c false B, η => ∀ v, Mdl.frame.R (η.world p) v → B.satR (η.push c v)

/-- ⭐**The plain reading**: the binders as quantifiers. -/
def satP : MFB σ → Env Mdl → Prop
  | atom x, η => sat η x.2
  | top, _ => True
  | bot, _ => False
  | and A B, η => A.satP η ∧ B.satP η
  | or A B, η => A.satP η ∨ B.satP η
  | bind r T true _ B, η => ∃ o : Mdl.frame.Dom T (η.world r.pos), B.satP (η.set r ⟨_, T, o⟩)
  | bind r T false _ B, η => ∀ o : Mdl.frame.Dom T (η.world r.pos), B.satP (η.set r ⟨_, T, o⟩)
  | opn y true B, η => (η.get y).isSome ∧ B.satP η
  | opn y false B, η => (η.get y).isSome → B.satP η
  | branch p c true B, η => ∃ v, Mdl.frame.R (η.world p) v ∧ B.satP (η.push c v)
  | branch p c false B, η => ∀ v, Mdl.frame.R (η.world p) v → B.satP (η.push c v)

/-- ⭐**The first part's reading gives the plain one.** -/
theorem satL_P : ∀ (M : MFB σ) (η : Env Mdl), M.satL η → M.satP η
  | atom _, _, h => h
  | top, _, h => h
  | bot, _, h => h
  | and A B, η, h => ⟨satL_P A η h.1, satL_P B η h.2⟩
  | or A B, η, h => h.imp (satL_P A η) (satL_P B η)
  | bind _ _ true _ B, _, ⟨⟨o, he⟩, h⟩ => ⟨o, satL_P B _ (h o he)⟩
  | bind _ _ false _ B, _, h => fun o => satL_P B _ (h o)
  | opn _ true B, η, h => ⟨h.1, satL_P B η h.2⟩
  | opn _ false B, η, h => fun hs => satL_P B η (h hs)
  | branch _ _ true B, _, ⟨v, hv, h⟩ => ⟨v, hv, satL_P B _ h⟩
  | branch _ _ false B, _, h => fun v hv => satL_P B _ (h v hv)

/-- ⭐**The plain reading gives the second part's.** -/
theorem satP_R : ∀ (M : MFB σ) (η : Env Mdl), M.satP η → M.satR η
  | atom _, _, h => h
  | top, _, h => h
  | bot, _, h => h
  | and A B, η, h => ⟨satP_R A η h.1, satP_R B η h.2⟩
  | or A B, η, h => h.imp (satP_R A η) (satP_R B η)
  | bind _ _ true _ B, _, ⟨o, h⟩ => ⟨o, satP_R B _ h⟩
  | bind r T false e B, η, h => by
      by_cases hex : ∃ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2
      · obtain ⟨o, he⟩ := hex
        exact Or.inr ⟨o, he, satP_R B _ (h o)⟩
      · exact Or.inl fun o he => hex ⟨o, he⟩
  | opn _ true B, η, h => ⟨h.1, satP_R B η h.2⟩
  | opn _ false B, η, h => fun hs => satP_R B η (h hs)
  | branch _ _ true B, _, ⟨v, hv, h⟩ => ⟨v, hv, satP_R B _ h⟩
  | branch _ _ false B, _, h => fun v hv => satP_R B _ (h v hv)

/-- ⭐**Negation exchanges the readings**: the negation's second reading is the failure of the first,
    and conversely. -/
theorem neg_sat : ∀ (M : MFB σ) (η : Env Mdl),
    (M.neg.satR η ↔ ¬ M.satL η) ∧ (M.neg.satL η ↔ ¬ M.satR η)
  | atom _, _ => ⟨Iff.rfl, Iff.rfl⟩
  | top, _ => ⟨by simp [neg, satR, satL], by simp [neg, satR, satL]⟩
  | bot, _ => ⟨by simp [neg, satR, satL], by simp [neg, satR, satL]⟩
  | and A B, η => by
      simp only [neg, satR, satL, (neg_sat A η).1, (neg_sat B η).1, (neg_sat A η).2,
        (neg_sat B η).2]
      constructor <;> tauto
  | or A B, η => by
      simp only [neg, satR, satL, (neg_sat A η).1, (neg_sat B η).1, (neg_sat A η).2,
        (neg_sat B η).2]
      constructor <;> tauto
  | bind r T true e B, η => by
      have h₁ := fun η' => (neg_sat B η').1
      have h₂ := fun η' => (neg_sat B η').2
      simp only [neg, Bool.not_true, satR, satL, h₁, h₂]
      refine ⟨⟨?_, fun h => ?_⟩, ⟨fun h ⟨o, hR⟩ => h o hR, fun h o hR => h ⟨o, hR⟩⟩⟩
      · rintro (h | ⟨o, he, hL⟩) ⟨⟨o', he'⟩, hall⟩
        · exact h o' he'
        · exact hL (hall o he)
      · by_cases hex : ∃ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2
        · refine Or.inr ?_
          by_contra hn
          exact h ⟨hex, fun o he => by_contra fun hL => hn ⟨o, he, hL⟩⟩
        · exact Or.inl fun o he => hex ⟨o, he⟩
  | bind r T false e B, η => by
      have h₁ := fun η' => (neg_sat B η').1
      have h₂ := fun η' => (neg_sat B η').2
      simp only [neg, Bool.not_false, satR, satL, h₁, h₂]
      refine ⟨⟨fun ⟨o, hB⟩ h => hB (h o), fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
      · obtain ⟨o, ho⟩ := not_forall.mp h
        exact ⟨o, ho⟩
      · rintro ⟨⟨o, he⟩, hall⟩ (h | ⟨o', he', hR⟩)
        · exact h o he
        · exact hall o' he' hR
      · refine ⟨?_, fun o he hR => h (Or.inr ⟨o, he, hR⟩)⟩
        by_contra hn
        exact h (Or.inl fun o he => hn ⟨o, he⟩)
  | opn y true B, η => by
      simp only [neg, Bool.not_true, satR, satL, (neg_sat B η).1, (neg_sat B η).2]
      constructor <;> constructor <;> intro h <;> tauto
  | opn y false B, η => by
      simp only [neg, Bool.not_false, satR, satL, (neg_sat B η).1, (neg_sat B η).2]
      constructor <;> constructor <;> intro h <;> tauto
  | branch p c true B, η => by
      have h₁ := fun η' => (neg_sat B η').1
      have h₂ := fun η' => (neg_sat B η').2
      simp only [neg, Bool.not_true, satR, satL, h₁, h₂]
      exact ⟨⟨fun h ⟨v, hv, hB⟩ => h v hv hB, fun h v hv hB => h ⟨v, hv, hB⟩⟩,
        ⟨fun h ⟨v, hv, hB⟩ => h v hv hB, fun h v hv hB => h ⟨v, hv, hB⟩⟩⟩
  | branch p c false B, η => by
      have h₁ := fun η' => (neg_sat B η').1
      have h₂ := fun η' => (neg_sat B η').2
      simp only [neg, Bool.not_false, satR, satL, h₁, h₂]
      refine ⟨⟨fun ⟨v, hv, hB⟩ h => hB (h v hv), fun h => ?_⟩,
        ⟨fun ⟨v, hv, hB⟩ h => hB (h v hv), fun h => ?_⟩⟩
      · by_contra hn
        exact h fun v hv => by_contra fun hB => hn ⟨v, hv, hB⟩
      · by_contra hn
        exact h fun v hv => by_contra fun hB => hn ⟨v, hv, hB⟩

end MFB

/-! ## The data -/

/-- Every hypothesis of a list is true. -/
def AllSat {Mdl : Model.{0} σ} (η : Env Mdl) (H : List (Hyp σ)) : Prop := ∀ x ∈ H, sat η x.2

/-- One hypothesis of a list is true. -/
def SomeSat {Mdl : Model.{0} σ} (η : Env Mdl) (H : List (Hyp σ)) : Prop := ∃ x ∈ H, sat η x.2

/-- ⭐⭐**A tree interpolant** of the split `Δ₁ ; Θ₁ | Δ₂ ; Θ₂` on `C`'s tree: a multiformula with
    annotated binders, its relation symbols common, with `Δ₁ ⊢ M^L, Θ₁` and `M^R, Δ₂ ⊢ Θ₂`. -/
structure TItp (C : Ctx) (Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)) where
  M : MFB σ
  occ : ∀ r, M.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)
  right : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
    SomeSat η Θ₁ ∨ M.satL η
  left : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → M.satR η →
    SomeSat η Θ₂

namespace TItp

variable {C : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}

/-- ⭐**Swapping the parts**: the negated multiformula. -/
def swap (I : TItp C Δ₁ Θ₁ Δ₂ Θ₂) : TItp C Δ₂ Θ₂ Δ₁ Θ₁ where
  M := I.M.neg
  occ r ho := (I.occ r ((MFB.occ_neg r I.M).mp ho)).symm
  right Mdl η hη h₂ := by
    by_cases hM : I.M.satR η
    · exact Or.inl (I.left Mdl η hη h₂ hM)
    · exact Or.inr ((MFB.neg_sat I.M η).2.mpr hM)
  left Mdl η hη h₁ hn := by
    rcases I.right Mdl η hη h₁ with h | h
    · exact h
    · exact absurd h ((MFB.neg_sat I.M η).1.mp hn)

/-- An interpolant given with its readings. -/
def plain (M : MFB σ) (occ : ∀ r, M.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂))
    (right : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
      SomeSat η Θ₁ ∨ M.satL η)
    (left : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → M.satR η →
      SomeSat η Θ₂) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  ⟨M, occ, right, left⟩

end TItp

/-! ## Axioms -/

/-- ⭐**An identity's atoms read the same**, on a fitting environment (by soundness). -/
theorem Hyp.Equiv.sat_of {C : Ctx} {x y : Hyp σ} (hat : x.2.IsAtom) (e : Hyp.Equiv C x y)
    (hx : x.1.In C) (hy : y.1.In C) {Mdl : Model.{0} σ} {η : Env Mdl} (hη : η.Fits C.tree)
    (h : sat η x.2) : sat η y.2 := by
  obtain ⟨z, hz, hz'⟩ :=
    (Der.ax (k := true) (Δ := [x]) (Θ := [y]) hat List.mem_cons_self List.mem_cons_self e).sound
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact hx)
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact hy) Mdl η hη
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact h)
  rw [List.mem_singleton.mp hz] at hz'
  exact hz'

namespace TItp

variable {C : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}

/-- The axiom within the first part: `⊥`. -/
def axFirst {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ₁) (hr : y ∈ Θ₁) (e : Hyp.Equiv C x y)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .bot (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ η hη hΔ => Or.inl ⟨y, hr, e.sat_of hat (h₁ x (List.mem_append_left _ hl))
      (h₁ y (List.mem_append_right _ hr)) hη (hΔ x hl)⟩)
    (fun _ _ _ _ h => h.elim)

/-- The axiom within the second part: `⊤`. -/
def axSecond {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ₂) (hr : y ∈ Θ₂) (e : Hyp.Equiv C x y)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .top (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ _ => Or.inr trivial)
    (fun _ η hη hΔ _ => ⟨y, hr, e.sat_of hat (h₂ x (List.mem_append_left _ hl))
      (h₂ y (List.mem_append_right _ hr)) hη (hΔ x hl)⟩)

/-- ⭐**The axiom across, left atom first**: the atom, read at its place with no route
    (`Hyp.atPlace`), so that it can be read at the end. -/
noncomputable def axCross {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ₁) (hr : y ∈ Θ₂)
    (e : Hyp.Equiv C x y)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  have hx : x.1.In C := h₁ x (List.mem_append_left _ hl)
  have hy : y.1.In C := h₂ y (List.mem_append_right _ hr)
  have hp := Hyp.atPlace hat hx
  have hP : (C.place x.1.focus (hx.tree.sk.has _ x.1.here) C.bd le_rfl).In C :=
    ⟨Tree.Le.refl _, rfl⟩
  plain (.atom ⟨_, hp.choose⟩)
    (fun r ⟨z, hz, ho⟩ => by
      rw [List.mem_singleton.mp hz] at ho
      have ex := (Classical.choice hp.choose_spec.2).occ r
      exact ⟨⟨x, List.mem_append_left _ hl, ex.mp ho⟩,
        ⟨y, List.mem_append_right _ hr, (e.occ r).mp (ex.mp ho)⟩⟩)
    (fun _ η hη hΔ => Or.inr ((Classical.choice hp.choose_spec.2).symm.sat_of hat hx hP hη
      (hΔ x hl)))
    (fun _ η hη _ hM => ⟨y, hr, e.sat_of hat hx hy hη
      ((Classical.choice hp.choose_spec.2).sat_of hp.choose_spec.1 hP hx hη hM)⟩)

/-- ⭐**The axiom across, left atom second**: the first case, swapped. -/
noncomputable def axCross' {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ₂) (hr : y ∈ Θ₁)
    (e : Hyp.Equiv C x y)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  (axCross (Δ₁ := Δ₂) (Θ₁ := Θ₂) (Δ₂ := Δ₁) (Θ₂ := Θ₁) hat hl hr e h₂ h₁).swap

/-- `⊥` on the left of the first part. -/
def botFirst {Γ : Ctx} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ₁) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .bot (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ hΔ => (hΔ _ hl).elim) (fun _ _ _ _ h => h.elim)

/-- `⊥` on the left of the second part. -/
def botSecond {Γ : Ctx} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ₂) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .top (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ _ => Or.inr trivial) (fun _ _ _ hΔ _ => (hΔ _ hl).elim)

/-- `⊤` on the right of the first part. -/
def topFirst {Γ : Ctx} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ₁) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .bot (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ _ => Or.inl ⟨_, hr, trivial⟩) (fun _ _ _ _ h => h.elim)

/-- `⊤` on the right of the second part. -/
def topSecond {Γ : Ctx} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ₂) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .top (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ _ => Or.inr trivial) (fun _ _ _ _ _ => ⟨_, hr, trivial⟩)

/-! ## One-premise rules on the same tree -/

/-- ⭐**A rule whose premise fails wherever its conclusion does** (each part, on the tree), with no
    new relation symbols: the premise's interpolant serves. -/
def inv {Δ₁' Θ₁' Δ₂' Θ₂' : List (Hyp σ)} (I : TItp C Δ₁' Θ₁' Δ₂' Θ₂')
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ → ¬ SomeSat η Θ₁ →
      AllSat η Δ₁' ∧ ¬ SomeSat η Θ₁')
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → ¬ SomeSat η Θ₂ →
      AllSat η Δ₂' ∧ ¬ SomeSat η Θ₂')
    (o₁ : ∀ r, Hyps.Occ r (Δ₁' ++ Θ₁') → Hyps.Occ r (Δ₁ ++ Θ₁))
    (o₂ : ∀ r, Hyps.Occ r (Δ₂' ++ Θ₂') → Hyps.Occ r (Δ₂ ++ Θ₂)) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  M := I.M
  occ r ho := ⟨o₁ r (I.occ r ho).1, o₂ r (I.occ r ho).2⟩
  right Mdl η hη hΔ := by
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · obtain ⟨hΔ', hΘ'⟩ := h₁ Mdl η hη hΔ hΘ
      exact Or.inr ((I.right Mdl η hη hΔ').resolve_left hΘ')
  left Mdl η hη hΔ hM := by
    by_contra hΘ
    obtain ⟨hΔ', hΘ'⟩ := h₂ Mdl η hη hΔ hΘ
    exact hΘ' (I.left Mdl η hη hΔ' hM)

/-! ## Two premises -/

variable {A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : List (Hyp σ)}

/-- ⭐**Two premises, the principal formula in the first part** (`∨` of the interpolants): where the
    conclusion's first part fails, one premise's does; where its second part fails, both premises'
    do. -/
def orComb (I₁ : TItp C A₁ B₁ A₂ B₂) (I₂ : TItp C A₁' B₁' A₂' B₂')
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ → ¬ SomeSat η Θ₁ →
      (AllSat η A₁ ∧ ¬ SomeSat η B₁) ∨ (AllSat η A₁' ∧ ¬ SomeSat η B₁'))
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → ¬ SomeSat η Θ₂ →
      (AllSat η A₂ ∧ ¬ SomeSat η B₂) ∧ (AllSat η A₂' ∧ ¬ SomeSat η B₂'))
    (o₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) ∨ Hyps.Occ r (A₁' ++ B₁') → Hyps.Occ r (Δ₁ ++ Θ₁))
    (o₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) ∨ Hyps.Occ r (A₂' ++ B₂') → Hyps.Occ r (Δ₂ ++ Θ₂)) :
    TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  M := .or I₁.M I₂.M
  occ r ho := by
    rcases List.mem_append.mp ho.choose_spec.1 with hx | hx
    · have := I₁.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inl this.1), o₂ r (.inl this.2)⟩
    · have := I₂.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inr this.1), o₂ r (.inr this.2)⟩
  right Mdl η hη hΔ := by
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · rcases h₁ Mdl η hη hΔ hΘ with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inr (Or.inl ((I₁.right Mdl η hη hA).resolve_left hB))
      · exact Or.inr (Or.inr ((I₂.right Mdl η hη hA).resolve_left hB))
  left Mdl η hη hΔ hM := by
    by_contra hΘ
    obtain ⟨⟨hA, hB⟩, ⟨hA', hB'⟩⟩ := h₂ Mdl η hη hΔ hΘ
    rcases hM with hM | hM
    · exact hB (I₁.left Mdl η hη hA hM)
    · exact hB' (I₂.left Mdl η hη hA' hM)

/-- ⭐**Two premises, the principal formula in the second part** (`∧` of the interpolants). -/
def andComb (I₁ : TItp C A₁ B₁ A₂ B₂) (I₂ : TItp C A₁' B₁' A₂' B₂')
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ → ¬ SomeSat η Θ₁ →
      (AllSat η A₁ ∧ ¬ SomeSat η B₁) ∧ (AllSat η A₁' ∧ ¬ SomeSat η B₁'))
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → ¬ SomeSat η Θ₂ →
      (AllSat η A₂ ∧ ¬ SomeSat η B₂) ∨ (AllSat η A₂' ∧ ¬ SomeSat η B₂'))
    (o₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) ∨ Hyps.Occ r (A₁' ++ B₁') → Hyps.Occ r (Δ₁ ++ Θ₁))
    (o₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) ∨ Hyps.Occ r (A₂' ++ B₂') → Hyps.Occ r (Δ₂ ++ Θ₂)) :
    TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  M := .and I₁.M I₂.M
  occ r ho := by
    rcases List.mem_append.mp ho.choose_spec.1 with hx | hx
    · have := I₁.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inl this.1), o₂ r (.inl this.2)⟩
    · have := I₂.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inr this.1), o₂ r (.inr this.2)⟩
  right Mdl η hη hΔ := by
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · obtain ⟨⟨hA, hB⟩, ⟨hA', hB'⟩⟩ := h₁ Mdl η hη hΔ hΘ
      exact Or.inr ⟨(I₁.right Mdl η hη hA).resolve_left hB,
        (I₂.right Mdl η hη hA').resolve_left hB'⟩
  left Mdl η hη hΔ hM := by
    by_contra hΘ
    rcases h₂ Mdl η hη hΔ hΘ with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hB (I₁.left Mdl η hη hA hM.1)
    · exact hB (I₂.left Mdl η hη hA hM.2)

/-! ## Eigen rules: binding at once -/

/-- ⭐**An eigen rule in the first part**: the premise's interpolant under a first-part binder of
    the new root, annotated with the eigen formula.  The rule's content is three semantic facts: an
    environment of the conclusion's tree, the new root set to any object of its type, fits the
    premise's; where the conclusion's first part fails, some object satisfies the eigen formula and
    makes the premise's first part fail; and the second part does not see the new root. -/
def bindFirst {C' : Ctx} (I : TItp C' A₁ B₁ Δ₂ Θ₂) (r : Root) (T : VarType) (e : Hyp σ)
    (hfit : ∀ (Mdl : Model.{0} σ) (η : Env Mdl) (o : Mdl.frame.Dom T (η.world r.pos)),
      η.Fits C.tree → (η.set r ⟨_, T, o⟩).Fits C'.tree)
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ → ¬ SomeSat η Θ₁ →
      (∃ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2) ∧
        ∀ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2 →
          AllSat (η.set r ⟨_, T, o⟩) A₁ ∧ ¬ SomeSat (η.set r ⟨_, T, o⟩) B₁)
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl) (o : Mdl.frame.Dom T (η.world r.pos)),
      η.Fits C.tree → (AllSat η Δ₂ ↔ AllSat (η.set r ⟨_, T, o⟩) Δ₂) ∧
        (SomeSat η Θ₂ ↔ SomeSat (η.set r ⟨_, T, o⟩) Θ₂))
    (o₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) → Hyps.Occ r (Δ₁ ++ Θ₁)) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  M := .bind r T true e I.M
  occ r' ho := ⟨o₁ r' (I.occ r' ho).1, (I.occ r' ho).2⟩
  right Mdl η hη hΔ := by
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · obtain ⟨hex, hall⟩ := h₁ Mdl η hη hΔ hΘ
      exact Or.inr ⟨hex, fun o he => (I.right Mdl _ (hfit Mdl η o hη) (hall o he).1).resolve_left
        (hall o he).2⟩
  left Mdl η hη hΔ hM := by
    obtain ⟨o, hM⟩ := hM
    have hs := h₂ Mdl η o hη
    exact hs.2.mpr (I.left Mdl _ (hfit Mdl η o hη) (hs.1.mp hΔ) hM)

/-- ⭐**An eigen rule in the second part**: the first-part case seen through the swap. -/
def bindSecond {C' : Ctx} (I : TItp C' Δ₁ Θ₁ A₂ B₂) (r : Root) (T : VarType) (e : Hyp σ)
    (hfit : ∀ (Mdl : Model.{0} σ) (η : Env Mdl) (o : Mdl.frame.Dom T (η.world r.pos)),
      η.Fits C.tree → (η.set r ⟨_, T, o⟩).Fits C'.tree)
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → ¬ SomeSat η Θ₂ →
      (∃ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2) ∧
        ∀ o : Mdl.frame.Dom T (η.world r.pos), sat (η.set r ⟨_, T, o⟩) e.2 →
          AllSat (η.set r ⟨_, T, o⟩) A₂ ∧ ¬ SomeSat (η.set r ⟨_, T, o⟩) B₂)
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl) (o : Mdl.frame.Dom T (η.world r.pos)),
      η.Fits C.tree → (AllSat η Δ₁ ↔ AllSat (η.set r ⟨_, T, o⟩) Δ₁) ∧
        (SomeSat η Θ₁ ↔ SomeSat (η.set r ⟨_, T, o⟩) Θ₁))
    (o₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) → Hyps.Occ r (Δ₂ ++ Θ₂)) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  (bindFirst (Δ₁ := Δ₂) (Θ₁ := Θ₂) (Δ₂ := Δ₁) (Θ₂ := Θ₁) I.swap r T e hfit h₂ h₁ o₂).swap

end TItp

/-! ## The end: the plain reading as a formula -/

/-- The slot a binder at `Y` uses is no root of `Y` with a fresh entry. -/
theorem slot_not_typed {Y : Ctx} {T : VarType} {r : Root}
    (hr : (Y.addEntry (.decl T)).tree.Typed r) : r ≠ ⟨Y.focus, .bnd Y.sd⟩ := by
  intro e
  subst e
  have ht : (Y.addEntry (.decl T)).tree.Typed
      ⟨(Y.addEntry (.decl T)).focus, .bnd (Y.addEntry (.decl T)).sd⟩ := by
    rw [Ctx.sd_addEntry]; exact hr
  exact (Y.addEntry (.decl T)).slots.ne ht _ rfl

/-- The abstraction's source environment agrees with the fresh root set. -/
theorem abstract_agree {Mdl : Model.{0} σ} {Y : Ctx} {T : VarType} (η : Env Mdl)
    (o : Mdl.frame.Dom T (η.world Y.focus)) :
    Env.Agree (Y.addEntry (.decl T)).tree
      ((Subst.id.set Y.toView.newRoot (.ren (.root ⟨Y.focus, .bnd Y.sd⟩)) : Subst σ).env
        (η.set ⟨Y.focus, .bnd Y.sd⟩ ⟨_, T, o⟩))
      (η.set Y.toView.newRoot ⟨_, T, o⟩) := by
  refine ⟨fun _ _ => rfl, fun r hr => ?_⟩
  have hslot := slot_not_typed hr
  by_cases h : r = Y.toView.newRoot
  · subst h
    simp [Subst.env, Subst.set_self, SubE.val, Env.get_root, Env.set]
  · simp [Subst.env, Subst.set_ne h, Subst.id, SubE.val, Env.get_root, Env.set, h, hslot]

/-- ⭐**Binding a fresh root**: the existential over its abstracted slot says that some object of
    the type, put at the fresh root, satisfies the formula. -/
theorem sat_ex_abstractFresh {Mdl : Model.{0} σ} {Y : Ctx} {T : VarType}
    (χ : WFF σ (Y.addEntry (.decl T))) {η : Env Mdl} (hη : η.Fits Y.tree) :
    sat η (WFF.ex T χ.abstractFresh) ↔
      ∃ o : Mdl.frame.Dom T (η.world Y.focus), sat (η.set Y.toView.newRoot ⟨_, T, o⟩) χ := by
  simp only [sat, Ctx.node_zero]
  refine exists_congr fun o => ?_
  unfold WFF.abstractFresh
  rw [sat_subst (Model.full _) χ _ (hη.bind o)]
  exact sat_agree χ (abstract_agree η o)

/-- ⭐**Binding a fresh root universally.** -/
theorem sat_all_abstractFresh {Mdl : Model.{0} σ} {Y : Ctx} {T : VarType}
    (χ : WFF σ (Y.addEntry (.decl T))) {η : Env Mdl} (hη : η.Fits Y.tree) :
    sat η (WFF.all T χ.abstractFresh) ↔
      ∀ o : Mdl.frame.Dom T (η.world Y.focus), sat (η.set Y.toView.newRoot ⟨_, T, o⟩) χ := by
  simp only [sat, Ctx.node_zero]
  refine forall_congr' fun o => ?_
  unfold WFF.abstractFresh
  rw [sat_subst (Model.full _) χ _ (hη.bind o)]
  exact sat_agree χ (abstract_agree η o)

namespace MFB

/-- ⭐**Readable at the focus of `Y`**: every hypothesis at `Y`'s focus with no route on a tree
    within `Y`'s, every binder binding `Y`'s fresh root (and what is under it readable one entry
    on). -/
def FScoped : MFB σ → Ctx → Prop
  | atom x, Y => x.1.tree.Le Y.tree ∧ x.1.sd = Y.sd ∧ x.1.focus = Y.focus ∧ x.1.past = []
  | top, _ => True
  | bot, _ => True
  | and A B, Y => A.FScoped Y ∧ B.FScoped Y
  | or A B, Y => A.FScoped Y ∧ B.FScoped Y
  | bind r T _ _ B, Y => r = Y.toView.newRoot ∧ B.FScoped (Y.addEntry (.decl T))
  | opn y _ B, Y => ∃ hy : ∃ X, Y.Wit y X, B.FScoped (Y.openW y hy)
  | branch p c _ B, Y => p = Y.focus ∧ c = Y.new ∧ B.FScoped Y.push

/-- A hypothesis readable at the focus, moved there. -/
theorem FScoped.moves {x : Hyp σ} {Y : Ctx} (h : (atom x).FScoped Y) :
    x.1.Moves (fun p => p) Y :=
  ⟨⟨h.2.2.1.symm, .of_le h.1⟩, h.2.1, by rw [h.2.2.2]; exact List.nil_prefix⟩

/-- ⭐**The plain reading as one formula** at `Y`: hypotheses moved to the focus, binders as
    quantifiers over their abstracted roots. -/
def conv : (M : MFB σ) → (Y : Ctx) → M.FScoped Y → WFF σ Y
  | atom x, _, h => x.2.move (FScoped.moves h)
  | top, _, _ => .top
  | bot, _, _ => .bot
  | and A B, Y, h => .and (A.conv Y h.1) (B.conv Y h.2)
  | or A B, Y, h => .or (A.conv Y h.1) (B.conv Y h.2)
  | bind _ T true _ B, _, h => .ex T (B.conv _ h.2).abstractFresh
  | bind _ T false _ B, _, h => .all T (B.conv _ h.2).abstractFresh
  | opn y true B, Y, h => .optx y h.1 (B.conv (Y.openW y h.1) h.2)
  | opn y false B, Y, h => .imp (.optx y h.1 .top) (.optx y h.1 (B.conv (Y.openW y h.1) h.2))
  | branch _ _ true B, Y, h => WFF.dia (B.conv Y.push h.2.2)
  | branch _ _ false B, Y, h => .box (B.conv Y.push h.2.2)

/-- ⭐⭐**The formula reads as the plain reading**, on an environment fitting the tree. -/
theorem sat_conv {Mdl : Model.{0} σ} : ∀ (M : MFB σ) (Y : Ctx) (h : M.FScoped Y) (η : Env Mdl),
    η.Fits Y.tree → (sat η (M.conv Y h) ↔ M.satP η)
  | atom x, _, h, η, _ => sat_move x.2 (FScoped.moves h) η
  | top, _, _, _, _ => Iff.rfl
  | bot, _, _, _, _ => Iff.rfl
  | and A B, Y, h, η, hη => and_congr (sat_conv A Y h.1 η hη) (sat_conv B Y h.2 η hη)
  | or A B, Y, h, η, hη => or_congr (sat_conv A Y h.1 η hη) (sat_conv B Y h.2 η hη)
  | bind r T true _ B, Y, h, η, hη => by
      obtain ⟨rfl, hB⟩ := h
      simp only [conv, satP]
      rw [sat_ex_abstractFresh _ hη]
      exact exists_congr fun o => sat_conv B _ hB _ (hη.addEntry o)
  | bind r T false _ B, Y, h, η, hη => by
      obtain ⟨rfl, hB⟩ := h
      simp only [conv, satP]
      rw [sat_all_abstractFresh _ hη]
      exact forall_congr' fun o => sat_conv B _ hB _ (hη.addEntry o)
  | opn y true B, Y, ⟨hy, hB⟩, η, hη => by
      simp only [conv, satP, sat]
      exact ⟨fun h => ⟨h.1, (sat_conv B _ hB η (hη.openW hy h.1)).mp h.2⟩,
        fun h => ⟨h.1, (sat_conv B _ hB η (hη.openW hy h.1)).mpr h.2⟩⟩
  | opn y false B, Y, ⟨hy, hB⟩, η, hη => by
      simp only [conv, satP, sat]
      exact ⟨fun h hs => (sat_conv B _ hB η (hη.openW hy hs)).mp (h ⟨hs, trivial⟩).2,
        fun h hs => ⟨hs.1, (sat_conv B _ hB η (hη.openW hy hs.1)).mpr (h hs.1)⟩⟩
  | branch _ _ true B, Y, ⟨rfl, rfl, hB⟩, η, hη => by
      have ih : ∀ v, Mdl.frame.R (η.world Y.focus) v →
          (sat (η.push Y.new v) (B.conv Y.push hB) ↔ B.satP (η.push Y.new v)) :=
        fun v hv => sat_conv B _ hB _ (hη.push false hv)
      simp only [conv, satP, sat]
      constructor
      · intro h
        by_contra hn
        exact h fun v hv hs => hn ⟨v, hv, (ih v hv).mp hs⟩
      · rintro ⟨v, hv, hs⟩ h
        exact h v hv ((ih v hv).mpr hs)
  | branch _ _ false B, Y, ⟨rfl, rfl, hB⟩, η, hη => by
      simp only [conv, satP, sat]
      exact forall_congr' fun v => forall_congr' fun hv => sat_conv B _ hB _ (hη.push false hv)

/-- The formula uses only the hypotheses' relation symbols. -/
theorem occ_conv (r : σ.RelSyms) : ∀ (M : MFB σ) (Y : Ctx) (h : M.FScoped Y),
    (M.conv Y h).Occ r → M.Occ r
  | atom x, _, h, ho => ⟨x, List.mem_singleton_self _, (WFF.occ_move r _ _).mp ho⟩
  | top, _, _, ho => ho.elim
  | bot, _, _, ho => ho.elim
  | and A B, Y, h, ho => by
      rcases ho with ho | ho
      · obtain ⟨y, hy, hy'⟩ := occ_conv r A Y h.1 ho
        exact ⟨y, List.mem_append_left _ hy, hy'⟩
      · obtain ⟨y, hy, hy'⟩ := occ_conv r B Y h.2 ho
        exact ⟨y, List.mem_append_right _ hy, hy'⟩
  | or A B, Y, h, ho => by
      rcases ho with ho | ho
      · obtain ⟨y, hy, hy'⟩ := occ_conv r A Y h.1 ho
        exact ⟨y, List.mem_append_left _ hy, hy'⟩
      · obtain ⟨y, hy, hy'⟩ := occ_conv r B Y h.2 ho
        exact ⟨y, List.mem_append_right _ hy, hy'⟩
  | bind _ T true _ B, _, h, ho => occ_conv r B _ h.2 ((WFF.occ_subst r _ _ _).mp ho)
  | bind _ T false _ B, _, h, ho => occ_conv r B _ h.2 ((WFF.occ_subst r _ _ _).mp ho)
  | opn _ true B, _, h, ho => occ_conv r B _ h.2 ho
  | opn _ false B, _, h, ho => by
      rcases ho with ho | ho
      · exact ho.elim
      · exact occ_conv r B _ h.2 ho
  | branch _ _ true B, _, h, ho => by
      rcases ho with ((ho | ho) | ho)
      · exact occ_conv r B _ h.2.2 ho
      · exact ho.elim
      · exact ho.elim
  | branch _ _ false B, _, h, ho => occ_conv r B _ h.2.2 ho

end MFB

/-- ⭐⭐**Craig at the end**: a tree interpolant readable at the focus is one formula there, with
    the common relation symbols, implied by the first part (`Δ₁ ⊢ χ, Θ₁`) and implying the second
    (`χ, Δ₂ ⊢ Θ₂`). -/
theorem TItp.formula {C : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)} (I : TItp C Δ₁ Θ₁ Δ₂ Θ₂)
    (h : I.M.FScoped C) :
    ∃ χ : WFF σ C, (∀ r, χ.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)) ∧
      (∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
        SomeSat η Θ₁ ∨ sat η χ) ∧
      (∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → sat η χ →
        SomeSat η Θ₂) :=
  ⟨I.M.conv C h, fun r ho => I.occ r (MFB.occ_conv r I.M C h ho),
    fun Mdl η hη hΔ => (I.right Mdl η hη hΔ).imp_right fun hM =>
      (MFB.sat_conv I.M C h η hη).mpr (MFB.satL_P I.M η hM),
    fun Mdl η hη hΔ hχ =>
      I.left Mdl η hη hΔ (MFB.satP_R I.M η ((MFB.sat_conv I.M C h η hη).mp hχ))⟩

/-! ## Derivations on a larger tree -/

/-- ⭐**A derivation carries to a larger tree at the same place**, its hypotheses unchanged, no
    higher. -/
theorem Der.onTree {k : Bool} {C X : Ctx} {Δ Θ : List (Hyp σ)} (d : Der σ k C Δ Θ) (h : C.In X)
    (hΔ : HypsIn Δ C) (hΘ : HypsIn Θ C) :
    ∃ d' : Der σ k (C.on X h) Δ Θ, d'.height ≤ d.height := by
  have self : ∀ H : List (Hyp σ), Hyps.Moved (fun p => p) (fun r => r.name) H H := by
    intro H x hx
    refine ⟨x, hx, Ctx.Moves.of_le (.refl x.1), by simp, ?_⟩
    rw [WFF.move_id _ _ (.refl x.1) (fun _ _ => rfl), WFF.mono_self]
  have hin : ∀ H : List (Hyp σ), HypsIn H C → HypsIn H (C.on X h) :=
    fun H hH x hx => (hH x hx).trans ⟨h.tree, h.sd⟩
  exact Der.mapH (C' := C.on X h) d (.of_le h.tree) h.sd hΔ hΘ (hin Δ hΔ) (hin Θ hΘ) (self Δ)
    (self Θ)

end V13
