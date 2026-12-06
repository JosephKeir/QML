import QML.QML_v13_SeqCraig
import QML.QML_v13_SeqSound

/-!
# QML v13 — tree interpolants

Spec §5.19-§5.20, milestone 1, step 1.  Craig **tree to tree**: a split `Δ₁ ; Θ₁ | Δ₂ ; Θ₂` of a
tree sequent on `C` has an interpolant on the same tree.  Binding is **deferred**: an eigenroot is
not bound at its rule but *recorded* (`Rec`), with the part it belongs to and its eigen formula,
and the interpolant lives on `C`'s tree extended by the recorded roots (the tree of `TItp.X`).  A
recorded root is bound when its node is closed, or at the end.

The two halves are semantic, on the models completeness uses (`Model.{0}`):
* `TItp.right`: the first part's hypotheses and its recorded eigen formulas give one of its
  conclusions or the interpolant (`Δ₁ ⊢ M, Θ₁`);
* `TItp.left`: the interpolant, the second part's hypotheses and its recorded eigen formulas give
  one of its conclusions (`M, Δ₂ ⊢ Θ₂`).

This file: the truth of a multiformula, the data, the axioms, swapping the parts (by negation),
and one-premise rules on the same tree.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The truth of a multiformula -/

namespace MF

/-- ⭐**A multiformula is true** in an environment: its hypotheses read there. -/
def sat {Mdl : Model.{0} σ} (η : Env Mdl) : MF σ → Prop
  | atom x => V13.sat η x.2
  | top => True
  | bot => False
  | and A B => A.sat η ∧ B.sat η
  | or A B => A.sat η ∨ B.sat η

/-- ⭐**The negation is true just when the multiformula is not.** -/
theorem sat_neg {Mdl : Model.{0} σ} (η : Env Mdl) : ∀ A : MF σ, A.neg.sat η ↔ ¬ A.sat η
  | atom _ => Iff.rfl
  | top => by simp only [neg, sat, not_true]
  | bot => by simp only [neg, sat, not_false_eq_true]
  | and A B => by
      simp only [neg, sat, sat_neg η A, sat_neg η B]
      tauto
  | or A B => by
      simp only [neg, sat, sat_neg η A, sat_neg η B]
      tauto

/-- The negation uses the same relation symbols. -/
theorem occ_neg (r : σ.RelSyms) (A : MF σ) : A.neg.Occ r ↔ A.Occ r := by
  simp only [Occ, Hyps.Occ, atoms_neg, List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, ho⟩
    exact ⟨y, hy, by simpa [Hyp.neg, WFF.Occ] using ho⟩
  · rintro ⟨y, hy, ho⟩
    exact ⟨_, ⟨y, hy, rfl⟩, by simpa [Hyp.neg, WFF.Occ] using ho⟩

end MF

/-! ## The data -/

/-- ⭐**A recorded eigenroot**: the root, its type, the part it belongs to (`true`: the first), and
    its eigen formula. -/
structure Rec (σ : Signature) where
  root : Root
  ty : VarType
  first : Bool
  eig : Hyp σ

/-- The record seen from the other part. -/
def Rec.flip (r : Rec σ) : Rec σ := { r with first := !r.first }

/-- Every hypothesis of a list is true. -/
def AllSat {Mdl : Model.{0} σ} (η : Env Mdl) (H : List (Hyp σ)) : Prop := ∀ x ∈ H, sat η x.2

/-- One hypothesis of a list is true. -/
def SomeSat {Mdl : Model.{0} σ} (η : Env Mdl) (H : List (Hyp σ)) : Prop := ∃ x ∈ H, sat η x.2

/-- The recorded eigen formulas of one part are true. -/
def RecSat {Mdl : Model.{0} σ} (η : Env Mdl) (R : List (Rec σ)) (b : Bool) : Prop :=
  ∀ r ∈ R, r.first = b → sat η r.eig.2

theorem RecSat.flip {Mdl : Model.{0} σ} {η : Env Mdl} {R : List (Rec σ)} {b : Bool} :
    RecSat η (R.map Rec.flip) b ↔ RecSat η R (!b) := by
  constructor
  · intro h r hr hb
    exact h r.flip (List.mem_map_of_mem hr) (by simp [Rec.flip, hb])
  · intro h r hr hb
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    exact h r' hr' (by simp only [Rec.flip] at hb; rw [← hb, Bool.not_not])

/-- ⭐⭐**A tree interpolant** of the split `Δ₁ ; Θ₁ | Δ₂ ; Θ₂` on `C`'s tree, with deferred binding:
    the tree extended by the recorded roots, the records, and a multiformula on it.  Its pieces lie
    in the extended tree, its relation symbols are common, and the two halves hold. -/
structure TItp (C : Ctx) (Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)) where
  /-- A context on the extended tree. -/
  X : Ctx
  inX : C.In X
  recs : List (Rec σ)
  M : MF σ
  piece : ∀ x ∈ M.atoms, x.1.In X
  occ : ∀ r, M.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂)
  /-- `Δ₁ ⊢ M, Θ₁`, the first part's eigen formulas assumed. -/
  right : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits X.tree → AllSat η Δ₁ →
    RecSat η recs true → SomeSat η Θ₁ ∨ M.sat η
  /-- `M, Δ₂ ⊢ Θ₂`, the second part's eigen formulas assumed. -/
  left : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits X.tree → AllSat η Δ₂ →
    RecSat η recs false → M.sat η → SomeSat η Θ₂

namespace TItp

variable {C : Ctx} {Δ₁ Θ₁ Δ₂ Θ₂ : List (Hyp σ)}

/-- ⭐**Swapping the parts**: the negated multiformula, each record seen from the other part. -/
def swap (I : TItp C Δ₁ Θ₁ Δ₂ Θ₂) : TItp C Δ₂ Θ₂ Δ₁ Θ₁ where
  X := I.X
  inX := I.inX
  recs := I.recs.map Rec.flip
  M := I.M.neg
  piece x hx := by
    rw [MF.atoms_neg] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact I.piece y hy
  occ r ho := (I.occ r ((MF.occ_neg r I.M).mp ho)).symm
  right Mdl η hη h₂ hr := by
    by_cases hM : I.M.sat η
    · exact Or.inl (I.left Mdl η hη h₂ (RecSat.flip.mp hr) hM)
    · exact Or.inr ((MF.sat_neg η I.M).mpr hM)
  left Mdl η hη h₁ hr hn := by
    rcases I.right Mdl η hη h₁ (RecSat.flip.mp hr) with h | h
    · exact h
    · exact absurd h ((MF.sat_neg η I.M).mp hn)

/-- An interpolant with nothing recorded, on `C`'s own tree. -/
def plain (M : MF σ) (piece : ∀ x ∈ M.atoms, x.1.In C)
    (occ : ∀ r, M.Occ r → Hyps.Occ r (Δ₁ ++ Θ₁) ∧ Hyps.Occ r (Δ₂ ++ Θ₂))
    (right : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ →
      SomeSat η Θ₁ ∨ M.sat η)
    (left : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → M.sat η →
      SomeSat η Θ₂) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  X := C
  inX := .refl _
  recs := []
  M := M
  piece := piece
  occ := occ
  right Mdl η hη h₁ _ := right Mdl η hη h₁
  left Mdl η hη h₂ _ hM := left Mdl η hη h₂ hM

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
  plain .bot (fun _ h => by cases h) (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ η hη hΔ => Or.inl ⟨y, hr, e.sat_of hat (h₁ x (List.mem_append_left _ hl))
      (h₁ y (List.mem_append_right _ hr)) hη (hΔ x hl)⟩)
    (fun _ _ _ _ h => h.elim)

/-- The axiom within the second part: `⊤`. -/
def axSecond {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ₂) (hr : y ∈ Θ₂) (e : Hyp.Equiv C x y)
    (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .top (fun _ h => by cases h) (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ _ => Or.inr trivial)
    (fun _ η hη hΔ _ => ⟨y, hr, e.sat_of hat (h₂ x (List.mem_append_left _ hl))
      (h₂ y (List.mem_append_right _ hr)) hη (hΔ x hl)⟩)

/-- ⭐**The axiom across, left atom first**: the atom itself. -/
def axCross {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ₁) (hr : y ∈ Θ₂) (e : Hyp.Equiv C x y)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain (.atom x)
    (fun z hz => by
      rw [List.mem_singleton.mp hz]; exact h₁ x (List.mem_append_left _ hl))
    (fun r ⟨z, hz, ho⟩ => by
      rw [List.mem_singleton.mp hz] at ho
      exact ⟨⟨x, List.mem_append_left _ hl, ho⟩,
        ⟨y, List.mem_append_right _ hr, (e.occ r).mp ho⟩⟩)
    (fun _ η _ hΔ => Or.inr (hΔ x hl))
    (fun _ η hη _ hM => ⟨y, hr, e.sat_of hat (h₁ x (List.mem_append_left _ hl))
      (h₂ y (List.mem_append_right _ hr)) hη hM⟩)

/-- ⭐**The axiom across, left atom second**: the negation of the right atom. -/
def axCross' {x y : Hyp σ} (hat : x.2.IsAtom) (hl : x ∈ Δ₂) (hr : y ∈ Θ₁) (e : Hyp.Equiv C x y)
    (h₁ : HypsIn (Δ₁ ++ Θ₁) C) (h₂ : HypsIn (Δ₂ ++ Θ₂) C) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  (axCross (Δ₁ := Δ₂) (Θ₁ := Θ₂) (Δ₂ := Δ₁) (Θ₂ := Θ₁) hat hl hr e h₂ h₁).swap

/-- `⊥` on the left of the first part. -/
def botFirst {Γ : Ctx} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ₁) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .bot (fun _ h => by cases h) (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ hΔ => (hΔ _ hl).elim) (fun _ _ _ _ h => h.elim)

/-- `⊥` on the left of the second part. -/
def botSecond {Γ : Ctx} (hl : ⟨Γ, (.bot : WFF σ Γ)⟩ ∈ Δ₂) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .top (fun _ h => by cases h) (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ _ => Or.inr trivial) (fun _ _ _ hΔ _ => (hΔ _ hl).elim)

/-- `⊤` on the right of the first part. -/
def topFirst {Γ : Ctx} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ₁) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .bot (fun _ h => by cases h) (fun _ ⟨_, h, _⟩ => by cases h)
    (fun _ _ _ _ => Or.inl ⟨_, hr, trivial⟩) (fun _ _ _ _ h => h.elim)

/-- `⊤` on the right of the second part. -/
def topSecond {Γ : Ctx} (hr : ⟨Γ, (.top : WFF σ Γ)⟩ ∈ Θ₂) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  plain .top (fun _ h => by cases h) (fun _ ⟨_, h, _⟩ => by cases h)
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
  X := I.X
  inX := I.inX
  recs := I.recs
  M := I.M
  piece := I.piece
  occ r ho := ⟨o₁ r (I.occ r ho).1, o₂ r (I.occ r ho).2⟩
  right Mdl η hη hΔ hr := by
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · obtain ⟨hΔ', hΘ'⟩ := h₁ Mdl η (hη.anti I.inX.tree) hΔ hΘ
      exact Or.inr ((I.right Mdl η hη hΔ' hr).resolve_left hΘ')
  left Mdl η hη hΔ hr hM := by
    by_contra hΘ
    obtain ⟨hΔ', hΘ'⟩ := h₂ Mdl η (hη.anti I.inX.tree) hΔ hΘ
    exact hΘ' (I.left Mdl η hη hΔ' hr hM)

/-! ## Two premises -/

variable {A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : List (Hyp σ)}

/-- ⭐**Two premises, the principal formula in the first part** (`∨` of the interpolants): where the
    conclusion's first part fails, one premise's does; where its second part fails, both premises'
    do.  The second premise is taken on the first's extended tree, so their records do not clash. -/
def orComb {C₂ : Ctx} (I₁ : TItp C A₁ B₁ A₂ B₂) (I₂ : TItp C₂ A₁' B₁' A₂' B₂')
    (h12 : I₁.X.In C₂)
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ → ¬ SomeSat η Θ₁ →
      (AllSat η A₁ ∧ ¬ SomeSat η B₁) ∨ (AllSat η A₁' ∧ ¬ SomeSat η B₁'))
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → ¬ SomeSat η Θ₂ →
      (AllSat η A₂ ∧ ¬ SomeSat η B₂) ∧ (AllSat η A₂' ∧ ¬ SomeSat η B₂'))
    (o₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) ∨ Hyps.Occ r (A₁' ++ B₁') → Hyps.Occ r (Δ₁ ++ Θ₁))
    (o₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) ∨ Hyps.Occ r (A₂' ++ B₂') → Hyps.Occ r (Δ₂ ++ Θ₂)) :
    TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  X := I₂.X
  inX := (I₁.inX.trans h12).trans I₂.inX
  recs := I₂.recs ++ I₁.recs
  M := .or I₁.M I₂.M
  piece x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact (I₁.piece x hx).trans (h12.trans I₂.inX)
    · exact I₂.piece x hx
  occ r ho := by
    rcases List.mem_append.mp ho.choose_spec.1 with hx | hx
    · have := I₁.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inl this.1), o₂ r (.inl this.2)⟩
    · have := I₂.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inr this.1), o₂ r (.inr this.2)⟩
  right Mdl η hη hΔ hr := by
    have hη₁ : η.Fits I₁.X.tree := hη.anti (h12.tree.trans I₂.inX.tree)
    have hC : η.Fits C.tree := hη₁.anti I₁.inX.tree
    have hr₁ : RecSat η I₁.recs true := fun r hr' => hr r (List.mem_append_right _ hr')
    have hr₂ : RecSat η I₂.recs true := fun r hr' => hr r (List.mem_append_left _ hr')
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · rcases h₁ Mdl η hC hΔ hΘ with ⟨hA, hB⟩ | ⟨hA, hB⟩
      · exact Or.inr (Or.inl ((I₁.right Mdl η hη₁ hA hr₁).resolve_left hB))
      · exact Or.inr (Or.inr ((I₂.right Mdl η hη hA hr₂).resolve_left hB))
  left Mdl η hη hΔ hr hM := by
    have hη₁ : η.Fits I₁.X.tree := hη.anti (h12.tree.trans I₂.inX.tree)
    have hC : η.Fits C.tree := hη₁.anti I₁.inX.tree
    by_contra hΘ
    obtain ⟨⟨hA, hB⟩, ⟨hA', hB'⟩⟩ := h₂ Mdl η hC hΔ hΘ
    rcases hM with hM | hM
    · exact hB (I₁.left Mdl η hη₁ hA (fun r hr' => hr r (List.mem_append_right _ hr')) hM)
    · exact hB' (I₂.left Mdl η hη hA' (fun r hr' => hr r (List.mem_append_left _ hr')) hM)

/-- ⭐**Two premises, the principal formula in the second part** (`∧` of the interpolants). -/
def andComb {C₂ : Ctx} (I₁ : TItp C A₁ B₁ A₂ B₂) (I₂ : TItp C₂ A₁' B₁' A₂' B₂')
    (h12 : I₁.X.In C₂)
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₁ → ¬ SomeSat η Θ₁ →
      (AllSat η A₁ ∧ ¬ SomeSat η B₁) ∧ (AllSat η A₁' ∧ ¬ SomeSat η B₁'))
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C.tree → AllSat η Δ₂ → ¬ SomeSat η Θ₂ →
      (AllSat η A₂ ∧ ¬ SomeSat η B₂) ∨ (AllSat η A₂' ∧ ¬ SomeSat η B₂'))
    (o₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) ∨ Hyps.Occ r (A₁' ++ B₁') → Hyps.Occ r (Δ₁ ++ Θ₁))
    (o₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) ∨ Hyps.Occ r (A₂' ++ B₂') → Hyps.Occ r (Δ₂ ++ Θ₂)) :
    TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  X := I₂.X
  inX := (I₁.inX.trans h12).trans I₂.inX
  recs := I₂.recs ++ I₁.recs
  M := .and I₁.M I₂.M
  piece x hx := by
    rcases List.mem_append.mp hx with hx | hx
    · exact (I₁.piece x hx).trans (h12.trans I₂.inX)
    · exact I₂.piece x hx
  occ r ho := by
    rcases List.mem_append.mp ho.choose_spec.1 with hx | hx
    · have := I₁.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inl this.1), o₂ r (.inl this.2)⟩
    · have := I₂.occ r ⟨_, hx, ho.choose_spec.2⟩
      exact ⟨o₁ r (.inr this.1), o₂ r (.inr this.2)⟩
  right Mdl η hη hΔ hr := by
    have hη₁ : η.Fits I₁.X.tree := hη.anti (h12.tree.trans I₂.inX.tree)
    have hC : η.Fits C.tree := hη₁.anti I₁.inX.tree
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · obtain ⟨⟨hA, hB⟩, ⟨hA', hB'⟩⟩ := h₁ Mdl η hC hΔ hΘ
      exact Or.inr ⟨(I₁.right Mdl η hη₁ hA (fun r hr' => hr r (List.mem_append_right _ hr'))
        ).resolve_left hB,
        (I₂.right Mdl η hη hA' (fun r hr' => hr r (List.mem_append_left _ hr'))).resolve_left hB'⟩
  left Mdl η hη hΔ hr hM := by
    have hη₁ : η.Fits I₁.X.tree := hη.anti (h12.tree.trans I₂.inX.tree)
    have hC : η.Fits C.tree := hη₁.anti I₁.inX.tree
    by_contra hΘ
    rcases h₂ Mdl η hC hΔ hΘ with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact hB (I₁.left Mdl η hη₁ hA (fun r hr' => hr r (List.mem_append_right _ hr')) hM.1)
    · exact hB (I₂.left Mdl η hη hA (fun r hr' => hr r (List.mem_append_left _ hr')) hM.2)

/-! ## Recording an eigenroot -/

/-- ⭐**An eigen rule in the first part**: its root and eigen formula recorded, the premise's
    interpolant kept.  Where the conclusion's first part fails and the eigen formula holds, the
    premise's first part fails. -/
def recordFirst {C' : Ctx} {A₁ B₁ : List (Hyp σ)} (I : TItp C' A₁ B₁ Δ₂ Θ₂) (hC : C.In C')
    (r : Root) (T : VarType) (e : Hyp σ)
    (h₁ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C'.tree → AllSat η Δ₁ → sat η e.2 →
      ¬ SomeSat η Θ₁ → AllSat η A₁ ∧ ¬ SomeSat η B₁)
    (o₁ : ∀ r, Hyps.Occ r (A₁ ++ B₁) → Hyps.Occ r (Δ₁ ++ Θ₁)) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ where
  X := I.X
  inX := hC.trans I.inX
  recs := I.recs ++ [⟨r, T, true, e⟩]
  M := I.M
  piece := I.piece
  occ r ho := ⟨o₁ r (I.occ r ho).1, (I.occ r ho).2⟩
  right Mdl η hη hΔ hr := by
    by_cases hΘ : SomeSat η Θ₁
    · exact Or.inl hΘ
    · have he : sat η e.2 :=
        hr ⟨r, T, true, e⟩ (List.mem_append_right _ (List.mem_singleton_self _)) rfl
      obtain ⟨hA, hB⟩ := h₁ Mdl η (hη.anti I.inX.tree) hΔ he hΘ
      exact Or.inr ((I.right Mdl η hη hA fun r' hr' => hr r' (List.mem_append_left _ hr')
        ).resolve_left hB)
  left Mdl η hη hΔ hr hM :=
    I.left Mdl η hη hΔ (fun r' hr' => hr r' (List.mem_append_left _ hr')) hM

/-- ⭐**An eigen rule in the second part**: the first-part case seen through the swap. -/
def recordSecond {C' : Ctx} {A₂ B₂ : List (Hyp σ)} (I : TItp C' Δ₁ Θ₁ A₂ B₂) (hC : C.In C')
    (r : Root) (T : VarType) (e : Hyp σ)
    (h₂ : ∀ (Mdl : Model.{0} σ) (η : Env Mdl), η.Fits C'.tree → AllSat η Δ₂ → sat η e.2 →
      ¬ SomeSat η Θ₂ → AllSat η A₂ ∧ ¬ SomeSat η B₂)
    (o₂ : ∀ r, Hyps.Occ r (A₂ ++ B₂) → Hyps.Occ r (Δ₂ ++ Θ₂)) : TItp C Δ₁ Θ₁ Δ₂ Θ₂ :=
  (recordFirst (Δ₁ := Δ₂) (Θ₁ := Θ₂) I.swap hC r T e h₂ o₂).swap

end TItp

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
