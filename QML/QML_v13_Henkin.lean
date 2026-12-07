import QML.QML_v13_Limit

/-!
# QML v13 — the Henkin construction: one tree, completed all at once

Spec §5.17.  A **stage** is a context (its tree, the stage's language) and a consistent set of
hypotheses in it.  Each step serves a request:
* a formula at a context of the stage is **decided**: added, read in the stage's tree, if that stays
  consistent, else its negation.  An added `∃ⁱ` gets a fresh root at its walk node (`exWit`), an
  added `◇⁰_y` opens `y` (`optWit`), and an added `¬□ψ` a fresh branch with `¬ψ` (`boxWit`).
  Each is consistent by the rule it inverts: `∃`- and `◇⁰`-elimination, and `□`-introduction;
* D: a fresh branch at any position (`serial`, by `D_open`);
* a strong law: a fresh root with the law's fact (`coverStep`, by `cover`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Consistency at a stage -/

/-- ⭐**No contradiction from the set**, in the tree of `C`. -/
def Cons (C : Ctx) (T : Set (Hyp σ)) : Prop :=
  ∀ H : List (Hyp σ), (∀ x ∈ H, x ∈ T) → HypsIn H C → IsEmpty (Proof σ C H .bot)

/-- One more hypothesis keeps consistency, when it gives no contradiction with the rest. -/
theorem Cons.of_insert {C : Ctx} {T : Set (Hyp σ)} {x : Hyp σ} (_ : x.1.In C)
    (h : ∀ H : List (Hyp σ), (∀ y ∈ H, y ∈ T) → HypsIn H C → Proof σ C (x :: H) .bot → False) :
    Cons C (insert x T) := fun H hH hin => ⟨fun p => by
  classical
  refine h (H.filter (· ≠ x)) (fun y hy => ?_) (fun y hy => hin y (List.mem_of_mem_filter hy))
    (p.addHyps fun y hy => ?_)
  · have hne : y ≠ x := by simpa using (List.mem_filter.mp hy).2
    exact (Set.mem_insert_iff.mp (hH y (List.mem_of_mem_filter hy))).resolve_left hne
  · by_cases e : y = x
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy, by simpa using e⟩)⟩

/-- An inconsistent extension gives a contradiction from the hypothesis and finitely many others. -/
theorem Cons.not_insert {C : Ctx} {T : Set (Hyp σ)} {x : Hyp σ} (hx : x.1.In C)
    (hT : ∀ y ∈ T, y.1.In C) (h : ¬ Cons C (insert x T)) :
    ∃ H : List (Hyp σ), (∀ y ∈ H, y ∈ T) ∧ HypsIn H C ∧ Nonempty (Proof σ C (x :: H) .bot) := by
  by_contra hn
  exact h (Cons.of_insert hx fun H hH hin p => hn ⟨H, hH, hin, ⟨p⟩⟩)

/-! ## Stages -/

/-- ⭐**A stage** over the judgment context `Γ₀`: a context of a larger tree with the same binder
    depth, and a consistent set of hypotheses in it. -/
structure Stage (Γ₀ : Ctx) (σ : Signature) where
  C : Ctx
  sd : C.sd = Γ₀.sd
  le : Γ₀.tree.Le C.tree
  T : Set (Hyp σ)
  sub : ∀ x ∈ T, x.1.In C
  cons : Cons C T

namespace Stage

variable {Γ₀ : Ctx} (s : Stage Γ₀ σ)

/-- ⭐**A later stage**: a larger tree, more hypotheses. -/
structure Ext (s s' : Stage Γ₀ σ) : Prop where
  tree : s.C.tree.Le s'.C.tree
  T : s.T ⊆ s'.T

theorem Ext.refl : s.Ext s := ⟨.refl _, fun _ h => h⟩

theorem Ext.trans {s s' s'' : Stage Γ₀ σ} (h : s.Ext s') (h' : s'.Ext s'') : s.Ext s'' :=
  ⟨h.tree.trans h'.tree, fun _ hx => h'.T (h.T hx)⟩

/-- The stage's contexts lie in a later stage's. -/
theorem Ext.in {s s' : Stage Γ₀ σ} (h : s.Ext s') : s.C.In s'.C := ⟨h.tree, s.sd.trans s'.sd.symm⟩

theorem sub_in {s : Stage Γ₀ σ} {C' : Ctx} (h : s.C.In C') : ∀ x ∈ s.T, x.1.In C' :=
  fun x hx => (s.sub x hx).trans h

/-- A contradiction at a context of the stage's tree is one at the stage. -/
theorem absurd {D : Ctx} (hD : D.tree = s.C.tree) {H : List (Hyp σ)} (hH : ∀ y ∈ H, y ∈ s.T)
    (p : Proof σ D H .bot) : False :=
  (s.cons H hH fun y hy => s.sub y (hH y hy)).false (.bot_elim hD .bot p)

/-- A hypothesis that keeps consistency. -/
def add (x : Hyp σ) (hx : x.1.In s.C) (h : Cons s.C (insert x s.T)) : Stage Γ₀ σ where
  C := s.C
  sd := s.sd
  le := s.le
  T := insert x s.T
  sub y hy := (Set.mem_insert_iff.mp hy).elim (fun e => e ▸ hx) (s.sub y)
  cons := h

theorem ext_add (x : Hyp σ) (hx : x.1.In s.C) (h : Cons s.C (insert x s.T)) :
    s.Ext (s.add x hx h) := ⟨.refl _, fun _ h => Set.mem_insert_of_mem _ h⟩

/-! ## Witnesses -/

variable {D : Ctx} (hD : D.tree = s.C.tree) (hsd : D.sd = s.C.sd)
include hD hsd

theorem in_of {C' : Ctx} (hC : D.In C') : s.C.In C' := ⟨hD ▸ hC.tree, hsd.symm.trans hC.sd⟩

/-- ⭐**`∃`'s witness**: a fresh root, by `∃`-elimination. -/
def exWit {i : ℕ} {hi : i ≤ D.past.length} {T : VarType} {ψ : WFF σ (D.bindAt i T)}
    (hm : ⟨D, .exAt i hi T ψ⟩ ∈ s.T) : Stage Γ₀ σ where
  C := D.addEntryAt i (.decl T)
  sd := (D.sd_addEntryAt i _).trans (hsd.trans s.sd)
  le := s.le.trans (hD ▸ (D.le_addEntryAt i _).view.tree)
  T := insert ⟨D.addEntryAt i (.decl T), ψ.instFreshAt⟩ s.T
  sub y hy := (Set.mem_insert_iff.mp hy).elim (fun e => e ▸ .refl _)
    fun hy => (s.sub y hy).trans (s.in_of hD hsd (D.le_addEntryAt i _).inc.in)
  cons := Cons.of_insert (.refl _) fun H hH _ p => s.absurd hD (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hm
      · exact hH y hy)
    (.ex_elimAt (Proof.hyp List.mem_cons_self) (p.addHyps fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))

theorem ext_exWit {i : ℕ} {hi : i ≤ D.past.length} {T : VarType} {ψ : WFF σ (D.bindAt i T)}
    (hm : ⟨D, .exAt i hi T ψ⟩ ∈ s.T) : s.Ext (s.exWit hD hsd hm) :=
  ⟨hD ▸ (D.le_addEntryAt i _).view.tree, fun _ h => Set.mem_insert_of_mem _ h⟩

/-- ⭐**`◇⁰`'s witness opened**, by `◇⁰`-elimination. -/
def optWit {y : VarSymb} {hy : ∃ X, D.Wit y X} {ψ : WFF σ (D.openW y hy)}
    (hm : ⟨D, .optx y hy ψ⟩ ∈ s.T) : Stage Γ₀ σ where
  C := D.openW y hy
  sd := (D.sd_openW y hy).trans (hsd.trans s.sd)
  le := s.le.trans (hD ▸ (D.le_openW y hy).view.tree)
  T := insert ⟨D.openW y hy, ψ⟩ s.T
  sub z hz := (Set.mem_insert_iff.mp hz).elim (fun e => e ▸ .refl _)
    fun hz => (s.sub z hz).trans (s.in_of hD hsd (D.le_openW y hy).inc.in)
  cons := Cons.of_insert (.refl _) fun H hH _ p => s.absurd hD (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hm
      · exact hH z hz)
    (.optx_elim (Proof.hyp List.mem_cons_self) (p.addHyps fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))

theorem ext_optWit {y : VarSymb} {hy : ∃ X, D.Wit y X} {ψ : WFF σ (D.openW y hy)}
    (hm : ⟨D, .optx y hy ψ⟩ ∈ s.T) : s.Ext (s.optWit hD hsd hm) :=
  ⟨hD ▸ (D.le_openW y hy).view.tree, fun _ h => Set.mem_insert_of_mem _ h⟩

/-- ⭐**`¬□ψ`'s witness**: a fresh branch with `¬ψ`, by `□`-introduction. -/
def boxWit {ψ : WFF σ D.push} (hm : ⟨D, (WFF.box ψ).neg⟩ ∈ s.T) : Stage Γ₀ σ where
  C := D.push
  sd := hsd.trans s.sd
  le := s.le.trans (hD ▸ D.toView.tree_push false)
  T := insert ⟨D.push, ψ.neg⟩ s.T
  sub z hz := (Set.mem_insert_iff.mp hz).elim (fun e => e ▸ .refl _)
    fun hz => (s.sub z hz).trans (s.in_of hD hsd ⟨D.toView.tree_push false, rfl⟩)
  cons := Cons.of_insert (.refl _) fun H hH _ p => s.absurd hD (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hm
      · exact hH z hz)
    (.imp_elim (Proof.hyp List.mem_cons_self) (.box_intro (Proof.lift (Proof.raa p))))

theorem ext_boxWit {ψ : WFF σ D.push} (hm : ⟨D, (WFF.box ψ).neg⟩ ∈ s.T) :
    s.Ext (s.boxWit hD hsd hm) :=
  ⟨hD ▸ D.toView.tree_push false, fun _ h => Set.mem_insert_of_mem _ h⟩

omit hD hsd

/-- ⭐**D: a fresh branch** at any position. -/
def serial (hD : ModalSys.D = true) {p : Pos} (hp : s.C.tree.Has p) : Stage Γ₀ σ where
  C := s.C.grow p hp
  sd := s.sd
  le := s.le.trans (s.C.inc_grow p hp).view.tree
  T := s.T
  sub z hz := (s.sub z hz).trans (s.C.inc_grow p hp).in
  cons H hH _ := ⟨fun p' => (s.cons H hH fun y hy => s.sub y (hH y hy)).false (.D_open hD hp p')⟩

theorem ext_serial (hD : ModalSys.D = true) {p : Pos} (hp : s.C.tree.Has p) :
    s.Ext (s.serial hD hp) := ⟨(s.C.inc_grow p hp).view.tree, fun _ h => h⟩

/-- ⭐**A strong law's fresh object**, by `cover`. -/
def coverStep {p q : Pos} (hp : s.C.tree.Has p) {T U : VarType}
    (c : Cover s.C.tree p q T U) (hq : s.C.tree.Has q)
    (n : Term σ (s.C.toView.at q hq) U) : Stage Γ₀ σ :=
  have hle := ((s.C.lone p hp).le_addEntry (.decl T)).view.tree
  { C := (s.C.lone p hp).addEntry (.decl T)
    sd := ((s.C.lone p hp).sd_addEntry _).trans s.sd
    le := s.le.trans hle
    T := insert (Cover.fact (Γ := s.C.lone p hp) c hq n) s.T
    sub := fun z hz => (Set.mem_insert_iff.mp hz).elim
      (fun e => e ▸ ⟨.refl _, rfl⟩) fun hz =>
        (s.sub z hz).trans ⟨hle, ((s.C.lone p hp).sd_addEntry _).symm⟩
    cons := Cons.of_insert ⟨.refl _, rfl⟩ fun H hH _ p' => s.absurd (D := s.C.lone p hp) rfl hH
      (.cover (Γ := s.C.lone p hp) c hq n p') }

theorem ext_coverStep {p q : Pos} (hp : s.C.tree.Has p) {T U : VarType}
    (c : Cover s.C.tree p q T U) (hq : s.C.tree.Has q) (n : Term σ (s.C.toView.at q hq) U) :
    s.Ext (s.coverStep hp c hq n) :=
  ⟨((s.C.lone p hp).le_addEntry (.decl T)).view.tree, fun _ h => Set.mem_insert_of_mem _ h⟩

end Stage

end V13
