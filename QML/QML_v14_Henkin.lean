import QML.QML_v14_Limit

/-!
# QML v14 — the Henkin construction: one tree, completed all at once

As V13's.  A **stage** is a context (its tree, the stage's language) and a consistent set of
hypotheses in it.  Each step serves a request: a formula at a context of the stage is **decided**,
added, read in the stage's tree, if that stays consistent, else its negation.  An added `∃` gets a
fresh root at its focus (`exWit`), an added `◇⁰_y` opens `y` (`opnWit`), and an added `¬ν_m ψ` a
fresh branch of `m` with `¬ψ` (`nuWit`).  Each is consistent by the rule it inverts: `∃`- and
`◇⁰`-elimination, and `ν`-introduction.  `goto` needs no witness: its body is at a context of the
same tree.  K only: D's successors and the strong laws come with step 5.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Consistency at a stage -/

/-- ⭐**No contradiction from the set**, in the tree of `C`. -/
def Cons (C : Ctx) (T : Set (Hyp σ)) : Prop :=
  ∀ H : List (Hyp σ), (∀ x ∈ H, x ∈ T) → ∀ hin : HypsIn H C, IsEmpty (Proof.Img σ C H .bot hin)

/-- One more hypothesis keeps consistency, when it gives no contradiction with the rest. -/
theorem Cons.of_insert {C : Ctx} {T : Set (Hyp σ)} {x : Hyp σ} (hx : x.1.In C)
    (h : ∀ H : List (Hyp σ), (∀ y ∈ H, y ∈ T) → ∀ hin : HypsIn H C,
      Proof.Img σ C (x :: H) .bot (hin.cons hx) → False) :
    Cons C (insert x T) := fun H hH hin => ⟨fun p => by
  classical
  refine h (H.filter (· ≠ x)) (fun y hy => ?_) (fun y hy => hin y (List.mem_of_mem_filter hy))
    (p.addHyps (fun y hy => ?_) _)
  · have hne : y ≠ x := by simpa using (List.mem_filter.mp hy).2
    exact (Set.mem_insert_iff.mp (hH y (List.mem_of_mem_filter hy))).resolve_left hne
  · by_cases e : y = x
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hy, by simpa using e⟩)⟩

/-- An inconsistent extension gives a contradiction from the hypothesis and finitely many others. -/
theorem Cons.not_insert {C : Ctx} {T : Set (Hyp σ)} {x : Hyp σ} (hx : x.1.In C)
    (h : ¬ Cons C (insert x T)) :
    ∃ H : List (Hyp σ), (∀ y ∈ H, y ∈ T) ∧ ∃ hin : HypsIn H C,
      Nonempty (Proof.Img σ C (x :: H) .bot (hin.cons hx)) := by
  by_contra hn
  exact h (Cons.of_insert hx fun H hH hin p => hn ⟨H, hH, hin, ⟨p⟩⟩)

/-! ## Stages -/

/-- ⭐**A stage** over the judgment context `Γ₀`: a context of a larger tree with the same next
    bound name, and a consistent set of hypotheses in it. -/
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

/-- A contradiction at a context of the stage's tree is one at the stage. -/
theorem absurd {D : Ctx} (hD : D.tree = s.C.tree) {H : List (Hyp σ)} (hH : ∀ y ∈ H, y ∈ s.T)
    {hin : HypsIn H D} (p : Proof.Img σ D H .bot hin) : False :=
  (s.cons H hH _).false (Pf.bot_elim _ .bot
    (Pf.cast (Hyps.img_up H hin (Ctx.In.of_tree hD.symm)) rfl (Pf.up (Ctx.In.of_tree hD.symm) p)))

/-- The stage's hypotheses lie in a context of its tree. -/
theorem hin_of {D : Ctx} (hD : D.tree = s.C.tree) {H : List (Hyp σ)} (hH : ∀ y ∈ H, y ∈ s.T) :
    HypsIn H D :=
  fun y hy => (s.sub y (hH y hy)).trans (Ctx.In.of_tree hD)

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

variable {D : Ctx} (hD : D.tree = s.C.tree)
include hD

theorem in_of {C' : Ctx} (hC : D.In C') : s.C.In C' :=
  ⟨hD ▸ hC.tree, (congrArg Tree.nextSlot hD).symm.trans hC.sd⟩

/-- A stage's hypotheses lie in a context grown from one of its tree. -/
theorem sub_grow {C' : Ctx} (h : D.Inc C') : ∀ y ∈ s.T, y.1.In C' :=
  fun y hy => (s.sub y hy).trans (s.in_of hD h.in)

/-- ⭐**`∃`'s witness**: a fresh root at the focus, by `∃`-elimination. -/
def exWit {T : Ty} {hT : D.toView.WfTy T} {ψ : WFF σ (D.bind T hT)}
    (hm : ⟨D, .ex T hT ψ⟩ ∈ s.T) : Stage Γ₀ σ where
  C := D.addEntry T hT
  sd := (D.inc_addEntry T hT).sd.symm.trans ((congrArg Tree.nextSlot hD).trans s.sd)
  le := s.le.trans (hD ▸ (D.inc_addEntry T hT).tree)
  T := insert ⟨D.addEntry T hT, ψ.instFresh⟩ s.T
  sub y hy := (Set.mem_insert_iff.mp hy).elim (fun e => e ▸ .refl _)
    (s.sub_grow hD (D.inc_addEntry T hT) y)
  cons := Cons.of_insert (.refl _) fun H hH _ p =>
    have hin : HypsIn (⟨D, .ex T hT ψ⟩ :: H) D := (s.hin_of hD hH).cons (.refl D)
    s.absurd hD (hin := hin) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hm
      · exact hH y hy)
    (.ex_elim (Proof.Img.hyp List.mem_cons_self hin) (p.addHyps fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy)))

theorem ext_exWit {T : Ty} {hT : D.toView.WfTy T} {ψ : WFF σ (D.bind T hT)}
    (hm : ⟨D, .ex T hT ψ⟩ ∈ s.T) : s.Ext (s.exWit hD hm) :=
  ⟨hD ▸ (D.inc_addEntry T hT).tree, fun _ h => Set.mem_insert_of_mem _ h⟩

/-- ⭐**`◇⁰`'s content opened**, by `◇⁰`-elimination. -/
def opnWit {y : Addr} {hy : ∃ X, D.tree.Wit y X} {ψ : WFF σ (D.openW y hy)}
    (hm : ⟨D, .opn y hy ψ⟩ ∈ s.T) : Stage Γ₀ σ where
  C := D.openW y hy
  sd := (D.inc_openW y hy).sd.symm.trans ((congrArg Tree.nextSlot hD).trans s.sd)
  le := s.le.trans (hD ▸ (D.inc_openW y hy).tree)
  T := insert ⟨D.openW y hy, ψ⟩ s.T
  sub z hz := (Set.mem_insert_iff.mp hz).elim (fun e => e ▸ .refl _)
    (s.sub_grow hD (D.inc_openW y hy) z)
  cons := Cons.of_insert (.refl _) fun H hH _ p =>
    have hin : HypsIn (⟨D, .opn y hy ψ⟩ :: H) D := (s.hin_of hD hH).cons (.refl D)
    s.absurd hD (hin := hin) (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hm
      · exact hH z hz)
    (.opn_elim (Proof.Img.hyp List.mem_cons_self hin) (p.addHyps fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))

theorem ext_opnWit {y : Addr} {hy : ∃ X, D.tree.Wit y X} {ψ : WFF σ (D.openW y hy)}
    (hm : ⟨D, .opn y hy ψ⟩ ∈ s.T) : s.Ext (s.opnWit hD hm) :=
  ⟨hD ▸ (D.inc_openW y hy).tree, fun _ h => Set.mem_insert_of_mem _ h⟩

/-- ⭐**`¬ν_m ψ`'s witness**: a fresh branch of `m` with `¬ψ`, by `ν`-introduction. -/
def nuWit {m : Pos} {hm : D.tree.Has m} {ψ : WFF σ (D.nu m hm)}
    (h : ⟨D, (WFF.nu m hm ψ).neg⟩ ∈ s.T) : Stage Γ₀ σ where
  C := D.nu m hm
  sd := (D.inc_nu m hm).sd.symm.trans ((congrArg Tree.nextSlot hD).trans s.sd)
  le := s.le.trans (hD ▸ (D.inc_nu m hm).tree)
  T := insert ⟨D.nu m hm, ψ.neg⟩ s.T
  sub z hz := (Set.mem_insert_iff.mp hz).elim (fun e => e ▸ .refl _)
    (s.sub_grow hD (D.inc_nu m hm) z)
  cons := Cons.of_insert (.refl _) fun H hH hin₀ p =>
    have hin : HypsIn (⟨D, (WFF.nu m hm ψ).neg⟩ :: H) D := (s.hin_of hD hH).cons (.refl D)
    s.absurd hD (hin := hin) (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact h
      · exact hH z hz)
    (.imp_elim (Proof.Img.hyp List.mem_cons_self hin)
      (.nu_intro (Proof.Img.lift (Proof.Img.raa (hin := hin₀) p))))

theorem ext_nuWit {m : Pos} {hm : D.tree.Has m} {ψ : WFF σ (D.nu m hm)}
    (h : ⟨D, (WFF.nu m hm ψ).neg⟩ ∈ s.T) : s.Ext (s.nuWit hD h) :=
  ⟨hD ▸ (D.inc_nu m hm).tree, fun _ h => Set.mem_insert_of_mem _ h⟩

end Stage

end V14
