import QML.QML_v13_Henkin

/-!
# QML v13 — the Henkin chain and its limit

Spec §5.17.  Requests (`Req`) are hypotheses to decide, positions to give a successor (D), and
strong laws to serve; there are countably many, so a surjection `e : ℕ → Req σ` serves each one at
infinitely many steps (`Stage.process`, `chain`).  The limit (`grow`, `Sinf`) is consistent and
complete, and has every witness: for `∃` (`henk_ex`), for `◇⁰` (`henk_optx`), for `¬□` (`henk_box`),
for D (`henk_serial`) and for the strong laws (`henk_cover`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Two strong laws of one kind are one. -/
theorem Cover.ext_kind {L : Tree} {p q : Pos} {T U : VarType} {c c' : Cover L p q T U}
    (h : c.kind = c'.kind) : c = c' := by
  cases c <;> cases c' <;> first | rfl | cases h

/-- Consistent either way: a formula of the stage's tree, or its negation. -/
theorem Cons.neg {C D : Ctx} (hD : D.tree = C.tree) (hsd : D.sd = C.sd) {T : Set (Hyp σ)}
    (hT : ∀ y ∈ T, y.1.In C) (hc : Cons C T) {φ : WFF σ D} (h : ¬ Cons C (insert ⟨D, φ⟩ T)) :
    Cons C (insert ⟨D, φ.neg⟩ T) := by
  obtain ⟨H₁, hH₁, hin₁, ⟨p₁⟩⟩ := Cons.not_insert ⟨hD ▸ .refl _, hsd⟩ hT h
  refine Cons.of_insert ⟨hD ▸ .refl _, hsd⟩ fun H₂ hH₂ hin₂ p₂ => ?_
  refine (hc (H₁ ++ H₂) (fun y hy => (List.mem_append.mp hy).elim (hH₁ y) (hH₂ y))
    (fun y hy => (List.mem_append.mp hy).elim (hin₁ y) (hin₂ y))).false (.bot_elim hD .bot ?_)
  exact .imp_elim (Proof.addHyps (.imp_intro (.bot_elim hD.symm .bot p₂))
      fun _ h => List.mem_append_right _ h)
    (Proof.addHyps (.imp_intro (.bot_elim hD.symm .bot p₁)) fun _ h => List.mem_append_left _ h)

/-! ## Requests -/

/-- ⭐**A request**: a hypothesis to decide, a position to give a successor, or a strong law of some
    kind from a position, for a term of some view. -/
abbrev Req (σ : Signature) : Type :=
  Hyp σ ⊕ Pos ⊕ (Pos × ℕ × VarType × Σ V : View, Σ U : VarType, Term σ V U)

instance : Nonempty (Req σ) := ⟨.inr (.inl [])⟩

namespace Stage

variable {Γ₀ : Ctx} (s : Stage Γ₀ σ)

/-- The witness an added formula asks for. -/
noncomputable def witPos {D : Ctx} (hD : D.tree = s.C.tree) (hsd : D.sd = s.C.sd) :
    (φ : WFF σ D) → ⟨D, φ⟩ ∈ s.T → Stage Γ₀ σ
  | .exAt _ _ _ _, hm => s.exWit hD hsd hm
  | .optx _ _ _, hm => s.optWit hD hsd hm
  | _, _ => s

/-- The witness an added negation asks for. -/
noncomputable def witNeg {D : Ctx} (hD : D.tree = s.C.tree) (hsd : D.sd = s.C.sd) :
    (φ : WFF σ D) → ⟨D, φ.neg⟩ ∈ s.T → Stage Γ₀ σ
  | .box _, hm => s.boxWit hD hsd hm
  | _, _ => s

theorem ext_witPos {D : Ctx} (hD : D.tree = s.C.tree) (hsd : D.sd = s.C.sd) :
    ∀ (φ : WFF σ D) (hm : ⟨D, φ⟩ ∈ s.T), s.Ext (s.witPos hD hsd φ hm)
  | .exAt _ _ _ _, hm => s.ext_exWit hD hsd hm
  | .optx _ _ _, hm => s.ext_optWit hD hsd hm
  | .atom _, _ => .refl _
  | .eq _ _, _ => .refl _
  | .top, _ => .refl _
  | .bot, _ => .refl _
  | .and _ _, _ => .refl _
  | .or _ _, _ => .refl _
  | .imp _ _, _ => .refl _
  | .allAt _ _ _ _, _ => .refl _
  | .box _, _ => .refl _
  | .up _ _, _ => .refl _

theorem ext_witNeg {D : Ctx} (hD : D.tree = s.C.tree) (hsd : D.sd = s.C.sd) :
    ∀ (φ : WFF σ D) (hm : ⟨D, φ.neg⟩ ∈ s.T), s.Ext (s.witNeg hD hsd φ hm)
  | .box _, hm => s.ext_boxWit hD hsd hm
  | .atom _, _ => .refl _
  | .eq _ _, _ => .refl _
  | .top, _ => .refl _
  | .bot, _ => .refl _
  | .and _ _, _ => .refl _
  | .or _ _, _ => .refl _
  | .imp _ _, _ => .refl _
  | .allAt _ _ _ _, _ => .refl _
  | .exAt _ _ _ _, _ => .refl _
  | .optx _ _ _, _ => .refl _
  | .up _ _, _ => .refl _

open Classical in
/-- ⭐**Decide a hypothesis**, read in the stage's tree, and add its witness. -/
noncomputable def decide (x : Hyp σ) (hx : x.1.In s.C) : Stage Γ₀ σ :=
  if h : Cons s.C (insert ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ s.T) then
    (s.add _ ⟨.refl _, rfl⟩ h).witPos (D := x.1.on s.C hx) rfl rfl (x.2.wk (Ctx.inc_on hx))
      (Set.mem_insert _ _)
  else
    (s.add _ ⟨.refl _, rfl⟩ (Cons.neg (C := s.C) (D := x.1.on s.C hx) (φ := x.2.wk (Ctx.inc_on hx))
        rfl rfl
      s.sub s.cons h)).witNeg (D := x.1.on s.C hx) rfl rfl (x.2.wk (Ctx.inc_on hx))
      (Set.mem_insert _ _)

theorem ext_decide (x : Hyp σ) (hx : x.1.In s.C) : s.Ext (s.decide x hx) := by
  unfold decide
  split_ifs with h
  · exact (s.ext_add _ _ h).trans (ext_witPos _ _ _ _ _)
  · exact (s.ext_add _ _ _).trans (ext_witNeg _ _ _ _ _)

open Classical in
/-- ⭐**Serve a request.** -/
noncomputable def process : Req σ → Stage Γ₀ σ
  | .inl x => if hx : x.1.In s.C then s.decide x hx else s
  | .inr (.inl p) => if h : ModalSys.D = true ∧ s.C.tree.Has p then s.serial h.1 h.2 else s
  | .inr (.inr ⟨p, k, T, V, U, n⟩) =>
      if h : s.C.tree.Has p ∧ s.C.tree.Has V.focus ∧ V.tree.Le s.C.tree ∧
          ∃ c : Cover s.C.tree p V.focus T U, c.kind = k then
        s.coverStep h.1 (Classical.choose h.2.2.2) h.2.1
          (Term.wk (V' := s.C.toView.at V.focus h.2.1) ⟨h.2.2.1, rfl⟩ n)
      else s

theorem ext_process : ∀ r : Req σ, s.Ext (s.process r)
  | .inl x => by
      simp only [process]
      split_ifs with h
      · exact s.ext_decide x h
      · exact .refl _
  | .inr (.inl p) => by
      simp only [process]
      split_ifs with h
      · exact s.ext_serial h.1 h.2
      · exact .refl _
  | .inr (.inr ⟨p, k, T, V, U, n⟩) => by
      simp only [process]
      split_ifs with h
      · exact s.ext_coverStep _ _ _ _
      · exact .refl _

end Stage

/-! ## The chain -/

variable {Γ₀ : Ctx}

/-- ⭐**The Henkin chain**: from a first stage, serving the requests in turn. -/
noncomputable def chain (s₀ : Stage Γ₀ σ) (e : ℕ → Req σ) : ℕ → Stage Γ₀ σ
  | 0 => s₀
  | k + 1 => (chain s₀ e k).process (e k.unpair.1)

variable (s₀ : Stage Γ₀ σ) (e : ℕ → Req σ)

theorem chain_ext (k : ℕ) : (chain s₀ e k).Ext (chain s₀ e (k + 1)) :=
  (chain s₀ e k).ext_process _

theorem chain_mono {k m : ℕ} (h : k ≤ m) : (chain s₀ e k).Ext (chain s₀ e m) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (chain_ext s₀ e _)

theorem chain_pair (i n : ℕ) :
    chain s₀ e (Nat.pair i n + 1) = (chain s₀ e (Nat.pair i n)).process (e i) := by
  simp only [chain, Nat.unpair_pair]

/-- ⭐**The limit tree.** -/
noncomputable def grow : Grow where
  C k := (chain s₀ e k).C
  step k := (chain_ext s₀ e k).in
  root := Γ₀.focus
  has := s₀.le.sk.has _ Γ₀.here

/-- ⭐**The limit set.** -/
def Sinf : Set (Hyp σ) := {x | ∃ k, x ∈ (chain s₀ e k).T}

theorem mem_Sinf {k : ℕ} {x : Hyp σ} (h : x ∈ (chain s₀ e k).T) : x ∈ Sinf s₀ e := ⟨k, h⟩

/-- A hypothesis of a stage holds in the limit. -/
theorem holds_of_mem {k : ℕ} {x : Hyp σ} (h : x ∈ (chain s₀ e k).T) :
    Holds (grow s₀ e) (Sinf s₀ e) x :=
  Holds.of_mem (mem_Sinf s₀ e h) ⟨k, ⟨((chain s₀ e k).sub x h).tree, ((chain s₀ e k).sub x h).sd⟩⟩

/-- A stage's context lies in the limit. -/
theorem lim_chain (k : ℕ) : (chain s₀ e k).C.Lim (grow s₀ e) := ⟨k, ⟨Tree.Le.refl _, rfl⟩⟩

/-- Finitely many members of the limit set lie in one stage. -/
theorem Sinf_list : ∀ H : List (Hyp σ), (∀ y ∈ H, y ∈ Sinf s₀ e) → ∀ n, ∃ k, n ≤ k ∧
    ∀ y ∈ H, y ∈ (chain s₀ e k).T
  | [], _, n => ⟨n, le_rfl, fun _ h => by cases h⟩
  | y :: H, h, n => by
      obtain ⟨k₁, hk₁⟩ := h y List.mem_cons_self
      obtain ⟨k, hk, hH⟩ := Sinf_list H (fun z hz => h z (List.mem_cons_of_mem _ hz)) (max n k₁)
      refine ⟨k, le_of_max_le_left hk, fun z hz => ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (chain_mono s₀ e (le_of_max_le_right hk)).T hk₁
      · exact hH z hz

/-- ⭐**The limit is consistent.** -/
theorem consistent : Consistent (grow s₀ e) (Sinf s₀ e) := by
  rintro Δ ⟨n, hx, H, hS, hin, ⟨p⟩⟩
  obtain ⟨k, hk, hH⟩ := Sinf_list s₀ e H hS n
  have hle := (chain_mono s₀ e hk).in
  have hx' : Δ.In (chain s₀ e k).C := hx.trans ⟨hle.tree, hle.sd⟩
  have hinc : (Δ.on ((grow s₀ e).ctx n) hx).Inc (Δ.on (chain s₀ e k).C hx') :=
    ⟨⟨hle.tree, rfl⟩, hle.sd, List.prefix_refl _⟩
  exact (chain s₀ e k).absurd (D := Δ.on (chain s₀ e k).C hx') rfl hH
    (Proof.wkTo hinc (fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩) p)

/-! ## Decisions -/

namespace Stage

variable {s : Stage Γ₀ σ} {x : Hyp σ} {hx : x.1.In s.C}

theorem mem_decide_pos (hc : Cons s.C (insert ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ s.T)) :
    ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ ∈ (s.decide x hx).T := by
  unfold decide
  rw [dif_pos hc]
  exact (ext_witPos _ _ _ _ _).T (Set.mem_insert _ _)

theorem mem_decide_neg (hc : ¬ Cons s.C (insert ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ s.T)) :
    ⟨x.1.on s.C hx, (x.2.wk (Ctx.inc_on hx)).neg⟩ ∈ (s.decide x hx).T := by
  unfold decide
  rw [dif_neg hc]
  exact (ext_witNeg _ _ _ _ _).T (Set.mem_insert _ _)

theorem process_hyp (x : Hyp σ) (hx : x.1.In s.C) : s.process (.inl x) = s.decide x hx := by
  simp only [process, dif_pos hx]

end Stage

variable (he : Function.Surjective e)
include he

/-- ⭐**Every request is served** after any stage. -/
theorem processed (r : Req σ) (n : ℕ) :
    ∃ k, n ≤ k ∧ chain s₀ e (k + 1) = (chain s₀ e k).process r := by
  obtain ⟨i, hi⟩ := he r
  exact ⟨Nat.pair i n, Nat.right_le_pair i n, by rw [chain_pair, hi]⟩

omit he in
theorem lim_on {k : ℕ} {Δ : Ctx} (hx : Δ.In (chain s₀ e k).C) :
    (Δ.on (chain s₀ e k).C hx).Lim (grow s₀ e) := ⟨k, ⟨Tree.Le.refl _, rfl⟩⟩

omit he in
/-- What holds in the limit can be added at any stage. -/
theorem pos_of_holds {k : ℕ} {x : Hyp σ} (hx : x.1.In (chain s₀ e k).C)
    (h : Holds (grow s₀ e) (Sinf s₀ e) x) :
    Cons (chain s₀ e k).C (insert ⟨x.1.on _ hx, x.2.wk (Ctx.inc_on hx)⟩ (chain s₀ e k).T) := by
  by_contra hc
  obtain ⟨H, hH, hin, ⟨p⟩⟩ := Cons.not_insert (C := (chain s₀ e k).C) (x := ⟨x.1.on _ hx, x.2.wk
      (Ctx.inc_on hx)⟩)
    ⟨Tree.Le.refl _, rfl⟩ (chain s₀ e k).sub hc
  have h₁ : Holds (grow s₀ e) (Sinf s₀ e) ⟨x.1.on _ hx, (x.2.wk (Ctx.inc_on hx)).neg⟩ :=
    Holds.cut (lim_on s₀ e hx) (fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩)
      (fun y hy => holds_of_mem s₀ e (hH y hy))
      (.imp_intro (.bot_elim (Γ := x.1.on _ hx) (Γ' := (chain s₀ e k).C) rfl .bot p))
  exact Holds.not_both (consistent s₀ e)
    ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mpr h) h₁

/-- A request to decide `x`, served after the stage `n`. -/
theorem decided {x : Hyp σ} {n : ℕ} (hn : x.1.In ((grow s₀ e).ctx n)) :
    ∃ k, ∃ hx : x.1.In (chain s₀ e k).C, chain s₀ e (k + 1) = (chain s₀ e k).decide x hx := by
  obtain ⟨k, hk, he'⟩ := processed s₀ e he (.inl x) n
  have hx : x.1.In (chain s₀ e k).C :=
    hn.trans ⟨(grow s₀ e).mono hk, ((grow s₀ e).ctx_in hk).sd⟩
  exact ⟨k, hx, he'.trans (Stage.process_hyp x hx)⟩

/-- ⭐**The limit is complete.** -/
theorem complete : Complete (grow s₀ e) (Sinf s₀ e) := by
  classical
  rintro Δ ⟨n, hn⟩ φ
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, φ⟩) hn
  by_cases hc : Cons (chain s₀ e k).C
      (insert ⟨Δ.on _ hx, φ.wk (Ctx.inc_on hx)⟩ (chain s₀ e k).T)
  · have hm := Stage.mem_decide_pos (s := chain s₀ e k) (x := ⟨Δ, φ⟩) (hx := hx) hc
    rw [← hk] at hm
    exact Or.inl ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mp (holds_of_mem s₀ e hm))
  · have hm := Stage.mem_decide_neg (s := chain s₀ e k) (x := ⟨Δ, φ⟩) (hx := hx) hc
    rw [← hk] at hm
    exact Or.inr ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mp (holds_of_mem s₀ e hm))

/-- ⭐**`∃` has a witness**: a fresh root of a stage. -/
theorem henk_ex {Δ : Ctx} {i : ℕ} {hi : i ≤ Δ.past.length} {T : VarType}
    {ψ : WFF σ (Δ.bindAt i T)} (h : Holds (grow s₀ e) (Sinf s₀ e) ⟨Δ, .exAt i hi T ψ⟩) :
    ∃ k, ∃ hx : Δ.In (chain s₀ e k).C, Holds (grow s₀ e) (Sinf s₀ e)
      ⟨(Δ.on _ hx).addEntryAt i (.decl T),
        (ψ.move ((Ctx.inc_on hx).moves.bindAt hi T)).instFreshAt⟩ := by
  obtain ⟨n, hn, -⟩ := id h
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, .exAt i hi T ψ⟩) hn
  have hc := pos_of_holds s₀ e hx h
  refine ⟨k, hx, holds_of_mem s₀ e (k := k + 1) ?_⟩
  rw [hk]
  unfold Stage.decide
  rw [dif_pos hc]
  exact Set.mem_insert _ _

/-- ⭐**`◇⁰` opens its witness.** -/
theorem henk_optx {Δ : Ctx} {y : VarSymb} {hy : ∃ X, Δ.Wit y X} {ψ : WFF σ (Δ.openW y hy)}
    (h : Holds (grow s₀ e) (Sinf s₀ e) ⟨Δ, .optx y hy ψ⟩) :
    ∃ k, ∃ hx : Δ.In (chain s₀ e k).C, ∃ hy' : ∃ X, (Δ.on _ hx).Wit (y.move fun p => p) X,
      Holds (grow s₀ e) (Sinf s₀ e)
        ⟨(Δ.on _ hx).openW _ hy', ψ.move ((Ctx.inc_on hx).moves.openW y hy hy')⟩ := by
  obtain ⟨n, hn, -⟩ := id h
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, .optx y hy ψ⟩) hn
  have hc := pos_of_holds s₀ e hx h
  refine ⟨k, hx, hy.imp fun _ => (Ctx.inc_on hx).moves.view.wit, holds_of_mem s₀ e (k := k + 1) ?_⟩
  rw [hk]
  unfold Stage.decide
  rw [dif_pos hc]
  exact Set.mem_insert _ _

/-- ⭐**`¬□` has a fresh branch.** -/
theorem henk_box {Δ : Ctx} {ψ : WFF σ Δ.push}
    (h : Holds (grow s₀ e) (Sinf s₀ e) ⟨Δ, (WFF.box ψ).neg⟩) :
    ∃ k, ∃ hx : Δ.In (chain s₀ e k).C, Holds (grow s₀ e) (Sinf s₀ e)
      ⟨(Δ.on _ hx).push, (ψ.move ((Ctx.inc_on hx).moves.push)).neg⟩ := by
  obtain ⟨n, hn, -⟩ := id h
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, .box ψ⟩) hn
  have hc : ¬ Cons (chain s₀ e k).C
      (insert ⟨Δ.on _ hx, (WFF.box ψ).wk (Ctx.inc_on hx)⟩ (chain s₀ e k).T) := fun hc => by
    have hm := Stage.mem_decide_pos (s := chain s₀ e k) (x := ⟨Δ, .box ψ⟩) (hx := hx) hc
    rw [← hk] at hm
    exact Holds.not_both (consistent s₀ e)
      ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mp (holds_of_mem s₀ e hm)) h
  refine ⟨k, hx, holds_of_mem s₀ e (k := k + 1) ?_⟩
  rw [hk]
  unfold Stage.decide
  rw [dif_neg hc]
  exact Set.mem_insert _ _

/-- ⭐**D: every position has a successor.** -/
theorem henk_serial (hD : ModalSys.D = true) {n : ℕ} {p : Pos} (hp : ((grow s₀ e).L n).Has p) :
    ∃ k q, ((grow s₀ e).L k).Arrow p q := by
  obtain ⟨k, hk, he'⟩ := processed s₀ e he (.inr (.inl p)) n
  have hp' : (chain s₀ e k).C.tree.Has p := ((grow s₀ e).mono hk).sk.has _ hp
  refine ⟨k + 1, (chain s₀ e k).C.bd :: p, ?_⟩
  change (chain s₀ e (k + 1)).C.tree.Arrow p _
  rw [he']
  simp only [Stage.process, dif_pos (show ModalSys.D = true ∧ (chain s₀ e k).C.tree.Has p
    from ⟨hD, hp'⟩)]
  exact .up ((Tree.le_add ((chain s₀ e k).C.not_has_bd p) false).sk.has _ hp') ⟨_, if_pos rfl⟩

omit he in
theorem Cover.kind_mono {L L' : Tree} (h : L.Le L') {p q : Pos} {T U : VarType}
    (c : Cover L p q T U) : (c.mono h).kind = c.kind := by
  cases c <;> rfl

/-- ⭐**The strong laws have their fresh objects.** -/
theorem henk_cover {n : ℕ} {p q : Pos} {T U : VarType} (c : Cover ((grow s₀ e).L n) p q T U)
    (hp : ((grow s₀ e).L n).Has p) (hq : ((grow s₀ e).L n).Has q)
    (t : Term σ (((grow s₀ e).C n).toView.at q hq) U) :
    ∃ k, ∃ hk : n ≤ k, ∃ hp' : (chain s₀ e k).C.tree.Has p, ∃ hq' : (chain s₀ e k).C.tree.Has q,
      Holds (grow s₀ e) (Sinf s₀ e) (Cover.fact (Γ := (chain s₀ e k).C.lone p hp')
        (c.mono ((grow s₀ e).mono hk)) hq'
        (Term.wk (V := ((grow s₀ e).C n).toView.at q hq)
          (V' := (chain s₀ e k).C.toView.at q hq') ⟨(grow s₀ e).mono hk, rfl⟩ t)) := by
  obtain ⟨k, hk, he'⟩ := processed s₀ e he
    (.inr (.inr ⟨p, c.kind, T, ((grow s₀ e).C n).toView.at q hq, U, t⟩)) n
  have hle := (grow s₀ e).mono hk
  have hp' : (chain s₀ e k).C.tree.Has p := hle.sk.has _ hp
  have hq' : (chain s₀ e k).C.tree.Has q := hle.sk.has _ hq
  have hcond : (chain s₀ e k).C.tree.Has p ∧ (chain s₀ e k).C.tree.Has q ∧
      ((grow s₀ e).C n).tree.Le (chain s₀ e k).C.tree ∧
      ∃ c' : Cover (chain s₀ e k).C.tree p q T U, c'.kind = c.kind :=
    ⟨hp', hq', hle, c.mono hle, Cover.kind_mono hle c⟩
  refine ⟨k, hk, hp', hq', holds_of_mem s₀ e (k := k + 1) ?_⟩
  rw [he']
  simp only [Stage.process]
  split_ifs with h'
  · have e₁ : Classical.choose h'.2.2.2 = c.mono hle :=
      Cover.ext_kind ((Classical.choose_spec h'.2.2.2).trans (Cover.kind_mono hle c).symm)
    simp only [Stage.coverStep]
    rw [e₁]
    exact Set.mem_insert _ _
  · exact absurd hcond h'

end V13
