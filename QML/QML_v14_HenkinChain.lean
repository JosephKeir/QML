import QML.QML_v14_HenkinIso

/-!
# QML v14 — the Henkin chain and its limit

As V13's.  Requests (`Req`) are hypotheses to decide; there are countably many, so a surjection
`e : ℕ → Req σ` serves each one at infinitely many steps (`Stage.process`, `chain`).  The limit
(`grow`, `Sinf`) is consistent and complete, has a new isolated position after every stage
(`fresh_pos`, for the canonical model), and has every witness: for `∃` (`henk_ex`), for `◇⁰`
(`henk_opn`), for `¬ν` (`henk_nu`).  The witnesses are stated for the formula as read in a stage's
tree (an equation with its weakening), so that no move of a type needs computing here.  K only: D's
successors and the strong laws join the requests with step 5.
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-- Consistent either way: a formula of the stage's tree, or its negation. -/
theorem Cons.neg {C D : Ctx} (hD : D.tree = C.tree) {T : Set (Hyp σ)} (hc : Cons C T)
    {φ : WFF σ D} (h : ¬ Cons C (insert ⟨D, φ⟩ T)) : Cons C (insert ⟨D, φ.neg⟩ T) := by
  have hin : D.In C := ⟨hD ▸ .refl _, congrArg Tree.nextSlot hD⟩
  obtain ⟨H₁, hH₁, hin₁, ⟨p₁⟩⟩ := Cons.not_insert hin h
  refine Cons.of_insert hin fun H₂ hH₂ hin₂ p₂ => ?_
  refine (hc (H₁ ++ H₂) (fun y hy => (List.mem_append.mp hy).elim (hH₁ y) (hH₂ y))
    (fun y hy => (List.mem_append.mp hy).elim (hin₁ y) (hin₂ y))).false (.bot_elim hD .bot ?_)
  exact .imp_elim (Proof.Raw.addHyps (.imp_intro (.bot_elim hD.symm .bot p₂))
      fun _ h => List.mem_append_right _ h)
    (Proof.Raw.addHyps (.imp_intro (.bot_elim hD.symm .bot p₁)) fun _ h => List.mem_append_left _ h)

/-! ## Requests -/

/-- ⭐**A request**: a hypothesis to decide. -/
abbrev Req (σ : Signature) : Type := Hyp σ

namespace Stage

variable {Γ₀ : Ctx} (s : Stage Γ₀ σ)

/-- The witness an added formula asks for. -/
def witPos {D : Ctx} (hD : D.tree = s.C.tree) : (φ : WFF σ D) → ⟨D, φ⟩ ∈ s.T → Stage Γ₀ σ
  | .ex _ _ _, hm => s.exWit hD hm
  | .opn _ _ _, hm => s.opnWit hD hm
  | _, _ => s

/-- The witness an added negation asks for. -/
def witNeg {D : Ctx} (hD : D.tree = s.C.tree) : (φ : WFF σ D) → ⟨D, φ.neg⟩ ∈ s.T → Stage Γ₀ σ
  | .nu _ _ _, hm => s.nuWit hD hm
  | _, _ => s

theorem ext_witPos {D : Ctx} (hD : D.tree = s.C.tree) :
    ∀ (φ : WFF σ D) (hm : ⟨D, φ⟩ ∈ s.T), s.Ext (s.witPos hD φ hm)
  | .ex _ _ _, hm => s.ext_exWit hD hm
  | .opn _ _ _, hm => s.ext_opnWit hD hm
  | .atom _, _ => .refl _
  | .eq _ _, _ => .refl _
  | .top, _ => .refl _
  | .bot, _ => .refl _
  | .and _ _, _ => .refl _
  | .or _ _, _ => .refl _
  | .imp _ _, _ => .refl _
  | .all _ _ _, _ => .refl _
  | .nu _ _ _, _ => .refl _
  | .goto _ _ _, _ => .refl _

theorem ext_witNeg {D : Ctx} (hD : D.tree = s.C.tree) :
    ∀ (φ : WFF σ D) (hm : ⟨D, φ.neg⟩ ∈ s.T), s.Ext (s.witNeg hD φ hm)
  | .nu _ _ _, hm => s.ext_nuWit hD hm
  | .atom _, _ => .refl _
  | .eq _ _, _ => .refl _
  | .top, _ => .refl _
  | .bot, _ => .refl _
  | .and _ _, _ => .refl _
  | .or _ _, _ => .refl _
  | .imp _ _, _ => .refl _
  | .all _ _ _, _ => .refl _
  | .ex _ _ _, _ => .refl _
  | .goto _ _ _, _ => .refl _
  | .opn _ _ _, _ => .refl _

/-- `∃`'s witness is added. -/
theorem mem_witPos_ex {D : Ctx} (hD : D.tree = s.C.tree) {T : Ty} {hT : D.toView.WfTy T}
    {ψ : WFF σ (D.bind T hT)} :
    ∀ (φ : WFF σ D) (hm : ⟨D, φ⟩ ∈ s.T), φ = .ex T hT ψ →
      ⟨D.addEntry T hT, ψ.instFresh⟩ ∈ (s.witPos hD φ hm).T := by
  rintro _ hm rfl
  exact Set.mem_insert _ _

/-- `◇⁰`'s content is opened. -/
theorem mem_witPos_opn {D : Ctx} (hD : D.tree = s.C.tree) {y : Addr}
    {hy : ∃ X, D.tree.Wit y X} {ψ : WFF σ (D.openW y hy)} :
    ∀ (φ : WFF σ D) (hm : ⟨D, φ⟩ ∈ s.T), φ = .opn y hy ψ →
      ⟨D.openW y hy, ψ⟩ ∈ (s.witPos hD φ hm).T := by
  rintro _ hm rfl
  exact Set.mem_insert _ _

/-- `¬ν`'s witness is added. -/
theorem mem_witNeg_nu {D : Ctx} (hD : D.tree = s.C.tree) {m : Pos} {hm : D.tree.Has m}
    {ψ : WFF σ (D.nu m hm)} :
    ∀ (φ : WFF σ D) (h : ⟨D, φ.neg⟩ ∈ s.T), φ = .nu m hm ψ →
      ⟨D.nu m hm, ψ.neg⟩ ∈ (s.witNeg hD φ h).T := by
  rintro _ h rfl
  exact Set.mem_insert _ _

open Classical in
/-- ⭐**Decide a hypothesis**, read in the stage's tree, and add its witness. -/
noncomputable def decide (x : Hyp σ) (hx : x.1.In s.C) : Stage Γ₀ σ :=
  if h : Cons s.C (insert ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ s.T) then
    (s.add _ ⟨.refl _, rfl⟩ h).witPos (D := x.1.on s.C hx) rfl (x.2.wk (Ctx.inc_on hx))
      (Set.mem_insert _ _)
  else
    (s.add _ ⟨.refl _, rfl⟩ (Cons.neg (C := s.C) (D := x.1.on s.C hx)
        (φ := x.2.wk (Ctx.inc_on hx)) rfl s.cons h)).witNeg (D := x.1.on s.C hx) rfl
      (x.2.wk (Ctx.inc_on hx)) (Set.mem_insert _ _)

theorem ext_decide (x : Hyp σ) (hx : x.1.In s.C) : s.Ext (s.decide x hx) := by
  unfold decide
  split_ifs with h
  · exact (s.ext_add _ _ h).trans (ext_witPos _ _ _ _)
  · exact (s.ext_add _ _ _).trans (ext_witNeg _ _ _ _)

open Classical in
/-- ⭐**Serve a request.** -/
noncomputable def process (x : Req σ) : Stage Γ₀ σ :=
  if hx : x.1.In s.C then s.decide x hx else s

theorem ext_process (x : Req σ) : s.Ext (s.process x) := by
  unfold process
  split_ifs with h
  · exact s.ext_decide x h
  · exact .refl _

end Stage

/-! ## The chain -/

variable {Γ₀ : Ctx}

/-- ⭐**The Henkin chain**: from a first stage, serving the requests in turn, with an isolated
    position added at each step. -/
noncomputable def chain (s₀ : Stage Γ₀ σ) (e : ℕ → Req σ) : ℕ → Stage Γ₀ σ
  | 0 => s₀
  | k + 1 => ((chain s₀ e k).process (e k.unpair.1)).iso

variable (s₀ : Stage Γ₀ σ) (e : ℕ → Req σ)

theorem chain_ext (k : ℕ) : (chain s₀ e k).Ext (chain s₀ e (k + 1)) :=
  ((chain s₀ e k).ext_process _).trans (Stage.ext_iso _)

theorem chain_mono {k m : ℕ} (h : k ≤ m) : (chain s₀ e k).Ext (chain s₀ e m) := by
  induction h with
  | refl => exact .refl _
  | step _ ih => exact ih.trans (chain_ext s₀ e _)

theorem chain_pair (i n : ℕ) :
    chain s₀ e (Nat.pair i n + 1) = ((chain s₀ e (Nat.pair i n)).process (e i)).iso := by
  simp only [chain, Nat.unpair_pair]

/-- What a step's stage has, the next stage of the chain has. -/
theorem mem_of_iso {s : Stage Γ₀ σ} {k : ℕ} (hk : chain s₀ e (k + 1) = s.iso) {x : Hyp σ}
    (h : x ∈ s.T) : x ∈ (chain s₀ e (k + 1)).T := by
  rw [hk]; exact h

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
  Holds.of_mem (mem_Sinf s₀ e h) ⟨k, (chain s₀ e k).sub x h⟩

/-- ⭐**A new position after every stage**: the isolated one added at the next step. -/
theorem fresh_pos (k : ℕ) :
    ∃ p, (chain s₀ e (k + 1)).C.tree.Has p ∧ ¬ (chain s₀ e k).C.tree.Has p :=
  let s := (chain s₀ e k).process (e k.unpair.1)
  ⟨s.C.toView.isoPos, s.iso_new.1, fun h =>
    s.iso_new.2 (((chain s₀ e k).ext_process _).tree.sk.has _ h)⟩

/-- A stage's context lies in the limit. -/
theorem lim_chain (k : ℕ) : (chain s₀ e k).C.Lim (grow s₀ e) := ⟨k, .refl _⟩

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
  have hx' : Δ.In (chain s₀ e k).C := hx.trans hle
  exact (chain s₀ e k).absurd (D := Δ.on (chain s₀ e k).C hx') rfl hH
    (Proof.Raw.weakTo (Ctx.on_inc hx hle) (fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩) p)

/-! ## Decisions -/

namespace Stage

variable {s : Stage Γ₀ σ} {x : Hyp σ} {hx : x.1.In s.C}

theorem mem_decide_pos (hc : Cons s.C (insert ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ s.T)) :
    ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ ∈ (s.decide x hx).T := by
  unfold decide
  rw [dif_pos hc]
  exact (ext_witPos _ _ _ _).T (Set.mem_insert _ _)

theorem mem_decide_neg (hc : ¬ Cons s.C (insert ⟨x.1.on s.C hx, x.2.wk (Ctx.inc_on hx)⟩ s.T)) :
    ⟨x.1.on s.C hx, (x.2.wk (Ctx.inc_on hx)).neg⟩ ∈ (s.decide x hx).T := by
  unfold decide
  rw [dif_neg hc]
  exact (ext_witNeg _ _ _ _).T (Set.mem_insert _ _)

theorem process_hyp (x : Hyp σ) (hx : x.1.In s.C) : s.process x = s.decide x hx := by
  simp only [process, dif_pos hx]

end Stage

variable (he : Function.Surjective e)
include he

/-- ⭐**Every request is served** after any stage. -/
theorem processed (r : Req σ) (n : ℕ) :
    ∃ k, n ≤ k ∧ chain s₀ e (k + 1) = ((chain s₀ e k).process r).iso := by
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
  obtain ⟨H, hH, hin, ⟨p⟩⟩ := Cons.not_insert (C := (chain s₀ e k).C)
    (x := ⟨x.1.on _ hx, x.2.wk (Ctx.inc_on hx)⟩) ⟨Tree.Le.refl _, rfl⟩ hc
  have h₁ : Holds (grow s₀ e) (Sinf s₀ e) ⟨x.1.on _ hx, (x.2.wk (Ctx.inc_on hx)).neg⟩ :=
    Holds.cut (lim_on s₀ e hx) (fun y hy => ⟨(hin y hy).tree, (hin y hy).sd⟩)
      (fun y hy => holds_of_mem s₀ e (hH y hy))
      (.imp_intro (.bot_elim (Γ := x.1.on _ hx) (Γ' := (chain s₀ e k).C) rfl .bot p))
  exact Holds.not_both (consistent s₀ e)
    ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mpr h) h₁

/-- A request to decide `x`, served after the stage `n`. -/
theorem decided {x : Hyp σ} {n : ℕ} (hn : x.1.In ((grow s₀ e).C n)) :
    ∃ k, ∃ hx : x.1.In (chain s₀ e k).C,
      chain s₀ e (k + 1) = ((chain s₀ e k).decide x hx).iso := by
  obtain ⟨k, hk, he'⟩ := processed s₀ e he x n
  have hx : x.1.In (chain s₀ e k).C := hn.up hk
  exact ⟨k, hx, he'.trans (congrArg Stage.iso (Stage.process_hyp x hx))⟩

/-- ⭐**The limit is complete.** -/
theorem complete : Complete (grow s₀ e) (Sinf s₀ e) := by
  classical
  rintro Δ ⟨n, hn⟩ φ
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, φ⟩) hn
  by_cases hc : Cons (chain s₀ e k).C
      (insert ⟨Δ.on _ hx, φ.wk (Ctx.inc_on hx)⟩ (chain s₀ e k).T)
  · have hm := mem_of_iso s₀ e hk
      (Stage.mem_decide_pos (s := chain s₀ e k) (x := ⟨Δ, φ⟩) (hx := hx) hc)
    exact Or.inl ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mp (holds_of_mem s₀ e hm))
  · have hm := mem_of_iso s₀ e hk
      (Stage.mem_decide_neg (s := chain s₀ e k) (x := ⟨Δ, φ⟩) (hx := hx) hc)
    exact Or.inr ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mp (holds_of_mem s₀ e hm))

/-- ⭐**`∃` has a witness**: a fresh root of a stage, for the formula as read there. -/
theorem henk_ex {Δ : Ctx} {T : Ty} {hT : Δ.toView.WfTy T} {ψ : WFF σ (Δ.bind T hT)}
    (h : Holds (grow s₀ e) (Sinf s₀ e) ⟨Δ, .ex T hT ψ⟩) :
    ∃ k, ∃ hx : Δ.In (chain s₀ e k).C, ∀ (T' : Ty) (hT' : (Δ.on _ hx).toView.WfTy T')
      (ψ' : WFF σ ((Δ.on _ hx).bind T' hT')), (WFF.ex T hT ψ).wk (Ctx.inc_on hx) = .ex T' hT' ψ' →
      Holds (grow s₀ e) (Sinf s₀ e) ⟨(Δ.on _ hx).addEntry T' hT', ψ'.instFresh⟩ := by
  obtain ⟨n, hn, -⟩ := id h
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, .ex T hT ψ⟩) hn
  have hc := pos_of_holds s₀ e hx h
  refine ⟨k, hx, fun T' hT' ψ' eq => holds_of_mem s₀ e (k := k + 1) ?_⟩
  rw [hk]
  unfold Stage.decide
  rw [dif_pos hc]
  exact Stage.mem_witPos_ex (D := Δ.on _ hx) (T := T') (hT := hT') (ψ := ψ')
    ((chain s₀ e k).add _ _ _) rfl _ _ eq

/-- ⭐**`◇⁰` opens its content**, for the formula as read in a stage. -/
theorem henk_opn {Δ : Ctx} {y : Addr} {hy : ∃ X, Δ.tree.Wit y X} {ψ : WFF σ (Δ.openW y hy)}
    (h : Holds (grow s₀ e) (Sinf s₀ e) ⟨Δ, .opn y hy ψ⟩) :
    ∃ k, ∃ hx : Δ.In (chain s₀ e k).C, ∀ (y' : Addr) (hy' : ∃ X, (Δ.on _ hx).tree.Wit y' X)
      (ψ' : WFF σ ((Δ.on _ hx).openW y' hy')),
      (WFF.opn y hy ψ).wk (Ctx.inc_on hx) = .opn y' hy' ψ' →
      Holds (grow s₀ e) (Sinf s₀ e) ⟨(Δ.on _ hx).openW y' hy', ψ'⟩ := by
  obtain ⟨n, hn, -⟩ := id h
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, .opn y hy ψ⟩) hn
  have hc := pos_of_holds s₀ e hx h
  refine ⟨k, hx, fun y' hy' ψ' eq => holds_of_mem s₀ e (k := k + 1) ?_⟩
  rw [hk]
  unfold Stage.decide
  rw [dif_pos hc]
  exact Stage.mem_witPos_opn (D := Δ.on _ hx) (y := y') (hy := hy') (ψ := ψ')
    ((chain s₀ e k).add _ _ _) rfl _ _ eq

/-- ⭐**`¬ν_m` has a fresh branch of `m`**, for the formula as read in a stage. -/
theorem henk_nu {Δ : Ctx} {m : Pos} {hm : Δ.tree.Has m} {ψ : WFF σ (Δ.nu m hm)}
    (h : Holds (grow s₀ e) (Sinf s₀ e) ⟨Δ, (WFF.nu m hm ψ).neg⟩) :
    ∃ k, ∃ hx : Δ.In (chain s₀ e k).C, ∀ (m' : Pos) (hm' : (Δ.on _ hx).tree.Has m')
      (ψ' : WFF σ ((Δ.on _ hx).nu m' hm')), (WFF.nu m hm ψ).wk (Ctx.inc_on hx) = .nu m' hm' ψ' →
      Holds (grow s₀ e) (Sinf s₀ e) ⟨(Δ.on _ hx).nu m' hm', ψ'.neg⟩ := by
  obtain ⟨n, hn, -⟩ := id h
  obtain ⟨k, hx, hk⟩ := decided s₀ e he (x := ⟨Δ, .nu m hm ψ⟩) hn
  have hc : ¬ Cons (chain s₀ e k).C
      (insert ⟨Δ.on _ hx, (WFF.nu m hm ψ).wk (Ctx.inc_on hx)⟩ (chain s₀ e k).T) := fun hc => by
    have hm := mem_of_iso s₀ e hk
      (Stage.mem_decide_pos (s := chain s₀ e k) (x := ⟨Δ, .nu m hm ψ⟩) (hx := hx) hc)
    exact Holds.not_both (consistent s₀ e)
      ((Holds.wk_iff (Ctx.inc_on hx) (lim_on s₀ e hx)).mp (holds_of_mem s₀ e hm)) h
  refine ⟨k, hx, fun m' hm' ψ' eq => holds_of_mem s₀ e (k := k + 1) ?_⟩
  rw [hk]
  unfold Stage.decide
  rw [dif_neg hc]
  exact Stage.mem_witNeg_nu (D := Δ.on _ hx) (m := m') (hm := hm') (ψ := ψ')
    ((chain s₀ e k).add _ _ _) rfl _ _ eq

end V14
