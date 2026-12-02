import QML.QML_v13_LeibnizRel

/-!
# QML v13 — congruence at base type, for Leibniz

Two related substitutions (`SubstRel`) give provably equal base terms (`Proof.termEq`), function
applications (`Proof.funcCong`) and equivalent atoms (`Proof.relCong`), one argument at a time by
`=`-elimination at a formula with a hole (`Spine`: the arguments still to come).  As v12m's
`funcCongH`, `termCongH`, `relCongG`.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Spines -/

/-- The arguments still to come, outermost last. -/
inductive Spine (σ : Signature) (Δ : Ctx) : ℕ → Type where
  | nil : Spine σ Δ 0
  | cons {n : ℕ} : Term σ Δ .Var → Spine σ Δ n → Spine σ Δ (n + 1)

namespace Spine

variable {Δ : Ctx}

/-- A function applied to the spine. -/
def fill : {n : ℕ} → Spine σ Δ n → Func σ Δ n → Func σ Δ 0
  | _, .nil, g => g
  | _, .cons t S, g => fill S (.eval g t)

/-- A relation applied to the spine. -/
def fillR : {n : ℕ} → Spine σ Δ n → Rel σ Δ n → Rel σ Δ 0
  | _, .nil, ρ => ρ
  | _, .cons t S, ρ => fillR S (.eval ρ t)

/-- Weakening a spine. -/
def mono {Δ' : Ctx} (h : Δ.Le Δ') : {n : ℕ} → Spine σ Δ n → Spine σ Δ' n
  | _, .nil => .nil
  | _, .cons t S => .cons (Term.mono h t) (mono h S)

end Spine

/-! ## Instantiating a hole -/

section Hole

variable [ModalSys.KEdges] {Γ : Ctx} (hs : Γ.layers.BndBelow 0) (e : SubE σ)
  (hf : (Γ.bind 0 .Var).focus = Γ.focus)
  (hθ : (Subst.inst Γ.focus 0 e).Ok (Γ.bind 0 .Var).layers Γ.layers)

theorem Func.subst_inst_mono {n : ℕ} (g : Func σ Γ n) :
    Func.subst (Subst.inst Γ.focus 0 e) hf hθ (Func.mono (Ctx.le_bind hs _) g) = g := by
  rw [Func.subst_mono_id (Ctx.le_bind hs _) (Ctx.Le.refl Γ) hf hθ (Subst.inst_idOn hs _ _),
    Func.mono_self]

theorem Rel.subst_inst_mono : {n : ℕ} → (ρ : Rel σ Γ n) →
    Rel.subst (Subst.inst Γ.focus 0 e) hf hθ (Rel.mono (Ctx.le_bind hs _) ρ) = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.mono, Rel.subst, Rel.subst_inst_mono ρ, Term.subst_inst_mono hs]

theorem Func.subst_inst_fill : {n : ℕ} → (S : Spine σ Γ n) → (g : Func σ (Γ.bind 0 .Var) n) →
    Func.subst (Subst.inst Γ.focus 0 e) hf hθ ((S.mono (Ctx.le_bind hs _)).fill g) =
      S.fill (Func.subst _ hf hθ g)
  | _, .nil, _ => rfl
  | _, .cons u S, g => by
      simp only [Spine.mono, Spine.fill]
      rw [Func.subst_inst_fill S]
      simp only [Func.subst, Term.subst_inst_mono hs]

theorem Rel.subst_inst_fill : {n : ℕ} → (S : Spine σ Γ n) → (ρ : Rel σ (Γ.bind 0 .Var) n) →
    Rel.subst (Subst.inst Γ.focus 0 e) hf hθ ((S.mono (Ctx.le_bind hs _)).fillR ρ) =
      S.fillR (Rel.subst _ hf hθ ρ)
  | _, .nil, _ => rfl
  | _, .cons u S, ρ => by
      simp only [Spine.mono, Spine.fillR]
      rw [Rel.subst_inst_fill S]
      simp only [Rel.subst, Term.subst_inst_mono hs]

end Hole

theorem Term.subst_func [ModalSys.KEdges] (θ : Subst σ) {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus)
    (hθ : θ.Ok Γ.layers Δ.layers) (f : Func σ Γ 0) :
    Term.subst θ hf hθ (.func f) = .func (Func.subst θ hf hθ f) := rfl

/-- The newest slot, as a base term. -/
abbrev Term.slot [ModalSys.KEdges] (Γ : Ctx) : Term σ (Γ.bind 0 .Var) .Var :=
  Term.var (.root ⟨Γ.focus, .bnd 0⟩) (Ctx.ty_slot Γ 0 .Var)

/-- `c = S[g x]`, the hole `x` the newest slot. -/
abbrev WFF.funcHole [ModalSys.KEdges] {Γ : Ctx} (hs : Γ.layers.BndBelow 0) (c : Term σ Γ .Var)
    {n : ℕ} (S : Spine σ Γ n) (g : Func σ Γ (n + 1)) : WFF σ (Γ.bind 0 .Var) 1 :=
  .eq (Term.mono (Ctx.le_bind hs _) c)
    (.func ((S.mono (Ctx.le_bind hs _)).fill
      (.eval (Func.mono (Ctx.le_bind hs _) g) (Term.slot Γ))))

/-- `S[ρ x]`, the hole `x` the newest slot. -/
abbrev WFF.relHole [ModalSys.KEdges] {Γ : Ctx} (hs : Γ.layers.BndBelow 0) {n : ℕ}
    (S : Spine σ Γ n) (ρ : Rel σ Γ (n + 1)) : WFF σ (Γ.bind 0 .Var) 1 :=
  .atom ((S.mono (Ctx.le_bind hs _)).fillR (.eval (Rel.mono (Ctx.le_bind hs _) ρ) (Term.slot Γ)))

theorem WFF.inst_funcHole [ModalSys.KEdges] {Γ : Ctx} (hw : Γ.Wf) (c : Term σ Γ .Var) {n : ℕ}
    (S : Spine σ Γ n) (g : Func σ Γ (n + 1)) (t : Term σ Γ .Var) :
    WFF.inst hw.2 hw.1 (WFF.funcHole hw.1 c S g) t = .eq c (.func (S.fill (.eval g t))) := by
  simp only [WFF.inst, WFF.subst, Term.subst_func, Func.subst_inst_fill hw.1, Func.subst,
    Term.subst_inst_slot, Term.subst_inst_mono hw.1, Func.subst_inst_mono hw.1]

theorem WFF.inst_relHole [ModalSys.KEdges] {Γ : Ctx} (hw : Γ.Wf) {n : ℕ} (S : Spine σ Γ n)
    (ρ : Rel σ Γ (n + 1)) (t : Term σ Γ .Var) :
    WFF.inst hw.2 hw.1 (WFF.relHole hw.1 S ρ) t = .atom (S.fillR (.eval ρ t)) := by
  simp only [WFF.inst, WFF.subst, Rel.subst_inst_fill hw.1, Rel.subst, Term.subst_inst_slot,
    Rel.subst_inst_mono hw.1]

/-! ## Congruence -/

section Cong

variable [ModalSys.KEdges] {Γ Δ : Ctx} (hf : Γ.focus = Δ.focus) {θ₁ θ₂ : Subst σ}
  (hθ₁ : θ₁.Ok Γ.layers Δ.layers) (hθ₂ : θ₂.Ok Γ.layers Δ.layers) (hw : Δ.Wf)
  {E : List (Hyp σ)}

mutual
  /-- Related substitutions give provably equal applications. -/
  def Proof.funcCong (hin : HypsIn E Δ.layers) (R : SubstRel E Δ.layers θ₁ θ₂ Γ.layers) :
      {n : ℕ} → (g : Func σ Γ n) → (S : Spine σ Δ n) →
      Proof σ Δ E (.eq (.func (S.fill (Func.subst θ₁ hf hθ₁ g)))
        (.func (S.fill (Func.subst θ₂ hf hθ₂ g))))
    | _, .F _, _ => .eq_intro _
    | _, .eval g t, S =>
        have p₁ := Proof.funcCong hin R g (.cons (Term.subst θ₁ hf hθ₁ t) S)
        have p₂ : Proof σ Δ E (.eq
            (.func (S.fill (.eval (Func.subst θ₂ hf hθ₂ g) (Term.subst θ₁ hf hθ₁ t))))
            (.func (S.fill (.eval (Func.subst θ₂ hf hθ₂ g) (Term.subst θ₂ hf hθ₂ t))))) :=
          Proof.cast (WFF.inst_funcHole hw _ S _ _)
            (.eq_elim hw _ _ (Proof.termEqAux hin R t rfl)
              (Proof.cast (WFF.inst_funcHole hw _ S _ _).symm (.eq_intro _)))
        Proof.eq_trans hw p₁ p₂
    termination_by structural _ g => g

  /-- Related substitutions give provably equal base terms (the type as an index). -/
  def Proof.termEqAux (hin : HypsIn E Δ.layers) (R : SubstRel E Δ.layers θ₁ θ₂ Γ.layers) :
      {T : VarType} → (u : Term σ Γ T) → T = .Var →
      Proof σ Δ E (WFF.eqH T (Term.subst θ₁ hf hθ₁ u) (Term.subst θ₂ hf hθ₂ u))
    | _, .var v hv, _ => by
        have F := addrFact hθ₁ hθ₂ R v .Var (Ctx.ty_iff.mp hv).2
        have e : v.layer.toNat = Δ.focus := by
          rw [(Ctx.ty_iff.mp hv).1, Int.toNat_natCast, hf]
        rw [e] at F
        have p := F Δ.layers Δ.wf E (fun _ hm _ => hm) hin (Stack.Le.refl _)
          (hθ₁.fits_ty hf hv) (hθ₂.fits_ty hf hv)
        rw [SubE.toTerm_var, SubE.toTerm_var] at p
        exact p
    | _, .func f, _ => Proof.funcCong hin R f .nil
    | _, .unit, h => nomatch h
    | _, .pair _ _, h => nomatch h
    | _, .boxtm _, h => nomatch h
    | _, .diatm _ _ _, h => nomatch h
    termination_by structural _ u => u
end

/-- ⭐**Related substitutions give provably equal base terms.** -/
def Proof.termEq (hin : HypsIn E Δ.layers) (R : SubstRel E Δ.layers θ₁ θ₂ Γ.layers)
    (u : Term σ Γ .Var) : Proof σ Δ E (.eq (Term.subst θ₁ hf hθ₁ u) (Term.subst θ₂ hf hθ₂ u)) :=
  Proof.termEqAux hf hθ₁ hθ₂ hw hin R u rfl

/-- Related substitutions give equivalent atoms. -/
def Proof.relCong
    (heq : ∀ u : Term σ Γ .Var,
      Proof σ Δ E (.eq (Term.subst θ₁ hf hθ₁ u) (Term.subst θ₂ hf hθ₂ u))) :
    {n : ℕ} → (ρ : Rel σ Γ n) → (S : Spine σ Δ n) →
    Proof σ Δ (⟨Δ, .atom (S.fillR (Rel.subst θ₁ hf hθ₁ ρ))⟩ :: E)
      (.atom (S.fillR (Rel.subst θ₂ hf hθ₂ ρ)))
  | _, .R _, _ => Proof.hyp List.mem_cons_self
  | _, .eval ρ t, S =>
      have p₁ := Proof.relCong heq ρ (.cons (Term.subst θ₁ hf hθ₁ t) S)
      have p₂ : Proof σ Δ
          (⟨Δ, .atom (S.fillR (.eval (Rel.subst θ₂ hf hθ₂ ρ) (Term.subst θ₁ hf hθ₁ t)))⟩ :: E)
          (.atom (S.fillR (.eval (Rel.subst θ₂ hf hθ₂ ρ) (Term.subst θ₂ hf hθ₂ t)))) :=
        Proof.cast (WFF.inst_relHole hw S _ _)
          (.eq_elim hw _ _ (Proof.addHyps (heq t) fun _ h => List.mem_cons_of_mem _ h)
            (Proof.cast (WFF.inst_relHole hw S _ _).symm (Proof.hyp List.mem_cons_self)))
      .imp_elim (Proof.addHyps (.imp_intro p₂) fun _ h => List.mem_cons_of_mem _ h) p₁

end Cong

end V13
