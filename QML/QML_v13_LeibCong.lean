import QML.QML_v13_LeibRel

/-!
# QML v13 — congruence at base type, for Leibniz

* Instantiating the newest slot (`Term.subst_inst_slot`, `Term.subst_inst_mono`), and with them
  `Proof.eq_symm` and `Proof.eq_trans` at base type.
* Two related substitutions (`SubstRel`) give provably equal base terms (`Proof.termEq`), function
  applications (`Proof.funcCong`) and equivalent atoms (`Proof.relCong`), one argument at a time by
  `=`-elimination at a formula with a hole (`Spine`: the arguments still to come).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The newest slot -/

/-- The newest slot, typed. -/
theorem Ctx.ty_slot (Γ : Ctx) (T : VarType) : (Γ.bind T).Ty (.root ⟨Γ.focus, .bnd Γ.sd⟩) T :=
  ⟨rfl, Or.inl (Tree.entry_bindF_self Γ.here _ _)⟩

/-- The newest slot, as a base term. -/
abbrev Term.slot (Γ : Ctx) : Term σ (Γ.bind .Var).toView .Var := .var _ (Γ.ty_slot .Var)

theorem Ctx.le_bindV (Γ : Ctx) (T : VarType) : Γ.toView.Le (Γ.bind T).toView :=
  Γ.toView.le_bind Γ.sd Γ.slots T

/-- Instantiation leaves the context's own roots alone. -/
theorem Subst.inst_idOn (Γ : Ctx) (e : SubE σ) : (Subst.inst Γ e).IdOn (fun p => p) Γ.tree :=
  fun r hr => (Subst.set_ne (r := r) (Γ.slots.ne hr Γ.focus)).trans rfl

section Inst

variable {Γ : Ctx} {T : VarType} {e : SubE σ} (h : (Subst.inst Γ e).On (Γ.bind T).toView Γ.toView)

theorem Term.subst_inst_mono {U : VarType} (u : Term σ Γ.toView U) :
    Term.subst _ h (Term.mono (Γ.le_bindV T) u) = u := by
  rw [Term.subst_mono_id (Γ.le_bindV T) (.refl _) h (Subst.inst_idOn Γ e), Term.mono_self]

theorem Func.subst_inst_mono {n : ℕ} (g : Func σ Γ.toView n) :
    Func.subst _ h (Func.mono (Γ.le_bindV T) g) = g := by
  rw [← Func.move_le (.of_le (Γ.le_bindV T)) (Γ.le_bindV T) g,
    Func.subst_move_id _ (.of_le (.refl _)) h (Subst.inst_idOn Γ e), Func.move_le _ (.refl _),
    Func.mono_self]

theorem Rel.subst_inst_mono : {n : ℕ} → (ρ : Rel σ Γ.toView n) →
    Rel.subst _ h (Rel.mono (Γ.le_bindV T) ρ) = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.mono, Rel.subst, Rel.subst_inst_mono ρ, Term.subst_inst_mono h]

end Inst

/-- Instantiation sends the slot to the term. -/
theorem Term.subst_inst_slot {Γ : Ctx} (t : Term σ Γ.toView .Var)
    (h : (Subst.inst Γ t.ent).On (Γ.bind .Var).toView Γ.toView) :
    Term.subst _ h (Term.slot Γ) = t := by
  change SubE.toTerm _ _ ((Subst.id.set ⟨Γ.focus, .bnd Γ.sd⟩ t.ent).root ⟨Γ.focus, .bnd Γ.sd⟩) _ = t
  rw [SubE.toTerm_congr (Subst.set_self _ _ _) _ (t.ent_fits (.refl _))]
  exact (Term.move_le _ (.refl _) t).trans (Term.mono_self _ t)

theorem Term.subst_func (θ : Subst σ) {V W : View} (h : θ.On V W) (f : Func σ V 0) :
    Term.subst θ h (.func f) = .func (Func.subst θ h f) := rfl

/-- `x = u` with `x` the newest slot. -/
abbrev WFF.eqSlotL (Γ : Ctx) (u : Term σ Γ.toView .Var) : WFF σ (Γ.bind .Var) :=
  .eq (Term.slot Γ) (Term.mono (Γ.le_bindV _) u)

/-- `u = x` with `x` the newest slot. -/
abbrev WFF.eqSlotR (Γ : Ctx) (u : Term σ Γ.toView .Var) : WFF σ (Γ.bind .Var) :=
  .eq (Term.mono (Γ.le_bindV _) u) (Term.slot Γ)

theorem WFF.inst_eqSlotL {Γ : Ctx} (u t : Term σ Γ.toView .Var) :
    (WFF.eqSlotL Γ u).inst t = .eq t u := by
  simp only [WFF.inst, WFF.subst, Term.subst_inst_slot, Term.subst_inst_mono]

theorem WFF.inst_eqSlotR {Γ : Ctx} (u t : Term σ Γ.toView .Var) :
    (WFF.eqSlotR Γ u).inst t = .eq u t := by
  simp only [WFF.inst, WFF.subst, Term.subst_inst_slot, Term.subst_inst_mono]

namespace Proof

/-- ⭐**Symmetry of `=`.** -/
def eq_symm {Γ : Ctx} {H : List (Hyp σ)} {a b : Term σ Γ.toView .Var}
    (p : Proof σ Γ H (.eq a b)) : Proof σ Γ H (.eq b a) :=
  cast (WFF.inst_eqSlotL a b) (.eq_elim a b p (cast (WFF.inst_eqSlotL a a).symm (.eq_intro a)))

/-- ⭐**Transitivity of `=`.** -/
def eq_trans {Γ : Ctx} {H : List (Hyp σ)} {a b c : Term σ Γ.toView .Var}
    (p : Proof σ Γ H (.eq a b)) (q : Proof σ Γ H (.eq b c)) : Proof σ Γ H (.eq a c) :=
  cast (WFF.inst_eqSlotR a c) (.eq_elim b c q (cast (WFF.inst_eqSlotR a b).symm p))

end Proof

/-! ## Spines -/

/-- The arguments still to come, outermost last. -/
inductive Spine (σ : Signature) (V : View) : ℕ → Type where
  | nil : Spine σ V 0
  | cons {n : ℕ} : Term σ V .Var → Spine σ V n → Spine σ V (n + 1)

namespace Spine

variable {V : View}

/-- A function applied to the spine. -/
def fill : {n : ℕ} → Spine σ V n → Func σ V n → Func σ V 0
  | _, .nil, g => g
  | _, .cons t S, g => fill S (.eval g t)

/-- A relation applied to the spine. -/
def fillR : {n : ℕ} → Spine σ V n → Rel σ V n → Rel σ V 0
  | _, .nil, ρ => ρ
  | _, .cons t S, ρ => fillR S (.eval ρ t)

/-- Weakening a spine. -/
def mono {V' : View} (h : V.Le V') : {n : ℕ} → Spine σ V n → Spine σ V' n
  | _, .nil => .nil
  | _, .cons t S => .cons (Term.mono h t) (mono h S)

end Spine

section Hole

variable {Γ : Ctx} {e : SubE σ} (h : (Subst.inst Γ e).On (Γ.bind .Var).toView Γ.toView)

theorem Func.subst_inst_fill : {n : ℕ} → (S : Spine σ Γ.toView n) →
    (g : Func σ (Γ.bind .Var).toView n) →
    Func.subst _ h ((S.mono (Γ.le_bindV _)).fill g) = S.fill (Func.subst _ h g)
  | _, .nil, _ => rfl
  | _, .cons u S, g => by
      simp only [Spine.mono, Spine.fill]
      rw [Func.subst_inst_fill S]
      simp only [Func.subst, Term.subst_inst_mono h]

theorem Rel.subst_inst_fill : {n : ℕ} → (S : Spine σ Γ.toView n) →
    (ρ : Rel σ (Γ.bind .Var).toView n) →
    Rel.subst _ h ((S.mono (Γ.le_bindV _)).fillR ρ) = S.fillR (Rel.subst _ h ρ)
  | _, .nil, _ => rfl
  | _, .cons u S, ρ => by
      simp only [Spine.mono, Spine.fillR]
      rw [Rel.subst_inst_fill S]
      simp only [Rel.subst, Term.subst_inst_mono h]

end Hole

/-- `c = S[g x]`, the hole `x` the newest slot. -/
abbrev WFF.funcHole (Γ : Ctx) (c : Term σ Γ.toView .Var) {n : ℕ} (S : Spine σ Γ.toView n)
    (g : Func σ Γ.toView (n + 1)) : WFF σ (Γ.bind .Var) :=
  .eq (Term.mono (Γ.le_bindV _) c)
    (.func ((S.mono (Γ.le_bindV _)).fill (.eval (Func.mono (Γ.le_bindV _) g) (Term.slot Γ))))

/-- `S[ρ x]`, the hole `x` the newest slot. -/
abbrev WFF.relHole (Γ : Ctx) {n : ℕ} (S : Spine σ Γ.toView n) (ρ : Rel σ Γ.toView (n + 1)) :
    WFF σ (Γ.bind .Var) :=
  .atom ((S.mono (Γ.le_bindV _)).fillR (.eval (Rel.mono (Γ.le_bindV _) ρ) (Term.slot Γ)))

theorem WFF.inst_funcHole {Γ : Ctx} (c : Term σ Γ.toView .Var) {n : ℕ} (S : Spine σ Γ.toView n)
    (g : Func σ Γ.toView (n + 1)) (t : Term σ Γ.toView .Var) :
    (WFF.funcHole Γ c S g).inst t = .eq c (.func (S.fill (.eval g t))) := by
  simp only [WFF.inst, WFF.subst, Term.subst_func, Func.subst_inst_fill, Func.subst,
    Term.subst_inst_slot, Term.subst_inst_mono, Func.subst_inst_mono]

theorem WFF.inst_relHole {Γ : Ctx} {n : ℕ} (S : Spine σ Γ.toView n) (ρ : Rel σ Γ.toView (n + 1))
    (t : Term σ Γ.toView .Var) : (WFF.relHole Γ S ρ).inst t = .atom (S.fillR (.eval ρ t)) := by
  simp only [WFF.inst, WFF.subst, Rel.subst_inst_fill, Rel.subst, Term.subst_inst_slot,
    Rel.subst_inst_mono]

/-! ## Congruence -/

/-- ⭐**A fact at the focus**, at the context itself. -/
def EqFact.here {H : List (Hyp σ)} {Δ : Ctx} {U : VarType} {e₁ e₂ : SubE σ}
    (F : EqFact H Δ Δ.focus U e₁ e₂) (hin : HypsIn H Δ) (h₁ : e₁.Fits Δ.tree Δ.focus U)
    (h₂ : e₂.Fits Δ.tree Δ.focus U) :
    Proof σ Δ H (WFF.eqH U (e₁.toTerm Δ.toView U h₁) (e₂.toTerm Δ.toView U h₂)) :=
  have hle : (Δ.lone Δ.focus Δ.here).Le Δ := ⟨⟨.refl _, rfl, rfl⟩, rfl, List.nil_prefix⟩
  Proof.cast (by rw [WFF.eqH_mono, SubE.mono_toTerm _ rfl _ h₁, SubE.mono_toTerm _ rfl _ h₂])
    (Proof.weakTo hle (fun x hx => ⟨(hin x hx).tree, (hin x hx).sd⟩) (F Δ.here h₁ h₂))

section Cong

variable {V : View} {Δ : Ctx} {θ₁ θ₂ : Subst σ} (h₁ : θ₁.On V Δ.toView) (h₂ : θ₂.On V Δ.toView)
  {E H : List (Hyp σ)} (R : SubstRel E θ₁ θ₂ V.tree) (S : Supply E Δ H) (hE : HypsIn E Δ)
  (hin : HypsIn H Δ)

mutual
  /-- Related substitutions give provably equal applications. -/
  def Proof.funcCong : {n : ℕ} → (g : Func σ V n) → (P : Spine σ Δ.toView n) →
      Proof σ Δ H (.eq (.func (P.fill (Func.subst θ₁ h₁ g))) (.func (P.fill (Func.subst θ₂ h₂ g))))
    | _, .F _, _ => .eq_intro _
    | _, .eval g t, P =>
        have p₁ := Proof.funcCong g (.cons (Term.subst θ₁ h₁ t) P)
        have p₂ : Proof σ Δ H (.eq
            (.func (P.fill (.eval (Func.subst θ₂ h₂ g) (Term.subst θ₁ h₁ t))))
            (.func (P.fill (.eval (Func.subst θ₂ h₂ g) (Term.subst θ₂ h₂ t))))) :=
          Proof.cast (WFF.inst_funcHole _ P _ _)
            (.eq_elim _ _ (Proof.termEqAux t rfl)
              (Proof.cast (WFF.inst_funcHole _ P _ _).symm (.eq_intro _)))
        Proof.eq_trans p₁ p₂
    termination_by structural _ g => g

  /-- Related substitutions give provably equal base terms (the type as an index). -/
  def Proof.termEqAux : {T : VarType} → (u : Term σ V T) → T = .Var →
      Proof σ Δ H (WFF.eqH T (Term.subst θ₁ h₁ u) (Term.subst θ₂ h₂ u))
    | _, .var v hv, _ => by
        have F := addrFact h₁.ok h₂.ok R S hE v .Var hv.2
        rw [show v.pos = Δ.focus from hv.1.trans h₁.focus] at F
        exact F.here hin _ _
    | _, .func f, _ => Proof.funcCong f .nil
    | _, .unit, h => nomatch h
    | _, .pair _ _, h => nomatch h
    | _, .boxtm _, h => nomatch h
    | _, .diatm _ _ _, h => nomatch h
    termination_by structural _ u => u
end

/-- ⭐**Related substitutions give provably equal base terms.** -/
def Proof.termEq (u : Term σ V .Var) :
    Proof σ Δ H (.eq (Term.subst θ₁ h₁ u) (Term.subst θ₂ h₂ u)) :=
  Proof.termEqAux h₁ h₂ R S hE hin u rfl

end Cong

/-- Related substitutions give equivalent atoms. -/
def Proof.relCong {V : View} {Δ : Ctx} {θ₁ θ₂ : Subst σ} (h₁ : θ₁.On V Δ.toView)
    (h₂ : θ₂.On V Δ.toView) {H : List (Hyp σ)}
    (heq : ∀ u : Term σ V .Var, Proof σ Δ H (.eq (Term.subst θ₁ h₁ u) (Term.subst θ₂ h₂ u))) :
    {n : ℕ} → (ρ : Rel σ V n) → (P : Spine σ Δ.toView n) →
    Proof σ Δ (⟨Δ, .atom (P.fillR (Rel.subst θ₁ h₁ ρ))⟩ :: H)
      (.atom (P.fillR (Rel.subst θ₂ h₂ ρ)))
  | _, .R _, _ => Proof.hyp List.mem_cons_self
  | _, .eval ρ t, P =>
      have p₁ := Proof.relCong h₁ h₂ heq ρ (.cons (Term.subst θ₁ h₁ t) P)
      have p₂ : Proof σ Δ
          (⟨Δ, .atom (P.fillR (.eval (Rel.subst θ₂ h₂ ρ) (Term.subst θ₁ h₁ t)))⟩ :: H)
          (.atom (P.fillR (.eval (Rel.subst θ₂ h₂ ρ) (Term.subst θ₂ h₂ t)))) :=
        Proof.cast (WFF.inst_relHole P _ _)
          (.eq_elim _ _ (Proof.addHyps (heq t) fun _ h => List.mem_cons_of_mem _ h)
            (Proof.cast (WFF.inst_relHole P _ _).symm (Proof.hyp List.mem_cons_self)))
      .imp_elim (Proof.addHyps (.imp_intro p₂) fun _ h => List.mem_cons_of_mem _ h) p₁

end V13
