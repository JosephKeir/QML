import QML.QML_v14_LeibRel

/-!
# QML v14 — congruence at base type, for Leibniz

As V13's `QML_v13_LeibCong`.

* Instantiating the newest slot (`Term.subst_inst_slot`, `Term.subst_inst_wk`), and with them
  `Proof.eq_symm` and `Proof.eq_trans` at base type.
* Two related substitutions (`SubstRel`) give provably equal base terms (`Proof.termEq`), function
  applications (`Proof.funcCong`) and equivalent atoms (`Proof.relCong`), one argument at a time by
  `=`-elimination at a formula with a hole (`Spine`: the arguments still to come).
-/

namespace V14

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## The newest slot -/

theorem Ctx.le_bind (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) : Γ.tree.Le (Γ.bind T hT).tree :=
  Tree.le_modify fun ℓ hℓ => Layer.le_bindF (Tree.slotsBelow_nextSlot _ _ ℓ hℓ) T

/-- The newest slot, typed. -/
theorem Ctx.ty_slot (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    (Γ.bind T hT).toView.Ty (.root ⟨Γ.focus, .bnd Γ.sd⟩) T :=
  ⟨rfl, Tree.entry_bind_self Γ.here Γ.sd T⟩

/-- The newest slot, as a base term. -/
abbrev Term.slot (Γ : Ctx) : Term σ (Γ.bind .base .base).toView .base :=
  .var _ (Γ.ty_slot .base .base)

/-- Into a binder's body: the identity. -/
theorem Ctx.bindMoves (Γ : Ctx) (T : Ty) (hT : Γ.toView.WfTy T) :
    Γ.toView.Moves (fun p => p) (Γ.bind T hT).toView (fun r => r.name) :=
  ⟨rfl, Tree.Moves.of_le (Γ.le_bind T hT)⟩

/-- A term weakened under a binder. -/
abbrev Term.wkB {Γ : Ctx} {T : Ty} (hT : Γ.toView.WfTy T) {U : Ty} (u : Term σ Γ.toView U) :
    Term σ (Γ.bind T hT).toView U :=
  Term.wkTo (V := Γ.toView) (W := (Γ.bind T hT).toView) rfl (Γ.le_bind T hT) u

/-- Instantiation leaves the context's own roots alone. -/
theorem Subst.inst_idOn (Γ : Ctx) (e : SubE σ) :
    (Subst.inst Γ e).IdOn (fun p => p) Γ.tree (fun r => r.name) := fun r hr =>
  Subst.set_ne (r := ⟨r.pos, r.name⟩) fun h =>
    Tree.not_hasRoot_slot (Tree.slotsBelow_nextSlot Γ.tree) Γ.focus (h ▸ hr)

/-- A base term's entry, read back, is the term. -/
theorem SubE.toTerm_ent {V : View} (t : Term σ V .base) (h : t.ent.Fits V.tree V.focus .base) :
    t.ent.toTerm h = t := by
  change Term.move (⟨h.focus, h.moves⟩ :
    V.Moves (SubE.posOf fun q => .free q) V (fun r => r.name)) t = t
  exact eq_of_heq (Term.move_fix _ rfl (fun _ _ => rfl) t)

/-- A base-type entry read as a term at any type is read as a base term. -/
theorem SubE.toTermT_base (e : SubE σ) {W : View} (h : e.Fits W.tree W.focus .base)
    (hT : W.tree.WfTy W.focus .base) : e.toTermT h hT = e.toTerm h := by
  cases e with
  | ren w =>
      simp only [SubE.toTermT, SubE.toTerm]
      rw [Term.eta]
  | tm _ _ _ _ _ => rfl
  | body _ _ _ _ _ _ => rfl
  | hide => exact h.elim

section Inst

variable {Γ : Ctx} {T : Ty} {hT : Γ.toView.WfTy T} {e : SubE σ}
  (h : (Subst.inst Γ e).On (Γ.bind T hT).toView Γ.toView)

theorem Term.subst_inst_move {U : Ty} (u : Term σ Γ.toView U) :
    HEq (Term.subst h (Term.move (Γ.bindMoves T hT) u)) u :=
  (Term.subst_move_id _
    (⟨rfl, Tree.Moves.of_le (.refl _)⟩ : Γ.toView.Moves (fun p => p) Γ.toView (fun r => r.name))
    h rfl (fun _ _ => rfl) (Subst.inst_idOn Γ e) u).trans
    (Term.move_fix _ rfl (fun _ _ => rfl) u)

theorem Term.subst_inst_wk {U : Ty} (u : Term σ Γ.toView U) :
    Term.subst h (Term.wkB hT u) = u :=
  eq_of_heq ((Term.subst_cast_heq _ _ _).trans (Term.subst_inst_move h u))

theorem Func.subst_inst_move {n : ℕ} (g : Func σ Γ.toView n) :
    Func.subst h (Func.move (Γ.bindMoves T hT) g) = g :=
  eq_of_heq ((Func.subst_move_id _
    (⟨rfl, Tree.Moves.of_le (.refl _)⟩ : Γ.toView.Moves (fun p => p) Γ.toView (fun r => r.name))
    h rfl (fun _ _ => rfl) (Subst.inst_idOn Γ e) g).trans
    (Func.move_fix _ rfl (fun _ _ => rfl) g))

theorem Rel.subst_inst_move : {n : ℕ} → (ρ : Rel σ Γ.toView n) →
    Rel.subst h (Rel.move (Γ.bindMoves T hT) ρ) = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      have e₁ := Rel.subst_inst_move ρ
      have e₂ := eq_of_heq (Term.subst_inst_move h t)
      simp only [Rel.move, Rel.subst]
      rw [e₁, e₂]

end Inst

/-- Instantiation sends the slot to the term. -/
theorem Term.subst_inst_slot {Γ : Ctx} (t : Term σ Γ.toView .base)
    (h : (Subst.inst Γ t.ent).On (Γ.bind .base .base).toView Γ.toView) :
    Term.subst h (Term.slot Γ) = t := by
  change SubE.toTerm ((Subst.inst Γ t.ent).root ⟨Γ.focus, .bnd Γ.sd⟩) _ = t
  rw [SubE.toTerm_congr (show (Subst.inst Γ t.ent).root _ = t.ent from Subst.set_self _ _ _) _
    (t.ent_fits (.refl _)), SubE.toTerm_ent]

theorem Term.subst_func {θ : Subst σ} {V W : View} (h : θ.On V W) (f : Func σ V 0) :
    Term.subst h (.func f) = .func (Func.subst h f) := rfl

/-- `x = u` with `x` the newest slot. -/
abbrev WFF.eqSlotL (Γ : Ctx) (u : Term σ Γ.toView .base) : WFF σ (Γ.bind .base .base) :=
  .eq (Term.slot Γ) (Term.wkB .base u)

/-- `u = x` with `x` the newest slot. -/
abbrev WFF.eqSlotR (Γ : Ctx) (u : Term σ Γ.toView .base) : WFF σ (Γ.bind .base .base) :=
  .eq (Term.wkB .base u) (Term.slot Γ)

theorem WFF.inst_eqSlotL {Γ : Ctx} (u t : Term σ Γ.toView .base) :
    (WFF.eqSlotL Γ u).inst t = .eq t u := by
  simp only [WFF.inst, WFF.instE, WFF.subst, Term.subst_inst_slot, Term.subst_inst_wk]

theorem WFF.inst_eqSlotR {Γ : Ctx} (u t : Term σ Γ.toView .base) :
    (WFF.eqSlotR Γ u).inst t = .eq u t := by
  simp only [WFF.inst, WFF.instE, WFF.subst, Term.subst_inst_slot, Term.subst_inst_wk]

namespace Proof

/-- ⭐**Symmetry of `=`.** -/
def eq_symm {Γ : Ctx} {H : List (Hyp σ)} {a b : Term σ Γ.toView .base}
    (p : Proof σ Γ H (.eq a b)) : Proof σ Γ H (.eq b a) :=
  cast (WFF.inst_eqSlotL a b) (.eq_elim a b p (cast (WFF.inst_eqSlotL a a).symm (.eq_intro a)))

/-- ⭐**Transitivity of `=`.** -/
def eq_trans {Γ : Ctx} {H : List (Hyp σ)} {a b c : Term σ Γ.toView .base}
    (p : Proof σ Γ H (.eq a b)) (q : Proof σ Γ H (.eq b c)) : Proof σ Γ H (.eq a c) :=
  cast (WFF.inst_eqSlotR a c) (.eq_elim b c q (cast (WFF.inst_eqSlotR a b).symm p))

end Proof

/-! ## Spines -/

/-- The arguments still to come, outermost last. -/
inductive Spine (σ : Signature) (V : View) : ℕ → Type where
  | nil : Spine σ V 0
  | cons {n : ℕ} : Term σ V .base → Spine σ V n → Spine σ V (n + 1)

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

/-- A spine under a binder. -/
def wk {Γ : Ctx} {T : Ty} (hT : Γ.toView.WfTy T) :
    {n : ℕ} → Spine σ Γ.toView n → Spine σ (Γ.bind T hT).toView n
  | _, .nil => .nil
  | _, .cons t S => .cons (Term.wkB hT t) (wk hT S)

end Spine

section Hole

variable {Γ : Ctx} {e : SubE σ} (h : (Subst.inst Γ e).On (Γ.bind .base .base).toView Γ.toView)

theorem Func.subst_inst_fill : {n : ℕ} → (S : Spine σ Γ.toView n) →
    (g : Func σ (Γ.bind .base .base).toView n) →
    Func.subst h ((S.wk .base).fill g) = S.fill (Func.subst h g)
  | _, .nil, _ => rfl
  | _, .cons u S, g => by
      simp only [Spine.wk, Spine.fill]
      rw [Func.subst_inst_fill S]
      simp only [Func.subst, Term.subst_inst_wk h]

theorem Rel.subst_inst_fill : {n : ℕ} → (S : Spine σ Γ.toView n) →
    (ρ : Rel σ (Γ.bind .base .base).toView n) →
    Rel.subst h ((S.wk .base).fillR ρ) = S.fillR (Rel.subst h ρ)
  | _, .nil, _ => rfl
  | _, .cons u S, ρ => by
      simp only [Spine.wk, Spine.fillR]
      rw [Rel.subst_inst_fill S]
      simp only [Rel.subst, Term.subst_inst_wk h]

end Hole

/-- `c = S[g x]`, the hole `x` the newest slot. -/
abbrev WFF.funcHole (Γ : Ctx) (c : Term σ Γ.toView .base) {n : ℕ} (S : Spine σ Γ.toView n)
    (g : Func σ Γ.toView (n + 1)) : WFF σ (Γ.bind .base .base) :=
  .eq (Term.wkB .base c)
    (.func ((S.wk .base).fill (.eval (Func.move (Γ.bindMoves _ _) g) (Term.slot Γ))))

/-- `S[ρ x]`, the hole `x` the newest slot. -/
abbrev WFF.relHole (Γ : Ctx) {n : ℕ} (S : Spine σ Γ.toView n) (ρ : Rel σ Γ.toView (n + 1)) :
    WFF σ (Γ.bind .base .base) :=
  .atom ((S.wk .base).fillR (.eval (Rel.move (Γ.bindMoves _ _) ρ) (Term.slot Γ)))

theorem WFF.inst_funcHole {Γ : Ctx} (c : Term σ Γ.toView .base) {n : ℕ} (S : Spine σ Γ.toView n)
    (g : Func σ Γ.toView (n + 1)) (t : Term σ Γ.toView .base) :
    (WFF.funcHole Γ c S g).inst t = .eq c (.func (S.fill (.eval g t))) := by
  simp only [WFF.inst, WFF.instE, WFF.subst, Term.subst_func, Func.subst_inst_fill, Func.subst,
    Term.subst_inst_slot, Term.subst_inst_wk, Func.subst_inst_move]

theorem WFF.inst_relHole {Γ : Ctx} {n : ℕ} (S : Spine σ Γ.toView n) (ρ : Rel σ Γ.toView (n + 1))
    (t : Term σ Γ.toView .base) : (WFF.relHole Γ S ρ).inst t = .atom (S.fillR (.eval ρ t)) := by
  simp only [WFF.inst, WFF.instE, WFF.subst, Rel.subst_inst_fill, Rel.subst,
    Term.subst_inst_slot, Rel.subst_inst_move]

/-! ## Congruence -/

section Cong

variable {V : View} {Δ : Ctx} {θ₁ θ₂ : Subst σ} (h₁ : θ₁.On V Δ.toView) (h₂ : θ₂.On V Δ.toView)
  {E H : List (Hyp σ)} (R : SubstRel E θ₁ θ₂ V.tree) (S : Supply E Δ H) (hE : HypsIn E Δ)

mutual
  /-- Related substitutions give provably equal applications. -/
  def Proof.funcCong : {n : ℕ} → (g : Func σ V n) → (P : Spine σ Δ.toView n) →
      Proof σ Δ H (.eq (.func (P.fill (Func.subst h₁ g))) (.func (P.fill (Func.subst h₂ g))))
    | _, .F _, _ => .eq_intro _
    | _, .eval g t, P =>
        have p₁ := Proof.funcCong g (.cons (Term.subst h₁ t) P)
        have p₂ : Proof σ Δ H (.eq
            (.func (P.fill (.eval (Func.subst h₂ g) (Term.subst h₁ t))))
            (.func (P.fill (.eval (Func.subst h₂ g) (Term.subst h₂ t))))) :=
          Proof.cast (WFF.inst_funcHole _ P _ _)
            (.eq_elim _ _ (Proof.cast (by rw [WFF.eqH]) (Proof.termEqAux t rfl))
              (Proof.cast (WFF.inst_funcHole _ P _ _).symm (.eq_intro _)))
        Proof.eq_trans p₁ p₂
    termination_by structural _ g => g

  /-- Related substitutions give provably equal base terms (the type as an index). -/
  def Proof.termEqAux : {T : Ty} → (u : Term σ V T) → T = .base →
      Proof σ Δ H (WFF.eqH T (Term.subst h₁ u) (Term.subst h₂ u))
    | _, .var v hv, _ => by
        have F := addrFact V.good h₁.ok h₂.ok R S hE v .base hv.2
        have ep : v.pos.toPos = Δ.focus := by rw [hv.1, h₁.focus]; rfl
        rw [ep] at F
        have P := F Δ.here (h₁.fits hv) (h₂.fits hv) .base
        rw [SubE.toTermT_base, SubE.toTermT_base] at P
        exact P
    | _, .func f, _ => Proof.cast (by rw [WFF.eqH]; rfl) (Proof.funcCong f .nil)
    | _, .unit, h => nomatch h
    | _, .pair _ _, h => nomatch h
    | _, .nutm _, h => nomatch h
    | _, .atm _ _ _, h => nomatch h
    | _, .diatm _ _ _ _, h => nomatch h
    termination_by structural _ u => u
end

/-- ⭐**Related substitutions give provably equal base terms.** -/
def Proof.termEq (u : Term σ V .base) :
    Proof σ Δ H (.eq (Term.subst h₁ u) (Term.subst h₂ u)) :=
  Proof.cast (by rw [WFF.eqH]) (Proof.termEqAux h₁ h₂ R S hE u rfl)

end Cong

/-- Related substitutions give equivalent atoms. -/
def Proof.relCong {V : View} {Δ : Ctx} {θ₁ θ₂ : Subst σ} (h₁ : θ₁.On V Δ.toView)
    (h₂ : θ₂.On V Δ.toView) {H : List (Hyp σ)}
    (heq : ∀ u : Term σ V .base, Proof σ Δ H (.eq (Term.subst h₁ u) (Term.subst h₂ u))) :
    {n : ℕ} → (ρ : Rel σ V n) → (P : Spine σ Δ.toView n) →
    Proof σ Δ (⟨Δ, .atom (P.fillR (Rel.subst h₁ ρ))⟩ :: H)
      (.atom (P.fillR (Rel.subst h₂ ρ)))
  | _, .R _, _ => Proof.hyp List.mem_cons_self
  | _, .eval ρ t, P =>
      have p₁ := Proof.relCong h₁ h₂ heq ρ (.cons (Term.subst h₁ t) P)
      have p₂ : Proof σ Δ
          (⟨Δ, .atom (P.fillR (.eval (Rel.subst h₂ ρ) (Term.subst h₁ t)))⟩ :: H)
          (.atom (P.fillR (.eval (Rel.subst h₂ ρ) (Term.subst h₂ t)))) :=
        Proof.cast (WFF.inst_relHole P _ _)
          (.eq_elim _ _ (Proof.addHyps (heq t) fun _ h => List.mem_cons_of_mem _ h)
            (Proof.cast (WFF.inst_relHole P _ _).symm (Proof.hyp List.mem_cons_self)))
      .imp_elim (Proof.addHyps (.imp_intro p₂) fun _ h => List.mem_cons_of_mem _ h) p₁

end V14
