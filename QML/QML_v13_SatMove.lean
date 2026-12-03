import QML.QML_v13_SatAgree

/-!
# QML v13 — moving along a layer map keeps truth

Spec §5.13.  An environment `η` for the target of a layer map `ρ` gives one for its source: layer
`l` stands for layer `ρ l` (`Env.pull`).  ⭐`Term.interp_move`, `sat_move`: a moved term has its
value there, and a moved formula its truth.  It is the one semantic fact behind `□`-elimination
along every arrow (`Proof.box_elim`), and behind a substituted necessary object's values.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-- ⭐**An environment read along a layer map.** -/
def Env.pull (η : Env M) (ρ : ℕ → ℕ) : Env M where
  world l := η.world (ρ l)
  root r := η.root ⟨ρ r.layer, r.name⟩

/-- ⭐**A moved address has the same object.** -/
theorem Env.get_pull (η : Env M) {ρ : ℕ → ℕ} (hρ : ArrMap ρ) :
    ∀ v : VarSymb, (η.pull ρ).get v = η.get (v.move ρ)
  | .root _ => rfl
  | .step u s => by
      rw [Env.get_step, Env.get_pull η hρ u, VarSymb.move, Env.get_step]
      have e : (VarSymb.step (u.move ρ) (s.move ρ u.layer)).layer = ρ (VarSymb.step u s).layer :=
        VarSymb.layer_move hρ (.step u s)
      rw [e]
      refine congrArg _ (funext fun o => ?_)
      change M.stepObj (η.world _) o s = M.stepObj (η.world _) o (s.move ρ u.layer)
      obtain ⟨w, T, x⟩ := o
      cases s <;> cases T <;> rfl

/-- `□`'s environment, read along a map that continues one layer at a time. -/
theorem Env.pull_push {Γ : Ctx} (η : Env M) {ρ : ℕ → ℕ} (hρ : ArrMap ρ) (v : M.frame.W) :
    Env.Agree Γ.push ((η.pull ρ).push Γ.focus v)
      ((η.push (ρ Γ.focus) v).pull (upMap ρ Γ.focus)) := by
  refine ⟨fun i hi => ?_, fun r hl ⟨T, hT⟩ => ?_⟩
  · simp only [Env.push, Env.pull]
    by_cases h : i ≤ Γ.focus
    · rw [if_pos h, upMap_le h, if_pos (hρ.le h)]
    · obtain rfl : i = Γ.focus + 1 := by
        have : i ≤ Γ.focus + 1 := hi
        omega
      rw [if_neg h, upMap_succ, if_neg (Nat.not_succ_le_self _)]
  · have h : r.layer ≤ Γ.focus := by
      rw [Ctx.push_layers] at hT
      rcases hT with hT | hT
      · exact (Stack.decl_push Γ.wf hT).1
      · exact (Stack.wit_root_push Γ.wf hT).1
    simp only [Env.push, Env.pull]
    rw [if_pos h, upMap_le h, if_pos (hρ.le h)]

mutual
  theorem Func.interp_move {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') (η : Env M) :
      {n : ℕ} → (g : Func σ Γ n) → Func.interp η (Func.move h g) = Func.interp (η.pull ρ) g
    | _, .F f => by
        simp only [Func.move, Func.interp]
        rw [h.focus]
        rfl
    | _, .eval g t => by
        simp only [Func.move, Func.interp, Func.interp_move h η g, Term.interp_move h η t]

  /-- ⭐**A moved term has its value along the map.** -/
  theorem Term.interp_move {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') (η : Env M) :
      {T : VarType} → (t : Term σ Γ T) → Term.interp η (Term.move h t) = Term.interp (η.pull ρ) t
    | _, .var v _ => (Env.get_pull η h.arr v).symm
    | _, .func f => by simp only [Term.move, Term.interp, Func.interp_move h η f]
    | _, .unit => by
        simp only [Term.move, Term.interp]
        rw [h.focus]
        rfl
    | _, .pair t s => by
        simp only [Term.move, Term.interp, Term.interp_move h η t, Term.interp_move h η s]
    | _, .boxtm t => by
        simp only [Term.move, Term.interp]
        rw [h.focus]
        refine congrArg (Model.boxVal _ _) (funext fun v => ?_)
        rw [Term.interp_move h.push _ t]
        exact (Term.interp_agree (Env.pull_push η h.arr v) t).symm
    | _, .diatm y hy t => by
        simp only [Term.move, Term.interp]
        rw [h.focus]
        have e : ∀ v, (η.push (ρ Γ.focus) v).get (y.move (upMap ρ Γ.focus)) =
            ((η.pull ρ).push Γ.focus v).get y := fun v => by
          obtain ⟨X, hX, -⟩ := hy
          obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hX
          rw [← Env.get_pull _ (h.arr.up _)]
          exact (Env.get_agree (Env.pull_push η h.arr v) y ⟨_, Or.inr hr⟩ (le_of_eq hl)).symm
        refine congrArg₂ (Model.diaVal _ _) (funext fun v => by rw [e v]) (funext fun v => ?_)
        rw [Term.interp_move (h.push.openW y) _ t]
        exact (Term.interp_agree ((Env.pull_push η h.arr v).openW y) t).symm
end

theorem Rel.interp_move {ρ : ℕ → ℕ} {Γ Γ' : Ctx} (h : Γ.Moves ρ Γ') (η : Env M) :
    {n : ℕ} → (S : Rel σ Γ n) → Rel.interp η (Rel.move h S) = Rel.interp (η.pull ρ) S
  | _, .R _ => by
      simp only [Rel.move, Rel.interp]
      rw [h.focus]
      rfl
  | _, .eval S t => by
      simp only [Rel.move, Rel.interp, Rel.interp_move h η S, Term.interp_move h η t]

/-- `⇑ⁿφ` is true where `φ` is. -/
theorem sat_raise {d : ℕ} : ∀ (n : ℕ) {L : Stack} {j k : ℕ} {hj : j < L.length}
    {hk : k < L.length} {e : j + n = k} (φ : WFF σ ⟨L, j, hj⟩ d) (η : Env M),
    sat η (WFF.raise n hj hk e φ) ↔ sat η φ
  | 0, _, _, _, _, _, _, φ, η => sat_mono φ _ η
  | n + 1, _, _, _, _, _, _, φ, η => sat_raise n φ η

/-- A slot set at the focus, read along the map. -/
theorem Env.pull_set {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d) (T : VarType) (η : Env M)
    (ρ : ℕ → ℕ) (o : M.frame.Obj) :
    Env.Agree (Γ.bind d T) ((η.set ⟨ρ Γ.focus, .bnd d⟩ o).pull ρ)
      ((η.pull ρ).set ⟨Γ.focus, .bnd d⟩ o) := by
  refine ⟨fun _ _ => rfl, fun r _ ⟨U, hU⟩ => ?_⟩
  simp only [Env.set, Env.pull]
  by_cases hr : r = ⟨Γ.focus, .bnd d⟩
  · subst hr
    rw [if_pos rfl, if_pos rfl]
  · rw [if_neg hr, if_neg]
    intro e
    rw [Ctx.bind_layers, Stack.decl_bindAt_ne hr, Stack.wit_root_bindAt] at hU
    obtain ⟨j, n⟩ := r
    simp only [Root.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact hs.ne_slot ⟨U, hU⟩ j rfl

/-- ⭐**A moved formula is true along the map.** -/
theorem sat_move {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) : ∀ {ρ : ℕ → ℕ} {Γ' : Ctx}
    (h : Γ.Moves ρ Γ') (hs : Γ.layers.BndBelow d) (η : Env M),
    sat η (WFF.move h hs φ) ↔ sat (η.pull ρ) φ := by
  induction φ with
  | atom S => intro ρ Γ' h hs η; simp only [WFF.move, sat, Rel.interp_move h η S]
  | eq s t => intro ρ Γ' h hs η; simp only [WFF.move, sat, Term.interp_move h η]
  | top => intros; exact Iff.rfl
  | bot => intros; exact Iff.rfl
  | and φ ψ ih₁ ih₂ => intro ρ Γ' h hs η; exact and_congr (ih₁ h hs η) (ih₂ h hs η)
  | or φ ψ ih₁ ih₂ => intro ρ Γ' h hs η; exact or_congr (ih₁ h hs η) (ih₂ h hs η)
  | imp φ ψ ih₁ ih₂ => intro ρ Γ' h hs η; exact imp_congr (ih₁ h hs η) (ih₂ h hs η)
  | @all Γ d T φ ih =>
      intro ρ Γ' h hs η
      simp only [WFF.move, sat]
      rw [h.focus]
      exact forall_congr' fun x => (ih (h.bind hs T) (hs.bindAt _ T) _).trans
        (sat_agree φ (Env.pull_set hs T η ρ _))
  | @ex Γ d T φ ih =>
      intro ρ Γ' h hs η
      simp only [WFF.move, sat]
      rw [h.focus]
      exact exists_congr fun x => (ih (h.bind hs T) (hs.bindAt _ T) _).trans
        (sat_agree φ (Env.pull_set hs T η ρ _))
  | @box Γ d φ ih =>
      intro ρ Γ' h hs η
      simp only [WFF.move, sat]
      rw [h.focus]
      exact forall_congr' fun v => imp_congr_right fun _ => (ih h.push (hs.push _) _).trans
        (sat_agree φ (Env.pull_push η h.arr v)).symm
  | optx y hy φ ih =>
      intro ρ Γ' h hs η
      simp only [WFF.move, sat]
      rw [Env.get_pull η h.arr y]
      exact and_congr_right fun _ => ih (h.openW y) (hs.openAt _ _) η
  | up hh φ ih =>
      intro ρ Γ' h hs η
      simp only [WFF.move, sat]
      exact (sat_raise _ _ η).trans (ih h.down hs η)

/-- ⭐**`□`'s environment at an open layer's own world** reads as the environment itself, along
    `□`-elimination's map. -/
theorem Env.Agree.push_drop (Γ : Ctx) (η : Env M) (d : ℕ) :
    Env.Agree Γ.push (η.push Γ.focus (η.world (Γ.focus + d))) (η.pull (dropMap Γ.focus d)) := by
  refine ⟨fun i hi => ?_, fun r _ ⟨T, hT⟩ => ?_⟩
  · simp only [Env.push, Env.pull]
    by_cases h : i ≤ Γ.focus
    · rw [if_pos h, dropMap_le h]
    · obtain rfl : i = Γ.focus + 1 := by
        have : i ≤ Γ.focus + 1 := hi
        omega
      rw [if_neg h, dropMap_succ]
  · have h : r.layer ≤ Γ.focus := by
      rw [Ctx.push_layers] at hT
      rcases hT with hT | hT
      · exact (Stack.decl_push Γ.wf hT).1
      · exact (Stack.wit_root_push Γ.wf hT).1
    simp only [Env.push, Env.pull]
    rw [if_pos h, dropMap_le h]

end V13
