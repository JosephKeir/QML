import QML.QML_v13_Cut

/-!
# QML v13 — formulas at the layers up to the focus, and their size

For the truth lemma.  Under K's edges nothing at the focus reads a layer above it, so a formula
restricts to the truncated context (`WFF.restrict`), and weakening the restriction back gives the
formula (`WFF.restrict_mono`).  The truth lemma uses this at `⇑`, whose body sits below the top of
its stack.  It is by induction on the formula's size, which weakening and restriction keep, and
which instantiation does not increase (`WFF.size_inst`).
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Truncation under the formers -/

theorem Ctx.trunc_modifyFocus_le (Γ : Ctx) (g : Layer → Layer) :
    (Γ.modifyFocus g).trunc.Le (Γ.trunc.modifyFocus g) := by
  refine ⟨rfl, ?_⟩
  change Stack.Le ((Stack.modifyAt g Γ.layers Γ.focus).take (Γ.focus + 1))
    (Stack.modifyAt g (Γ.layers.take (Γ.focus + 1)) Γ.focus)
  rw [Stack.take_modifyAt g _ (Nat.lt_succ_self _)]
  exact Stack.Le.refl _

theorem Ctx.trunc_bind_le (Γ : Ctx) (d : ℕ) (T : VarType) :
    (Γ.bind d T).trunc.Le (Γ.trunc.bind d T) :=
  Γ.trunc_modifyFocus_le _

theorem Ctx.trunc_openW_le (Γ : Ctx) (y : VarSymb) : (Γ.openW y).trunc.Le (Γ.trunc.openW y) :=
  Γ.trunc_modifyFocus_le _

theorem Ctx.trunc_down_le (Γ : Ctx) : Γ.down.trunc.Le Γ.trunc.down :=
  ⟨rfl, Stack.take_le_take _ (by change Γ.focus - 1 + 1 ≤ Γ.focus + 1; omega)⟩

theorem Ctx.wit_trunc [ModalSys.KEdges] {Γ : Ctx} {y : VarSymb} {X : VarType}
    (hy : Γ.wit y = some X) : Γ.trunc.wit y = some X := by
  obtain ⟨hl, hr⟩ := Ctx.wit_iff.mp hy
  exact Ctx.wit_iff.mpr ⟨hl, Stack.wit_take hr (Int.le_of_eq hl)⟩

/-! ## Restriction -/

/-- Relation applications at the layers up to the focus. -/
def Rel.restrict [ModalSys.KEdges] {Γ : Ctx} : {n : ℕ} → Rel σ Γ n → Rel σ Γ.trunc n
  | _, .R r => .R r
  | _, .eval ρ t => .eval (Rel.restrict ρ) (Term.restrict t)

/-- ⭐**A formula at the layers up to the focus** (K's edges: no formula reads a layer above its
    own). -/
def WFF.restrict [ModalSys.KEdges] : {Γ : Ctx} → {d : ℕ} → WFF σ Γ d → WFF σ Γ.trunc d
  | _, _, .atom ρ => .atom (Rel.restrict ρ)
  | _, _, .eq s t => .eq (Term.restrict s) (Term.restrict t)
  | _, _, .top => .top
  | _, _, .bot => .bot
  | _, _, .and φ ψ => .and (WFF.restrict φ) (WFF.restrict ψ)
  | _, _, .or φ ψ => .or (WFF.restrict φ) (WFF.restrict ψ)
  | _, _, .imp φ ψ => .imp (WFF.restrict φ) (WFF.restrict ψ)
  | Γ, d, .all T φ => .all T (WFF.mono (Γ.trunc_bind_le d T) (WFF.restrict φ))
  | Γ, d, .ex T φ => .ex T (WFF.mono (Γ.trunc_bind_le d T) (WFF.restrict φ))
  | Γ, _, .box φ => .box (WFF.mono Γ.push_le_trunc φ)
  | Γ, _, .optx y hy φ =>
      .optx y (hy.imp fun _ h => Ctx.wit_trunc h)
        (WFF.mono (Γ.trunc_openW_le y) (WFF.restrict φ))
  | Γ, _, .up hh φ => .up hh (WFF.mono Γ.trunc_down_le (WFF.restrict φ))

theorem Rel.restrict_mono [ModalSys.KEdges] {Γ : Ctx} :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.mono Γ.trunc_le (Rel.restrict ρ) = ρ
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.restrict, Rel.mono, Rel.restrict_mono ρ, Term.restrict_mono t]

/-- ⭐**A restricted formula, weakened back, is the formula.** -/
theorem WFF.restrict_mono [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    WFF.mono Γ.trunc_le (WFF.restrict φ) = φ := by
  induction φ with
  | atom ρ => simp only [WFF.restrict, WFF.mono, Rel.restrict_mono]
  | eq s t => simp only [WFF.restrict, WFF.mono, Term.restrict_mono]
  | top => rfl
  | bot => rfl
  | and φ ψ ihφ ihψ => simp only [WFF.restrict, WFF.mono, ihφ, ihψ]
  | or φ ψ ihφ ihψ => simp only [WFF.restrict, WFF.mono, ihφ, ihψ]
  | imp φ ψ ihφ ihψ => simp only [WFF.restrict, WFF.mono, ihφ, ihψ]
  | all T φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]
  | ex T φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]
  | box φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, WFF.mono_self]
  | optx y hy φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]
  | up hh φ ih => simp only [WFF.restrict, WFF.mono, WFF.mono_mono, ih]

/-! ## Size -/

/-- A formula's size. -/
def WFF.size : {Γ : Ctx} → {d : ℕ} → WFF σ Γ d → ℕ
  | _, _, .atom _ => 0
  | _, _, .eq _ _ => 0
  | _, _, .top => 0
  | _, _, .bot => 0
  | _, _, .and φ ψ => φ.size + ψ.size + 1
  | _, _, .or φ ψ => φ.size + ψ.size + 1
  | _, _, .imp φ ψ => φ.size + ψ.size + 1
  | _, _, .all _ φ => φ.size + 1
  | _, _, .ex _ φ => φ.size + 1
  | _, _, .box φ => φ.size + 1
  | _, _, .optx _ _ φ => φ.size + 1
  | _, _, .up _ φ => φ.size + 1

theorem WFF.size_mono {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ {Γ' : Ctx} (h : Γ.Le Γ'), (WFF.mono h φ).size = φ.size := by
  induction φ with
  | atom _ => intros; rfl
  | eq _ _ => intros; rfl
  | top => intros; rfl
  | bot => intros; rfl
  | and _ _ ih₁ ih₂ => intros; simp only [WFF.mono, WFF.size, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => intros; simp only [WFF.mono, WFF.size, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => intros; simp only [WFF.mono, WFF.size, ih₁, ih₂]
  | all _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | ex _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | box _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | optx _ _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]
  | up _ _ ih => intros; simp only [WFF.mono, WFF.size, ih]

theorem WFF.size_restrict [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    (WFF.restrict φ).size = φ.size := by
  rw [← WFF.size_mono (WFF.restrict φ) Γ.trunc_le, WFF.restrict_mono]

/-- ⭐**Substitution does not increase a formula's size** (`◇⁰` may be dropped). -/
theorem WFF.size_subst [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ (θ : Subst σ) {Δ : Ctx} {d' : ℕ} (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
      (hs : Γ.layers.BndBelow d) (ht : Δ.layers.BndBelow d'),
      (WFF.subst θ hf hθ hs ht φ).size ≤ φ.size := by
  induction φ with
  | atom _ => intros; exact Nat.le_refl _
  | eq _ _ => intros; exact Nat.le_refl _
  | top => intros; exact Nat.le_refl _
  | bot => intros; exact Nat.le_refl _
  | and _ _ ih₁ ih₂ =>
      intro θ Δ d' hf hθ hs ht
      simp only [WFF.subst, WFF.size]
      exact Nat.succ_le_succ (Nat.add_le_add (ih₁ _ _ _ _ _) (ih₂ _ _ _ _ _))
  | or _ _ ih₁ ih₂ =>
      intro θ Δ d' hf hθ hs ht
      simp only [WFF.subst, WFF.size]
      exact Nat.succ_le_succ (Nat.add_le_add (ih₁ _ _ _ _ _) (ih₂ _ _ _ _ _))
  | imp _ _ ih₁ ih₂ =>
      intro θ Δ d' hf hθ hs ht
      simp only [WFF.subst, WFF.size]
      exact Nat.succ_le_succ (Nat.add_le_add (ih₁ _ _ _ _ _) (ih₂ _ _ _ _ _))
  | all _ _ ih =>
      intro θ Δ d' hf hθ hs ht
      simp only [WFF.subst, WFF.size]
      exact Nat.succ_le_succ (ih _ _ _ _ _)
  | ex _ _ ih =>
      intro θ Δ d' hf hθ hs ht
      simp only [WFF.subst, WFF.size]
      exact Nat.succ_le_succ (ih _ _ _ _ _)
  | box _ ih =>
      intro θ Δ d' hf hθ hs ht
      simp only [WFF.subst, WFF.size]
      exact Nat.succ_le_succ (ih _ _ _ _ _)
  | optx y hy φ ih =>
      intro θ Δ d' hf hθ hs ht
      rw [WFF.subst]
      split
      · exact Nat.succ_le_succ (ih _ _ _ _ _)
      · exact Nat.succ_le_succ (ih _ _ _ _ _)
      · exact Nat.le_succ_of_le (ih _ _ _ _ _)
      · exact Nat.zero_le _
      · rename_i he
        exact False.elim (hy.elim fun X hX => by
          have hw := hθ.fitsW_wit hf hX
          rw [he] at hw
          exact hw)
  | up _ _ ih =>
      intro θ Δ d' hf hθ hs ht
      simp only [WFF.subst, WFF.size]
      exact Nat.succ_le_succ (ih _ _ _ _ _)

theorem WFF.size_inst [ModalSys.KEdges] {Γ : Ctx} {T : VarType} (hw : Γ.Wf)
    (φ : WFF σ (Γ.bind 0 T) 1) (t : Term σ Γ T) : (WFF.inst hw.2 hw.1 φ t).size ≤ φ.size :=
  WFF.size_subst φ _ _ _ _ _

/-! ## Instantiation, weakened -/

theorem Rel.subst_mono_both [ModalSys.KEdges] (θ : Subst σ) {Γ Γ' Δ Δ' : Ctx}
    (hA : Γ.Le Γ') (hB : Δ.Le Δ') (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers)
    (hf' : Γ'.focus = Δ'.focus) (hθ' : θ.Ok Γ'.layers Δ'.layers) :
    {n : ℕ} → (ρ : Rel σ Γ n) →
      Rel.mono hB (Rel.subst θ hf hθ ρ) = Rel.subst θ hf' hθ' (Rel.mono hA ρ)
  | _, .R _ => rfl
  | _, .eval ρ t => by
      simp only [Rel.subst, Rel.mono, Rel.subst_mono_both θ hA hB hf hθ hf' hθ' ρ,
        Term.subst_mono_both θ hA hB hf hθ hf' hθ' t]

/-- ⭐**Substituting a formula, then weakening the target, is substituting the weakened formula**
    into the larger target (both sides grown alike). -/
theorem WFF.subst_mono_both [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ (θ : Subst σ) {Γ' Δ Δ' : Ctx} {d' : ℕ} (hA : Γ.Le Γ') (hB : Δ.Le Δ')
      (hf : Γ.focus = Δ.focus) (hθ : θ.Ok Γ.layers Δ.layers) (hs : Γ.layers.BndBelow d)
      (ht : Δ.layers.BndBelow d') (hf' : Γ'.focus = Δ'.focus) (hθ' : θ.Ok Γ'.layers Δ'.layers)
      (hs' : Γ'.layers.BndBelow d) (ht' : Δ'.layers.BndBelow d'),
      WFF.mono hB (WFF.subst θ hf hθ hs ht φ) = WFF.subst θ hf' hθ' hs' ht' (WFF.mono hA φ) := by
  induction φ with
  | atom ρ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [Rel.subst_mono_both θ hA hB hf hθ hf' hθ']
  | eq s t =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [Term.subst_mono_both θ hA hB hf hθ hf' hθ', Term.subst_mono_both θ hA hB hf hθ hf' hθ']
  | top => intros; rfl
  | bot => intros; rfl
  | and φ ψ ihφ ihψ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ hA hB hf hθ hs ht hf' hθ' hs' ht', ihψ θ hA hB hf hθ hs ht hf' hθ' hs' ht']
  | or φ ψ ihφ ihψ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ hA hB hf hθ hs ht hf' hθ' hs' ht', ihψ θ hA hB hf hθ hs ht hf' hθ' hs' ht']
  | imp φ ψ ihφ ihψ =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      rw [ihφ θ hA hB hf hθ hs ht hf' hθ' hs' ht', ihψ θ hA hB hf hθ hs ht hf' hθ' hs' ht']
  | @all Γ₀ d₀ T φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      have e : θ.under Γ'.focus d₀ d' = θ.under Γ₀.focus d₀ d' :=
        congrArg (θ.under · d₀ d') hA.focus.symm
      simp only [e]
      exact ih _ (hA.bind _ T) (hB.bind d' T) _ _ _ _ _ _ _ _
  | @ex Γ₀ d₀ T φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      have e : θ.under Γ'.focus d₀ d' = θ.under Γ₀.focus d₀ d' :=
        congrArg (θ.under · d₀ d') hA.focus.symm
      simp only [e]
      exact ih _ (hA.bind _ T) (hB.bind d' T) _ _ _ _ _ _ _ _
  | box φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ hA.push hB.push _ _ _ _ _ _ _ _
  | optx y hy φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.mono]
      rw [WFF.subst, WFF.subst]
      split
      · simp only [WFF.mono]
        congr 1
        exact ih _ (hA.openW _) (hB.openW _) _ _ _ _ _ _ _ _
      · simp only [WFF.mono]
        congr 1
        exact ih _ (hA.openW _) (hB.openW _) _ _ _ _ _ _ _ _
      · exact ih _ (hA.openW _) hB _ _ _ _ _ _ _ _
      · rfl
      · rename_i he
        exact False.elim (hy.elim fun X hX => by
          have hw := hθ.fitsW_wit hf hX
          rw [he] at hw
          exact hw)
  | up hh φ ih =>
      intro θ Γ' Δ Δ' d' hA hB hf hθ hs ht hf' hθ' hs' ht'
      simp only [WFF.subst, WFF.mono]
      congr 1
      exact ih _ hA.down hB.down _ _ _ _ _ _ _ _

/-- A term entry's term, in any larger target. -/
theorem SubE.toTerm_tm [ModalSys.KEdges] {Δ₀ Δ : Ctx} {U : VarType} (t : Term σ Δ₀ U)
    (hle : Δ₀.Le Δ) : ∀ h : (SubE.tm Δ₀ U t).Fits Δ.layers Δ.focus U,
      (SubE.tm Δ₀ U t).toTerm Δ U h = Term.mono hle t
  | ⟨_, _⟩ => rfl

/-- ⭐**Instantiation commutes with weakening**, up to provable equivalence (the instantiated term is
    recorded at a different context): both ways. -/
def Proof.inst_mono [ModalSys.KEdges] {Γ Γ' : Ctx} (h : Γ.Le Γ')
    (hw : Γ.Wf) (hw' : Γ'.Wf) {T : VarType}
    (φ : WFF σ (Γ.bind 0 T) 1) (t : Term σ Γ T) :
    Proof σ Γ' [] (.imp (WFF.inst hw'.2 hw'.1 (φ.mono (h.bind 0 T)) (Term.mono h t))
        ((WFF.inst hw.2 hw.1 φ t).mono h)) ×
      Proof σ Γ' [] (.imp ((WFF.inst hw.2 hw.1 φ t).mono h)
        (WFF.inst hw'.2 hw'.1 (φ.mono (h.bind 0 T)) (Term.mono h t))) :=
  have ok : (Subst.inst Γ.focus 0 (.tm Γ.trunc T t.restrict)).Ok (Γ.bind 0 T).layers Γ.layers :=
    Subst.Ok.inst (Stack.Le.refl _) rfl hw.2 hw.1 Γ.wf ⟨rfl, Γ.trunc_at⟩
  have ok₂ : (Subst.inst Γ'.focus 0 (.tm Γ'.trunc T (Term.mono h t).restrict)).Ok
      (Γ'.bind 0 T).layers Γ'.layers :=
    Subst.Ok.inst (Stack.Le.refl _) rfl hw'.2 hw'.1 Γ'.wf ⟨rfl, Γ'.trunc_at⟩
  have hA : Γ.trunc.At Γ'.layers Γ'.focus := ⟨h.focus, by
    rw [← h.focus]; exact h.layers.take _⟩
  have ok₁ : (Subst.inst Γ'.focus 0 (.tm Γ.trunc T t.restrict)).Ok
      (Γ'.bind 0 T).layers Γ'.layers :=
    Subst.Ok.inst (Stack.Le.refl _) rfl hw'.2 hw'.1 Γ'.wf ⟨rfl, hA⟩
  have e : (WFF.inst hw.2 hw.1 φ t).mono h =
      WFF.subst (Subst.inst Γ'.focus 0 (.tm Γ.trunc T t.restrict)) (Γ := Γ'.bind 0 T) (Δ := Γ') rfl
        ok₁ (hw'.1.bindAt _ T) hw'.1 (φ.mono (h.bind 0 T)) := by
    have e' : (Subst.inst Γ.focus 0 (.tm Γ.trunc T t.restrict) : Subst σ) =
        Subst.inst Γ'.focus 0 (.tm Γ.trunc T t.restrict) := by rw [h.focus]
    have ok₀ := ok
    rw [e'] at ok₀
    refine Eq.trans ?_ (WFF.subst_mono_both φ _ (h.bind 0 T) h rfl ok₀ (hw.1.bindAt _ T) hw.1 rfl
      ok₁ (hw'.1.bindAt _ T) hw'.1)
    unfold WFF.inst
    simp only [e']
  have m : (Term.mono h t).restrict.mono Γ'.trunc_le = Term.mono h t := Term.restrict_mono _
  have f₁ : (SubE.tm Γ'.trunc T (Term.mono h t).restrict : SubE σ).Fits Γ'.trunc.layers
      Γ'.trunc.focus T := ⟨rfl, rfl, by
    change Stack.Le (Γ'.layers.take (Γ'.focus + 1))
      ((Γ'.layers.take (Γ'.focus + 1)).take (Γ'.focus + 1))
    rw [List.take_take, Nat.min_self]; exact Stack.Le.refl _⟩
  have f₂ : (SubE.tm Γ.trunc T t.restrict : SubE σ).Fits Γ'.trunc.layers Γ'.trunc.focus T :=
    ⟨rfl, hA.mono (Stack.leTo_take (Nat.lt_succ_self _))⟩
  have R : SubstRel [⟨Γ'.trunc, WFF.eqH T (SubE.toTerm Γ'.trunc _ T f₁)
        (SubE.toTerm Γ'.trunc _ T f₂)⟩] Γ'.layers
      (Subst.inst Γ'.focus 0 (.tm Γ'.trunc T (Term.mono h t).restrict))
      (Subst.inst Γ'.focus 0 (.tm Γ.trunc T t.restrict)) (Γ'.bind 0 T).layers :=
    { decl := fun r U hd =>
        if hr : r = ⟨Γ'.focus, .bnd 0⟩ then by
          subst hr
          rw [Ctx.bind_layers, Stack.decl_bindAt_self Γ'.wf] at hd
          cases hd
          simp only [Subst.inst, if_true]
          exact .fact 0 Γ'.trunc rfl (Stack.Le.refl _) f₁ f₂ rfl
        else .refl (by simp only [Subst.inst, if_neg hr])
      wroot := fun r X hX => by
        have hr : r ≠ ⟨Γ'.focus, .bnd 0⟩ := by
          rintro rfl
          simp [Stack.wit] at hX
        simp only [Subst.inst, if_neg hr]
      opened := fun y X ho _ => .refl (by
        rw [Ctx.bind_layers, Stack.isOpened_bindAt] at ho
        obtain ⟨X', hX'⟩ := hw'.2 y ho
        have hr : y.rt ≠ ⟨Γ'.focus, .bnd 0⟩ := fun h => absurd (hw'.1.lt_of_wit hX' h) (lt_irrefl 0)
        exact Subst.at_congr y (by simp only [Subst.inst, if_neg hr])) }
  have S₀ : Supply ([] : List (Hyp σ)) Γ'.layers [] := fun _ _ hi _ => False.elim (by cases hi)
  have p := Proof.leib (hw'.1.bindAt Γ'.focus T) (φ.mono (h.bind 0 T)) _ _ Γ' rfl ok₂ ok₁ hw' _ []
    (fun h hm => by rw [List.mem_singleton.mp hm]; exact Stack.take_le _ _)
    (fun h hm => by cases hm) R
    (S₀.cons _ fun _ => Proof.cast (by
        unfold Hyp.grow
        rw [WFF.eqH_mono]
        rw [SubE.toTerm_tm _ (Ctx.Le.refl _), SubE.toTerm_tm _ (Δ := Γ'.trunc) ⟨hA.1, hA.2⟩,
          Term.mono_self, m, Term.mono_mono]
        refine congrArg (WFF.eqH T _) ?_
        conv => lhs; rw [← Term.restrict_mono t]
        rw [Term.mono_mono])
      (Proof.eqH_refl T (Term.mono h t)))
  (Proof.cast (by rw [e]; rfl) p.1, Proof.cast (by rw [e]; rfl) p.2)

end V13
