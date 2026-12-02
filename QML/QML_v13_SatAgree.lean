import QML.QML_v13_Sat
import QML.QML_v13_Subst

/-!
# QML v13 — agreement and weakening for satisfaction

What a formula at a context reads of an environment (K's edges): the worlds up to the focus, and
the objects of the context's roots at layers up to the focus.  Environments that agree there
(`Env.Agree`) give the same objects (`Env.get_agree`), the same values (`Term.interp_agree`) and
the same satisfaction (`sat_agree`).  This is what `□`-introduction (the pushed environment keeps
the hypotheses), `□`-elimination (the open layer's world is a successor) and the eigenvariable
rules (a fresh root is read by nothing else) rest on.

Weakening a formula changes nothing (`sat_mono`): satisfaction reads the focus, not the context.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Agreement -/

/-- ⭐**Two environments agree on a context**: the same worlds up to the focus, the same objects
    for the context's roots at layers up to the focus. -/
structure Env.Agree (Γ : Ctx) (η η' : Env M) : Prop where
  world : ∀ i, i ≤ Γ.focus → η.world i = η'.world i
  root : ∀ r : Root, r.layer ≤ Γ.focus →
    (∃ T, Γ.layers.decl r = some T ∨ Γ.layers.wit (.root r) = some T) → η.root r = η'.root r

namespace Env.Agree

variable {Γ : Ctx} {η η' : Env M}

theorem symm (h : Env.Agree Γ η η') : Env.Agree Γ η' η :=
  ⟨fun i hi => (h.world i hi).symm, fun r hr ht => (h.root r hr ht).symm⟩

theorem down (h : Env.Agree Γ η η') : Env.Agree Γ.down η η' :=
  ⟨fun i hi => h.world i (by simp only [Ctx.down] at hi; omega),
    fun r hr ht => h.root r (by simp only [Ctx.down] at hr; omega) ht⟩

theorem openW (h : Env.Agree Γ η η') (y : VarSymb) : Env.Agree (Γ.openW y) η η' :=
  ⟨h.world, fun r hr ⟨T, hT⟩ => h.root r hr ⟨T, by
    rwa [Ctx.openW_layers, Stack.decl_openAt, Stack.wit_root_openAt] at hT⟩⟩

theorem push (h : Env.Agree Γ η η') (v : M.frame.W) :
    Env.Agree Γ.push (η.push Γ.focus v) (η'.push Γ.focus v) := by
  refine ⟨fun i hi => ?_, fun r hr ⟨T, hT⟩ => ?_⟩
  · simp only [Env.push]
    split_ifs with h'
    · exact h.world i h'
    · rfl
  · rw [Ctx.push_layers] at hT
    rcases hT with hT | hT
    · obtain ⟨hl, hd⟩ := Stack.decl_push Γ.wf hT
      simp only [Env.push, if_pos hl]
      exact h.root r hl ⟨T, Or.inl hd⟩
    · obtain ⟨hl, hw⟩ := Stack.wit_root_push Γ.wf hT
      simp only [Env.push, if_pos hl]
      exact h.root r hl ⟨T, Or.inr hw⟩

theorem set (h : Env.Agree Γ η η') (d : ℕ) (T : VarType) (o : M.frame.Obj) :
    Env.Agree (Γ.bind d T) (η.set ⟨Γ.focus, .bnd d⟩ o) (η'.set ⟨Γ.focus, .bnd d⟩ o) := by
  refine ⟨h.world, fun r hr ⟨U, hU⟩ => ?_⟩
  simp only [Env.set]
  split_ifs with hr'
  · rfl
  · refine h.root r hr ⟨U, ?_⟩
    rwa [Ctx.bind_layers, Stack.decl_bindAt_ne hr', Stack.wit_root_bindAt] at hU

end Env.Agree

/-- ⭐**Agreeing environments give the same objects** at the context's typed addresses up to the
    focus (K's edges). -/
theorem Env.get_agree [ModalSys.KEdges] {Γ : Ctx} {η η' : Env M} (h : Env.Agree Γ η η') :
    ∀ v : VarSymb, (∃ T, Γ.layers.ref v = some T ∨ Γ.layers.wit v = some T) →
      v.layer ≤ Γ.focus → η.get v = η'.get v
  | .root r, ⟨T, hT⟩, hl => by
      have hl' : r.layer ≤ Γ.focus := by simp only [VarSymb.layer] at hl; omega
      refine h.root r hl' ⟨T, ?_⟩
      rcases hT with hT | hT
      · rcases Stack.ref_root hT with hd | ⟨hw, -⟩
        · exact Or.inl hd
        · exact Or.inr hw
      · exact Or.inr hT
  | .step u s, ⟨T, hT⟩, hl => by
      have key : ∃ U, Γ.layers.ref u = some U ∧ 0 ≤ s.levels ∧
          (Γ.layers.layerAt (u.layer + s.levels)).isSome := by
        rcases hT with hT | hT
        · obtain ⟨U, hU, hs, hk, -⟩ := Stack.ref_step_iff.mp hT
          exact ⟨U, hU, VarType.levels_kEdges hs, hk⟩
        · obtain ⟨-, hk, A, hA, hs⟩ := Stack.wit_step_iff.mp hT
          exact ⟨_, hA, VarType.levels_kEdges hs, hk⟩
      obtain ⟨U, hU, h0, hk⟩ := key
      have hk' := (Stack.layerAt_isSome hk).1
      rw [VarSymb.layer_step] at hl
      rw [Env.get_step, Env.get_step, Env.get_agree h u ⟨U, Or.inl hU⟩ (by omega),
        h.world _ (by rw [VarSymb.layer_step]; omega)]

/-- Objects of a world and type, as objects. -/
theorem Frame.forall_dom {F : Frame.{u} σ} {w : F.W} {T : VarType} {P : F.Obj → Prop} :
    (∀ x : F.Dom T w, P ⟨w, T, x⟩) ↔ ∀ o : F.Obj, o.1 = w → o.2.1 = T → P o := by
  constructor
  · rintro h ⟨w', T', x⟩ rfl rfl
    exact h x
  · exact fun h x => h _ rfl rfl

theorem Frame.exists_dom {F : Frame.{u} σ} {w : F.W} {T : VarType} {P : F.Obj → Prop} :
    (∃ x : F.Dom T w, P ⟨w, T, x⟩) ↔ ∃ o : F.Obj, o.1 = w ∧ o.2.1 = T ∧ P o := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨_, rfl, rfl, hx⟩
  · rintro ⟨⟨w', T', x⟩, rfl, rfl, hx⟩
    exact ⟨x, hx⟩

mutual
  /-- Agreeing environments give the same functions. -/
  theorem Func.interp_agree [ModalSys.KEdges] {Γ : Ctx} {η η' : Env M} (h : Env.Agree Γ η η') :
      {n : ℕ} → (g : Func σ Γ n) → Func.interp η g = Func.interp η' g
    | _, .F f => by simp only [Func.interp]; rw [h.world _ le_rfl]
    | _, .eval g t => by
        simp only [Func.interp, Func.interp_agree h g, Term.interp_agree h t]

  /-- ⭐**Agreeing environments give the same values.** -/
  theorem Term.interp_agree [ModalSys.KEdges] {Γ : Ctx} {η η' : Env M}
      (h : Env.Agree Γ η η') : {T : VarType} → (t : Term σ Γ T) → Term.interp η t = Term.interp η' t
    | _, .var v hv => by
        obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hv
        exact Env.get_agree h v ⟨_, Or.inl hr⟩ (le_of_eq hl)
    | _, .func f => by simp only [Term.interp, Func.interp_agree h f]
    | _, .unit => by simp only [Term.interp]; rw [h.world _ le_rfl]
    | _, .pair s t => by simp only [Term.interp, Term.interp_agree h s, Term.interp_agree h t]
    | _, .boxtm t => by
        have ih : ∀ v, Term.interp (η.push Γ.focus v) t = Term.interp (η'.push Γ.focus v) t :=
          fun v => Term.interp_agree (h.push v) t
        simp only [Term.interp, ih]
        rw [h.world _ le_rfl]
    | _, .diatm x hx t => by
        have ih : ∀ v, Term.interp (η.push Γ.focus v) t = Term.interp (η'.push Γ.focus v) t :=
          fun v => Term.interp_agree ((h.push v).openW _) t
        obtain ⟨X, hX⟩ := hx
        obtain ⟨hl, hr⟩ := Ctx.ty_iff.mp hX
        simp only [Term.interp, ih]
        rw [Env.get_agree h x ⟨_, Or.inl hr⟩ (le_of_eq hl), h.world _ le_rfl]
end

theorem Rel.interp_agree [ModalSys.KEdges] {Γ : Ctx} {η η' : Env M} (h : Env.Agree Γ η η') :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.interp η ρ = Rel.interp η' ρ
  | _, .R r => by simp only [Rel.interp]; rw [h.world _ le_rfl]
  | _, .eval ρ t => by simp only [Rel.interp, Rel.interp_agree h ρ, Term.interp_agree h t]

/-- ⭐**Agreeing environments satisfy the same formulas.** -/
theorem sat_agree [ModalSys.KEdges] {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ {η η' : Env M}, Env.Agree Γ η η' → (sat η φ ↔ sat η' φ) := by
  induction φ with
  | atom ρ => intro η η' h; simp only [sat, Rel.interp_agree h ρ]
  | eq s t => intro η η' h; simp only [sat, Term.interp_agree h s, Term.interp_agree h t]
  | top => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | and φ ψ ihφ ihψ => intro η η' h; exact and_congr (ihφ h) (ihψ h)
  | or φ ψ ihφ ihψ => intro η η' h; exact or_congr (ihφ h) (ihψ h)
  | imp φ ψ ihφ ihψ => intro η η' h; exact imp_congr (ihφ h) (ihψ h)
  | @all Γ d T φ ih =>
      intro η η' h
      simp only [sat]
      rw [Frame.forall_dom (P := fun o => sat (η.set ⟨Γ.focus, .bnd d⟩ o) φ),
        Frame.forall_dom (P := fun o => sat (η'.set ⟨Γ.focus, .bnd d⟩ o) φ), h.world _ le_rfl]
      exact forall_congr' fun o => imp_congr_right fun _ => imp_congr_right fun _ =>
        ih (h.set d T o)
  | @ex Γ d T φ ih =>
      intro η η' h
      simp only [sat]
      rw [Frame.exists_dom (P := fun o => sat (η.set ⟨Γ.focus, .bnd d⟩ o) φ),
        Frame.exists_dom (P := fun o => sat (η'.set ⟨Γ.focus, .bnd d⟩ o) φ), h.world _ le_rfl]
      exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ =>
        ih (h.set d T o)
  | @box Γ d φ ih =>
      intro η η' h
      simp only [sat]
      rw [h.world _ le_rfl]
      exact forall_congr' fun v => imp_congr_right fun _ => ih (h.push v)
  | @optx Γ d y hy φ ih =>
      intro η η' h
      obtain ⟨X, hX⟩ := hy
      obtain ⟨hl, hw⟩ := Ctx.wit_iff.mp hX
      simp only [sat]
      rw [Env.get_agree h y ⟨_, Or.inr hw⟩ (le_of_eq hl)]
      exact and_congr_right fun _ => ih (h.openW y)
  | up hh φ ih => intro η η' h; exact ih h.down

/-! ## Weakening -/

mutual
  theorem Func.interp_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') (η : Env M) :
      {n : ℕ} → (g : Func σ Γ n) → Func.interp η (Func.mono h g) = Func.interp η g
    | _, .F f => by simp only [Func.mono, Func.interp]; rw [h.focus]
    | _, .eval g t => by
        simp only [Func.mono, Func.interp, Func.interp_mono h η g, Term.interp_mono h η t]

  /-- ⭐**A weakened term has the same value.** -/
  theorem Term.interp_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') (η : Env M) :
      {T : VarType} → (t : Term σ Γ T) → Term.interp η (Term.mono h t) = Term.interp η t
    | _, .var v hv => rfl
    | _, .func f => by simp only [Term.mono, Term.interp, Func.interp_mono h η f]
    | _, .unit => by simp only [Term.mono, Term.interp]; rw [h.focus]
    | _, .pair s t => by
        simp only [Term.mono, Term.interp, Term.interp_mono h η s, Term.interp_mono h η t]
    | _, .boxtm t => by
        have ih : ∀ v, Term.interp (η.push Γ'.focus v) (Term.mono h.push t) =
            Term.interp (η.push Γ.focus v) t := fun v => by
          rw [← h.focus]; exact Term.interp_mono h.push _ t
        simp only [Term.mono, Term.interp, ih]
        rw [h.focus]
    | _, .diatm x hx t => by
        have ih : ∀ v, Term.interp (η.push Γ'.focus v) (Term.mono (h.push.openW _) t) =
            Term.interp (η.push Γ.focus v) t := fun v => by
          rw [← h.focus]; exact Term.interp_mono (h.push.openW _) _ t
        simp only [Term.mono, Term.interp, ih]
        rw [h.focus]
end

theorem Rel.interp_mono {Γ Γ' : Ctx} (h : Γ.Le Γ') (η : Env M) :
    {n : ℕ} → (ρ : Rel σ Γ n) → Rel.interp η (Rel.mono h ρ) = Rel.interp η ρ
  | _, .R r => by simp only [Rel.mono, Rel.interp]; rw [h.focus]
  | _, .eval ρ t => by
      simp only [Rel.mono, Rel.interp, Rel.interp_mono h η ρ, Term.interp_mono h η t]

/-- ⭐**A weakened formula is satisfied where the formula is.** -/
theorem sat_mono {Γ : Ctx} {d : ℕ} (φ : WFF σ Γ d) :
    ∀ {Γ' : Ctx} (h : Γ.Le Γ') (η : Env M), sat η (φ.mono h) ↔ sat η φ := by
  induction φ with
  | atom ρ => intro Γ' h η; simp only [WFF.mono, sat, Rel.interp_mono]
  | eq s t => intro Γ' h η; simp only [WFF.mono, sat, Term.interp_mono]
  | top => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | and φ ψ ihφ ihψ => intro Γ' h η; exact and_congr (ihφ _ η) (ihψ _ η)
  | or φ ψ ihφ ihψ => intro Γ' h η; exact or_congr (ihφ _ η) (ihψ _ η)
  | imp φ ψ ihφ ihψ => intro Γ' h η; exact imp_congr (ihφ _ η) (ihψ _ η)
  | all T φ ih =>
      intro Γ' h η
      simp only [WFF.mono, sat, ih]
      rw [h.focus]
  | ex T φ ih =>
      intro Γ' h η
      simp only [WFF.mono, sat, ih]
      rw [h.focus]
  | box φ ih =>
      intro Γ' h η
      simp only [WFF.mono, sat, ih]
      rw [h.focus]
  | optx y hy φ ih => intro Γ' h η; simp only [WFF.mono, sat, ih]
  | up hh φ ih => intro Γ' h η; simp only [WFF.mono, sat, ih]

end V13
