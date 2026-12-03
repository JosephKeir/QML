import QML.QML_v13_Proof
import QML.QML_v13_SemEqH

/-!
# QML v13 — soundness of the stacked natural deduction

⭐`Proof.sound`: in a structure where every term has a value (`Model.Full`), every environment
that fits the judgment's stack and satisfies its hypotheses satisfies its conclusion.
Every model is such a structure (`Model.full`), so ⭐`Proof.sound_model` needs no assumption.
The hypotheses' contexts lie within the stack (`HypsIn`), which every rule keeps, since stacks
only grow from a conclusion
to its premises.

The modal cases rest on agreement (`QML_v13_SatAgree`):
* `□`-introduction: the pushed environment keeps every hypothesis, since they lie at or below
  the top;
* `□`-elimination: there is an arrow to the open layer's world, and `□`'s environment at it reads as
  the environment itself, along the rule's layer map (`Env.Agree.push_drop`, `sat_move`);
* the eigenvariable rules: a fresh root is read by no hypothesis;
* D: seriality gives a successor of the top world.

`Model.one` is a model for every choice of axioms, so the calculus is consistent
(`Proof.consistent`).
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-- Agreement below a layer gives agreement on every context focused at or below it. -/
theorem Env.Agree.of_below {Γ' : Ctx} {f : ℕ} {η η' : Env M} (hfoc : Γ'.focus ≤ f)
    (hw : ∀ i, i ≤ f → η.world i = η'.world i)
    (hr : ∀ r : Root, r.layer ≤ f → η.root r = η'.root r) : Env.Agree Γ' η η' :=
  ⟨fun i hi => hw i (le_trans hi hfoc), fun r hl _ => hr r (le_trans hl hfoc)⟩

/-- Setting a root no context's root is changes nothing it reads. -/
theorem Env.Agree.set_fresh {Γ' : Ctx} {η : Env M} {r₀ : Root} (o : M.frame.Obj)
    (hr₀ : ∀ U, Γ'.layers.decl r₀ ≠ some U ∧ Γ'.layers.wit (.root r₀) ≠ some U) :
    Env.Agree Γ' η (η.set r₀ o) := by
  refine ⟨fun _ _ => rfl, fun r _ ⟨U, hU⟩ => ?_⟩
  have hne : r ≠ r₀ := by
    rintro rfl
    rcases hU with hU | hU
    · exact (hr₀ U).1 hU
    · exact (hr₀ U).2 hU
  simp only [Env.set, if_neg hne]

/-- Setting the same root on both sides keeps an agreement. -/
theorem Env.Agree.set_both {Γ' : Ctx} {η η' : Env M} (h : Env.Agree Γ' η η') (r : Root)
    (o : M.frame.Obj) : Env.Agree Γ' (η.set r o) (η'.set r o) := by
  refine ⟨h.world, fun r' hl ht => ?_⟩
  simp only [Env.set]
  split_ifs
  · rfl
  · exact h.root r' hl ht

/-- The next free root of the focus is no root of a context within the stack. -/
theorem Ctx.nextName_fresh_le {Γ Γ' : Ctx} (hle : Γ'.layers.Le Γ.layers) (U : VarType) :
    Γ'.layers.decl ⟨Γ.focus, .free Γ.nextName⟩ ≠ some U ∧
      Γ'.layers.wit (.root ⟨Γ.focus, .free Γ.nextName⟩) ≠ some U :=
  ⟨fun h => (Γ.nextName_fresh (U := U)).1 (hle.decl h),
    fun h => (Γ.nextName_fresh (U := U)).2 (hle.wit _ h)⟩

/-- Nor of a binder's body over the context. -/
theorem Ctx.nextName_fresh_bind (Γ : Ctx) (T : VarType) (U : VarType) :
    (Γ.bind 0 T).layers.decl ⟨Γ.focus, .free Γ.nextName⟩ ≠ some U ∧
      (Γ.bind 0 T).layers.wit (.root ⟨Γ.focus, .free Γ.nextName⟩) ≠ some U := by
  rw [Ctx.bind_layers, Stack.decl_bindAt_ne (by intro h; cases h), Stack.wit_root_bindAt]
  exact Γ.nextName_fresh

/-- A fresh root's environment keeps every hypothesis within the stack. -/
theorem hyps_set_fresh {H : List (Hyp σ)} {Γ : Ctx} (hin : HypsIn H Γ.layers)
    {η : Env M}
    (hH : ∀ h ∈ H, sat η h.2) (o : M.frame.Obj) :
    ∀ h ∈ H, sat (η.set ⟨Γ.focus, .free Γ.nextName⟩ o) h.2 := fun h hm =>
  (sat_agree h.2 (Env.Agree.set_fresh o (Ctx.nextName_fresh_le (hin h hm)))).mp (hH h hm)

/-- A necessary object kept at a later layer has the kept object for value. -/
theorem Term.interp_keepBox {η : Env M} {Δ : Ctx} (hη : η.Fits Δ.layers) {o : VarSymb}
    {A : VarType} {d : ℕ} (h4 : ModalSys.Four = true) (ho : Δ.layers.ref o = some (.VTypeBox A))
    (hl : o.layer + d = Δ.focus) (hd : ModalSys.arr (d + 1) = true)
    {m : M.frame.Nec A (η.world o.layer)} (hm : η.get o = some ⟨_, .VTypeBox A, m⟩)
    (hR : M.frame.R (η.world o.layer) (η.world Δ.focus)) :
    Term.interp η (Term.keepBox o ho hl hd) =
      some ⟨_, .VTypeBox A, M.necEval (M.ops.necDup h4 m) _ hR⟩ := by
  simp only [Term.keepBox, Term.interp]
  refine Model.boxVal_eq _ fun v hv => ?_
  have hfit : (η.push Δ.focus v).Fits Δ.push.layers := by
    rw [Ctx.push_layers]; exact hη.push Δ.wf hv
  rw [Term.interp_eta A hfit, Env.get_push_step (by
      change o.layer + (d + 1) = Δ.focus + 1; omega) (by omega) hm,
    M.stepObj_box m (M.frame.trans h4 hR hv), M.necDup_eval h4 m _ hR v hv]

/-- A possible object kept at a later layer has the kept object for value. -/
theorem Term.interp_keepDia {η : Env M} {Δ : Ctx} (hη : η.Fits Δ.layers) {o : VarSymb}
    {A : VarType} {d : ℕ} (h4 : ModalSys.Four = true) (ho : Δ.layers.ref o = some (.VTypeDia A))
    (hl : o.layer + d = Δ.focus) (hd : ModalSys.arr (d + 1) = true)
    {q : M.frame.Pos A (η.world o.layer)} (hq : η.get o = some ⟨_, .VTypeDia A, q⟩)
    (hR : M.frame.R (η.world o.layer) (η.world Δ.focus)) :
    Term.interp η (Term.keepDia o ho hl hd) =
      some ⟨_, .VTypeDia A, M.necEval (M.ops.posDup h4 q) _ hR⟩ := by
  have hg : ∀ v, (η.push Δ.focus v).get (.step o (.dia (d + 1))) =
      M.stepObj v ⟨_, .VTypeDia A, q⟩ (.dia (d + 1)) := fun v =>
    Env.get_push_step (by change o.layer + (d + 1) = Δ.focus + 1; omega) (by omega) hq v
  simp only [Term.keepDia, Term.interp]
  refine Model.diaVal_eq (M := M) (M.necEval (M.ops.posDup h4 q) _ hR) (fun v => ?_)
    fun v hv => ?_
  · rw [hg, Model.stepObj_dia_isSome]
    exact M.posDup_ext h4 q _ hR v
  · obtain ⟨hRv, hv'⟩ := (M.posDup_ext h4 q _ hR v).mp hv
    have hfit : (η.push Δ.focus v).Fits
        (Δ.push.openW (.step o (.dia (d + 1)))).layers := by
      rw [Ctx.openW_layers, Ctx.push_layers]
      exact (hη.push Δ.wf hRv).openAt (by rw [hg, Model.stepObj_dia_isSome]; exact hv') _
    rw [Term.interp_eta A hfit, hg, M.stepObj_dia_pos q hv', M.posDup_val h4 q _ hR v hv hv']

/-- ⭐**The strong laws hold**: some object of the focus, given to the fresh root, is one that `n`
    comes from. -/
theorem Cover.sound {d : ℕ} {T U : VarType} (c : Cover d T U) {Γ : Ctx} (hw : Γ.layers.OpenOk)
    (h : Γ.focus + d < Γ.layers.length) (n : Term σ (Γ.raise d h) U) {η : Env M}
    (hη : η.Fits Γ.layers) : ∃ x : M.frame.Dom T (η.world Γ.focus),
      sat (η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨_, T, x⟩) (c.fact h n) := by
  obtain ⟨a, ha⟩ := Term.interp_typed M.full (Γ := Γ.raise d h) hη n
  -- in the environment with the fresh root set, `n` has the same value
  have key : ∀ x : M.frame.Dom T (η.world Γ.focus),
      (η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨_, T, x⟩).Fits (Γ.addEntry (.decl T)).layers ∧
      (η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨_, T, x⟩).get (.root ⟨Γ.focus, .free Γ.nextName⟩) =
        some ⟨_, T, x⟩ ∧
      Term.interp (η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨_, T, x⟩)
        (Term.mono (Ctx.raise_le_addEntry h (.decl T)) n) = some ⟨_, U, a⟩ := fun x =>
    ⟨hη.addEntry hw x, by simp [Env.set, Env.get_root], by
      rw [Term.interp_mono, ← ha]
      exact (Term.interp_agree (Env.Agree.set_fresh (Γ' := Γ.raise d h)
        (r₀ := ⟨Γ.focus, .free Γ.nextName⟩) _
        (Ctx.nextName_fresh_le (Γ := Γ) (Stack.Le.refl Γ.layers))) n).symm⟩
  cases c with
  | tBox hT hS A =>
      obtain ⟨m, hm⟩ := M.tBox (w := η.world Γ.focus) hT hS a
      obtain ⟨hfit, hg, hn⟩ := key m
      refine ⟨m, (sat_eqH U (Γ := (Γ.addEntry (.decl (.VTypeBox U))).raise 0
        (Ctx.raise_addEntry_lt h _)) hfit _ _).mpr ?_⟩
      rw [Term.interp_eta _ hfit, hn, Env.get_step, hg, Option.bind_some, ← hm]
      exact M.stepObj_box m (M.frame.refl hT _)
  | tDia hT hS A =>
      obtain ⟨p, hp, hv⟩ := M.tDia (w := η.world Γ.focus) hT hS a
      obtain ⟨hfit, hg, hn⟩ := key p
      have hst : (η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨η.world Γ.focus, .VTypeDia U, p⟩).get
          (.step (.root ⟨Γ.focus, .free Γ.nextName⟩) (.dia 0)) =
            some ⟨η.world Γ.focus, U, a⟩ := by
        rw [Env.get_step, hg, Option.bind_some, ← hv]
        exact M.stepObj_dia_pos p hp
      have hs : ((η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨η.world Γ.focus, .VTypeDia U, p⟩).get
          (.step (.root ⟨Γ.focus, .free Γ.nextName⟩) (.dia 0))).isSome := by rw [hst]; rfl
      have hfit' := hfit.openAt hs Γ.focus
      refine ⟨p, hs, (sat_eqH U (Γ := ((Γ.addEntry (.decl (.VTypeDia U))).raise 0
        (Ctx.raise_addEntry_lt h _)).openW _) hfit' _ _).mpr ?_⟩
      rw [Term.interp_mono, hn]
      exact (Term.interp_eta U hfit' _ _).trans hst
  | fBox h4 hS A =>
      have hR := hη.rel Γ.focus h
      obtain ⟨m, hm⟩ := M.fBox h4 hS hR a
      obtain ⟨hfit, hg, hn⟩ := key m
      refine ⟨m, (sat_eqH (.VTypeBox A) (Γ := (Γ.addEntry (.decl (.VTypeBox A))).raise 1
        (Ctx.raise_addEntry_lt h _)) hfit _ _).mpr ?_⟩
      rw [hn, ← hm]
      exact Term.interp_keepBox (Δ := (Γ.addEntry (.decl (.VTypeBox A))).raise 1
        (Ctx.raise_addEntry_lt h _)) hfit h4 _ _ _ hg hR
  | fDia h4 hS A =>
      have hR := hη.rel Γ.focus h
      obtain ⟨q, hq⟩ := M.fDia h4 hS hR a
      obtain ⟨hfit, hg, hn⟩ := key q
      refine ⟨q, (sat_eqH (.VTypeDia A) (Γ := (Γ.addEntry (.decl (.VTypeDia A))).raise 1
        (Ctx.raise_addEntry_lt h _)) hfit _ _).mpr ?_⟩
      rw [hn, ← hq]
      exact Term.interp_keepDia (Δ := (Γ.addEntry (.decl (.VTypeDia A))).raise 1
        (Ctx.raise_addEntry_lt h _)) hfit h4 _ _ _ hg hR
  | dExt hS =>
      obtain ⟨p, v, hv⟩ := M.someExt hS (η.world Γ.focus)
      obtain ⟨-, hg, -⟩ := key p
      refine ⟨p, fun hno => hno v (M.posExt_R p hv) ⟨?_, trivial⟩⟩
      have h1 := Env.get_push_step (f := Γ.focus) (e := .root ⟨Γ.focus, .free Γ.nextName⟩)
        (s := .dia 1) rfl (le_refl Γ.focus) hg v
      exact (congrArg Option.isSome h1).trans ((Model.stepObj_dia_isSome p).mpr hv)

/-- ⭐**Soundness** (K, D, T and 4, with `◇⁰` and `⇑`). -/
theorem Proof.sound (hM : M.Full) {Γ : Ctx} {H : List (Hyp σ)}
    {φ : WFF σ Γ 0} (p : Proof σ Γ H φ) :
    ∀ η : Env M, η.Fits Γ.layers → HypsIn H Γ.layers → (∀ h ∈ H, sat η h.2) → sat η φ := by
  induction p with
  | ax hm h =>
      intro η _ _ hH
      exact (sat_mono _ h η).mpr (hH _ hm)
  | top_intro => intros; trivial
  | bot_elim hl φ _ ih =>
      intro η hη hin hH
      exact (ih η (hl ▸ hη) (hl ▸ hin) hH).elim
  | and_intro _ _ ih₁ ih₂ =>
      intro η hη hin hH
      exact ⟨ih₁ η hη hin hH, ih₂ η hη hin hH⟩
  | and_elim1 _ ih => intro η hη hin hH; exact (ih η hη hin hH).1
  | and_elim2 _ ih => intro η hη hin hH; exact (ih η hη hin hH).2
  | or_intro1 ψ _ ih => intro η hη hin hH; exact Or.inl (ih η hη hin hH)
  | or_intro2 φ _ ih => intro η hη hin hH; exact Or.inr (ih η hη hin hH)
  | @or_elim Γ H φ ψ χ _ _ _ ih ih₁ ih₂ =>
      intro η hη hin hH
      have hin' : ∀ (ξ : WFF σ Γ 0), HypsIn (⟨Γ, ξ⟩ :: H) Γ.layers := fun ξ h hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Stack.Le.refl _
        · exact hin h hm
      rcases ih η hη hin hH with h | h
      · exact ih₁ η hη (hin' φ) fun h' hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact h
          · exact hH h' hm
      · exact ih₂ η hη (hin' ψ) fun h' hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact h
          · exact hH h' hm
  | @imp_intro Γ H φ ψ _ ih =>
      intro η hη hin hH hφ
      refine ih η hη (fun h hm => ?_) fun h hm => ?_
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Stack.Le.refl _
        · exact hin h hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hφ
        · exact hH h hm
  | imp_elim _ _ ih₁ ih₂ =>
      intro η hη hin hH
      exact ih₁ η hη hin hH (ih₂ η hη hin hH)
  | lem φ =>
      intro η _ _ _
      exact Classical.em _
  | @all_intro Γ H hw T φ _ ih =>
      intro η hη hin hH x
      set η' := η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨_, T, x⟩
      have hη' : η'.Fits (Γ.addEntry (.decl T)).layers := hη.addEntry hw.2 x
      have h1 := ih η' hη' (fun h hm => (hin h hm).trans (Γ.le_addEntry _).layers)
        (hyps_set_fresh hin hH _)
      have ho : Term.interp η' (Term.eta T _ (Γ.ty_addEntry T)) = some ⟨_, T, x⟩ := by
        rw [Term.interp_eta T hη']
        simp [η', Env.set, Env.get_root]
      rw [WFF.instFresh, sat_inst hM hη' (hw.addEntry _) _ _ ho, sat_mono] at h1
      refine (sat_agree φ ?_).mpr h1
      exact (Env.Agree.set_fresh _ (Γ.nextName_fresh_bind T)).set_both _ _
  | @all_elim Γ H hw T φ t _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := Term.interp_typed hM hη t
      exact (sat_inst hM hη hw φ t hx).mpr (ih η hη hin hH x)
  | @ex_intro Γ H hw T φ t _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := Term.interp_typed hM hη t
      exact ⟨x, (sat_inst hM hη hw φ t hx).mp (ih η hη hin hH)⟩
  | @ex_elim Γ H hw T φ χ _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := ih₁ η hη hin hH
      set η' := η.set ⟨Γ.focus, .free Γ.nextName⟩ ⟨_, T, x⟩
      have hη' : η'.Fits (Γ.addEntry (.decl T)).layers := hη.addEntry hw.2 x
      have ho : Term.interp η' (Term.eta T _ (Γ.ty_addEntry T)) = some ⟨_, T, x⟩ := by
        rw [Term.interp_eta T hη']
        simp [η', Env.set, Env.get_root]
      have hφ : sat η' (WFF.instFresh hw φ) := by
        rw [WFF.instFresh, sat_inst hM hη' (hw.addEntry _) _ _ ho, sat_mono]
        exact (sat_agree φ ((Env.Agree.set_fresh _ (Γ.nextName_fresh_bind T)).set_both _ _)).mp hx
      have h2 := ih₂ η' hη' (fun h hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Stack.Le.refl _
          · exact (hin h hm).trans (Γ.le_addEntry _).layers)
        (fun h hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hφ
          · exact hyps_set_fresh hin hH _ h hm)
      rw [sat_mono] at h2
      exact (sat_agree χ (Env.Agree.set_fresh _ (Ctx.nextName_fresh_le (Stack.Le.refl _)))).mpr h2
  | eq_intro t =>
      intro η hη _ _
      obtain ⟨x, hx⟩ := Term.interp_typed hM hη t
      exact ⟨_, hx, hx⟩
  | @eq_elim Γ H hw φ s t _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨o, hs, ht⟩ := ih₁ η hη hin hH
      exact (sat_inst hM hη hw φ t ht).mpr ((sat_inst hM hη hw φ s hs).mp (ih₂ η hη hin hH))
  | @box_intro Γ H htop φ _ ih =>
      intro η hη hin hH v hv
      have htake : Γ.layers.take (Γ.focus + 1) = Γ.layers := List.take_of_length_le (by omega)
      have hpush : (η.push Γ.focus v).Fits Γ.push.layers := by
        rw [Ctx.push_layers]; exact hη.push Γ.wf hv
      have hle : Γ.layers.Le Γ.push.layers := by
        rw [Ctx.push_layers, htake]; exact Stack.Le.of_prefix (List.prefix_append _ _)
      refine ih _ hpush (fun h hm => (hin h hm).trans hle) fun h hm => ?_
      have hf : h.1.focus ≤ Γ.focus := by
        have := h.1.wf; have := (hin h hm).length; omega
      refine (sat_agree h.2 (Env.Agree.of_below hf (fun i hi => ?_) fun r hr => ?_)).mp (hH h hm)
      · simp only [Env.push, if_pos hi]
      · simp only [Env.push, if_pos hr]
  | @box_elim Γ H d hd h hs φ _ ih =>
      intro η hη hin hH
      rw [sat_move]
      exact (sat_agree φ (Env.Agree.push_drop Γ η d)).mp (ih η hη hin hH _ (hη.rel_arr hd h))
  | up_intro hh _ ih => intro η hη hin hH; exact ih η hη hin hH
  | up_elim hh _ ih => intro η hη hin hH; exact ih η hη hin hH
  | @optx_intro Γ H y hy ho φ _ ih =>
      intro η hη hin hH
      obtain ⟨X, hX⟩ := hy
      obtain ⟨hl, -⟩ := Ctx.wit_iff.mp hX
      refine ⟨hη.opened y (by rw [hl]; exact ho), ?_⟩
      exact (sat_mono φ _ η).mp (ih η hη hin hH)
  | @optx_elim Γ H y hy φ χ _ _ ih₁ ih₂ =>
      intro η hη hin hH
      obtain ⟨hy', hφ⟩ := ih₁ η hη hin hH
      have hη' : η.Fits (Γ.openW y).layers := by
        rw [Ctx.openW_layers]; exact hη.openAt hy' _
      have h2 := ih₂ η hη' (fun h hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Stack.Le.refl _
          · exact (hin h hm).trans (Γ.le_openW y).layers)
        (fun h hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hφ
          · exact hH h hm)
      exact (sat_mono χ _ η).mp h2
  | weak h hsub hin _ ih =>
      intro η hη _ hH
      exact (sat_mono _ h η).mpr (ih η (hη.anti h.layers) hin fun x hx => hH x (hsub x hx))
  | @D_open Γ H hD χ _ ih =>
      intro η hη hin hH
      have hpos := Γ.wf
      obtain ⟨v, hv⟩ := M.frame.serial hD (η.world (Γ.layers.length - 1))
      have hext : (η.push (Γ.layers.length - 1) v).Fits Γ.extendTop.layers :=
        hη.extendTop (by omega) hv
      have hle : Γ.layers.Le Γ.extendTop.layers := Stack.Le.of_prefix (List.prefix_append _ _)
      have agree : ∀ {Γ' : Ctx}, Γ'.layers.Le Γ.layers →
          Env.Agree Γ' η (η.push (Γ.layers.length - 1) v) := fun {Γ'} hl' => by
        have := Γ'.wf; have := hl'.length
        exact Env.Agree.of_below (f := Γ.layers.length - 1) (by omega)
          (fun i hi => by simp only [Env.push, if_pos hi])
          (fun r hr => by simp only [Env.push, if_pos hr])
      have h2 := ih _ hext (fun h hm => (hin h hm).trans hle)
        (fun h hm => (sat_agree h.2 (agree (hin h hm))).mp (hH h hm))
      rw [sat_mono] at h2
      exact (sat_agree χ (agree (Stack.Le.refl _))).mpr h2
  | @cover Γ H hw d T U c h n χ _ ih =>
      intro η hη hin hH
      obtain ⟨x, hx⟩ := c.sound hw.2 h n hη
      have h2 := ih _ (hη.addEntry hw.2 x) (fun h' hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact Stack.Le.refl _
          · exact (hin h' hm).trans (Γ.le_addEntry _).layers)
        (fun h' hm => by
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hx
          · exact hyps_set_fresh hin hH _ h' hm)
      rw [sat_mono] at h2
      exact (sat_agree χ (Env.Agree.set_fresh _ (Ctx.nextName_fresh_le (Stack.Le.refl _)))).mpr h2

/-- ⭐**Soundness for models**: every model satisfies, in every fitting environment satisfying
    the hypotheses, what the stacked ND proves. -/
theorem Proof.sound_model (M : Model.{u} σ) {Γ : Ctx} {H : List (Hyp σ)}
    {φ : WFF σ Γ 0} (p : Proof σ Γ H φ) :
    ∀ η : Env M, η.Fits Γ.layers → HypsIn H Γ.layers → (∀ h ∈ H, sat η h.2) → sat η φ :=
  p.sound M.full

/-! ## Consistency -/

/-- One reflexive world with one object of each type: a frame for every choice of axioms. -/
def Frame.one (σ : Signature) : Frame.{0} σ where
  W := PUnit
  R _ _ := True
  D _ := PUnit
  Nec _ _ := PUnit
  Pos _ _ := PUnit
  funcInterp _ _ _ := PUnit.unit
  serial _ w := ⟨w, trivial⟩
  refl _ _ := trivial
  trans _ := fun _ _ => trivial
  symm _ := fun _ => trivial
  eucl _ := fun _ _ => trivial

/-- Its one object of each type. -/
def Frame.one.pt {σ : Signature} : (A : VarType) → (w : (Frame.one σ).W) → (Frame.one σ).Dom A w
  | .Var, _ => PUnit.unit
  | .VTypeOne, _ => PUnit.unit
  | .VTypeProd A B, w => (Frame.one.pt A w, Frame.one.pt B w)
  | .VTypeBox _, _ => PUnit.unit
  | .VTypeDia _, _ => PUnit.unit

theorem Frame.one.eq {σ : Signature} : ∀ {A : VarType} {w : (Frame.one σ).W}
    (x y : (Frame.one σ).Dom A w), x = y
  | .Var, _, _, _ => rfl
  | .VTypeOne, _, _, _ => rfl
  | .VTypeProd _ _, _, x, y =>
      Prod.ext (Frame.one.eq x.1 y.1) (Frame.one.eq x.2 y.2)
  | .VTypeBox _, _, _, _ => rfl
  | .VTypeDia _, _, _, _ => rfl

/-- ⭐**A model for every choice of axioms.** -/
def Model.one (σ : Signature) : Model.{0} σ where
  frame := Frame.one σ
  relInterp _ _ _ := True
  necEval _ v _ := Frame.one.pt _ v
  posExt _ _ := True
  posExt_R _ _ _ := trivial
  posVal _ v _ := Frame.one.pt _ v
  nec_inj _ := rfl
  pos_inj _ _ := rfl
  ops :=
    { necMap := fun _ _ => PUnit.unit
      necPair := fun _ _ => PUnit.unit
      necUnit := PUnit.unit
      posMap := fun _ _ => PUnit.unit
      posStrength := fun _ _ => PUnit.unit
      necHere := fun _ _ w _ => Frame.one.pt _ w
      necDup := fun _ _ _ _ => PUnit.unit
      posDup := fun _ _ _ _ => PUnit.unit }
  necMap_eval _ _ _ _ := Frame.one.eq _ _
  necPair_eval _ _ _ _ := Frame.one.eq _ _
  posMap_ext _ _ _ := Iff.rfl
  posMap_val _ _ _ _ := Frame.one.eq _ _
  posStrength_ext _ _ _ := Iff.rfl
  posStrength_val _ _ _ _ := Frame.one.eq _ _
  tBox _ _ _ _ _ := ⟨PUnit.unit, Frame.one.eq _ _⟩
  tDia _ _ _ _ _ := ⟨PUnit.unit, trivial, Frame.one.eq _ _⟩
  fBox _ _ _ _ _ _ _ := ⟨PUnit.unit, Frame.one.eq _ _⟩
  fDia _ _ _ _ _ _ _ := ⟨PUnit.unit, Frame.one.eq _ _⟩
  someExt _ _ := ⟨PUnit.unit, PUnit.unit, trivial⟩
  necHere_eval _ _ _ _ := Frame.one.eq _ _
  necDup_eval _ _ _ _ _ _ _ _ := Frame.one.eq _ _
  posDup_ext _ _ _ _ _ _ _ := ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
  posDup_val _ _ _ _ _ _ _ _ _ := Frame.one.eq _ _

/-- ⭐**The calculus is consistent**, for every choice of axioms. -/
theorem Proof.consistent : ¬ Nonempty (Proof σ (Ctx.root Layer.empty) [] .bot) := fun ⟨p⟩ => by
  have hL : ∀ j : ℕ, [Layer.empty][j]? = some Layer.empty ∨ [Layer.empty][j]? = none
    | 0 => Or.inl rfl
    | _ + 1 => Or.inr rfl
  refine p.sound_model (Model.one σ) ⟨fun _ => PUnit.unit, fun _ => none⟩
    ⟨fun _ _ => trivial, fun r T h => ?_, fun r X h o ho => (by cases ho), fun y h => ?_⟩
    (fun _ h => by cases h) fun _ h => by cases h
  · obtain ⟨j, n | d⟩ := r <;> simp only [Ctx.root, Stack.decl] at h <;>
      rcases hL j with e | e <;> rw [e] at h <;> simp [Layer.empty] at h
  · simp only [Ctx.root, Stack.isOpened, Stack.layerAt_eq] at h
    rcases hL y.layer with e | e <;> rw [e] at h <;> simp [Layer.empty] at h

end V13
