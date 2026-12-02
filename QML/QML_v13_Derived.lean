import QML.QML_v13_EqH
import QML.QML_v13_Restrict

/-!
# QML v13 — derived rules used by Leibniz

* `Proof.addHyps`: more hypotheses (admissible: membership is all a proof uses);
* `Proof.box_elim_top`: `□`-elimination into `□`'s own body, at a context whose focus is its top;
* instantiation of the newest slot at simple formulas (`Term.subst_inst_mono`,
  `Term.subst_inst_slot`), and with them `Proof.eq_symm` and `Proof.eq_trans` at base type.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## More hypotheses -/

/-- ⭐**More hypotheses**: a proof uses its hypotheses only through membership. -/
def Proof.addHyps [ModalSys.KEdges] : {Γ : Ctx} → {H H' : List (Hyp σ)} → {φ : WFF σ Γ 0} →
    Proof σ Γ H φ → (∀ x ∈ H, x ∈ H') → Proof σ Γ H' φ
  | _, _, _, _, .ax hm h, hs => .ax (hs _ hm) h
  | _, _, _, _, .top_intro, _ => .top_intro
  | _, _, _, _, .bot_elim hl φ p, hs => .bot_elim hl φ (Proof.addHyps p hs)
  | _, _, _, _, .and_intro p q, hs => .and_intro (Proof.addHyps p hs) (Proof.addHyps q hs)
  | _, _, _, _, .and_elim1 p, hs => .and_elim1 (Proof.addHyps p hs)
  | _, _, _, _, .and_elim2 p, hs => .and_elim2 (Proof.addHyps p hs)
  | _, _, _, _, .or_intro1 ψ p, hs => .or_intro1 ψ (Proof.addHyps p hs)
  | _, _, _, _, .or_intro2 φ p, hs => .or_intro2 φ (Proof.addHyps p hs)
  | _, _, _, _, .or_elim p q r, hs =>
      .or_elim (Proof.addHyps p hs) (Proof.addHyps q (List.cons_subset_cons _ hs))
        (Proof.addHyps r (List.cons_subset_cons _ hs))
  | _, _, _, _, .imp_intro p, hs => .imp_intro (Proof.addHyps p (List.cons_subset_cons _ hs))
  | _, _, _, _, .imp_elim p q, hs => .imp_elim (Proof.addHyps p hs) (Proof.addHyps q hs)
  | _, _, _, _, .lem φ, _ => .lem φ
  | _, _, _, _, .all_intro hw p, hs => .all_intro hw (Proof.addHyps p hs)
  | _, _, _, _, .all_elim hw t p, hs => .all_elim hw t (Proof.addHyps p hs)
  | _, _, _, _, .ex_intro hw t p, hs => .ex_intro hw t (Proof.addHyps p hs)
  | _, _, _, _, .ex_elim hw p q, hs =>
      .ex_elim hw (Proof.addHyps p hs) (Proof.addHyps q (List.cons_subset_cons _ hs))
  | _, _, _, _, .eq_intro t, _ => .eq_intro t
  | _, _, _, _, .eq_elim hw s t p q, hs =>
      .eq_elim hw s t (Proof.addHyps p hs) (Proof.addHyps q hs)
  | _, _, _, _, .box_intro htop p, hs => .box_intro htop (Proof.addHyps p hs)
  | _, _, _, _, .box_elim h p, hs => .box_elim h (Proof.addHyps p hs)
  | _, _, _, _, .up_intro hh p, hs => .up_intro hh (Proof.addHyps p hs)
  | _, _, _, _, .up_elim hh p, hs => .up_elim hh (Proof.addHyps p hs)
  | _, _, _, _, .optx_intro hy ho p, hs => .optx_intro hy ho (Proof.addHyps p hs)
  | _, _, _, _, .optx_elim p q, hs =>
      .optx_elim (Proof.addHyps p hs) (Proof.addHyps q (List.cons_subset_cons _ hs))
  | _, _, _, _, .weak h hsub hin p, hs => .weak h (fun x hx => hs x (hsub x hx)) hin p
  | _, _, _, _, .D_open hD p, hs => .D_open hD (Proof.addHyps p hs)

namespace Proof

/-- Weakening by a larger context, keeping the hypotheses. -/
def weakTo [ModalSys.KEdges] {Γ Γ' : Ctx} {H : List (Hyp σ)} (h : Γ.Le Γ')
    (hin : HypsIn H Γ.layers) {φ : WFF σ Γ 0} (p : Proof σ Γ H φ) : Proof σ Γ' H (φ.mono h) :=
  .weak h (fun _ hx => hx) hin p

/-- A hypothesis at the current context. -/
def hyp [ModalSys.KEdges] {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ 0} (hm : ⟨Γ, φ⟩ ∈ H) :
    Proof σ Γ H φ :=
  cast (WFF.mono_self _ _) (.ax hm (Ctx.Le.refl Γ))

/-- ⭐**`□`-elimination into `□`'s body**, at a context whose focus is its top: the context grown
    by `□`'s fresh layer, then the rule. -/
def box_elim_top [ModalSys.KEdges] {Γ : Ctx} {H : List (Hyp σ)}
    (htop : Γ.focus + 1 = Γ.layers.length) (hin : HypsIn H Γ.layers) {φ : WFF σ Γ.push 0}
    (p : Proof σ Γ H (.box φ)) : Proof σ Γ.push H φ :=
  have hl : Γ.layers = Γ.layers.take (Γ.focus + 1) := by rw [htop, List.take_length]
  let Γ' : Ctx := ⟨Γ.push.layers, Γ.focus, by
    rw [Ctx.push_layers, Ctx.length_push_aux]; omega⟩
  have hle : Γ.Le Γ' := ⟨rfl, by
    change Stack.Le Γ.layers (Γ.layers.take (Γ.focus + 1) ++ [Layer.empty])
    conv => lhs; rw [hl]
    exact Stack.Le.of_prefix (List.prefix_append _ _)⟩
  have h' : Γ'.focus + 1 < Γ'.layers.length := by
    change Γ.focus + 1 < (Γ.layers.take (Γ.focus + 1) ++ [Layer.empty]).length
    rw [Ctx.length_push_aux]; omega
  have q := Proof.box_elim h' (weakTo hle hin p)
  cast (by simp only [WFF.mono_mono, WFF.mono_self]) q

end Proof

/-! ## Instantiating the newest slot -/

theorem Ctx.le_bind {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d) (T : VarType) :
    Γ.Le (Γ.bind d T) :=
  ⟨rfl, Stack.le_bindAt hs Γ.focus T⟩

/-- The newest slot, typed. -/
theorem Ctx.ty_slot (Γ : Ctx) (d : ℕ) (T : VarType) :
    (Γ.bind d T).ty (.root ⟨Γ.focus, .bnd d⟩) = some T :=
  Ctx.ty_iff.mpr ⟨rfl, Stack.ref_of_decl (Stack.decl_bindAt_self Γ.wf d T)⟩

/-- Instantiation leaves a weakened term of the outer context as it was. -/
theorem Term.subst_inst_mono [ModalSys.KEdges] {Γ Γ' : Ctx} (hs : Γ.layers.BndBelow 0)
    (e : SubE σ) (hle : Γ.Le Γ') (hf : Γ'.focus = Γ.focus)
    (hθ : (Subst.inst Γ.focus 0 e).Ok Γ'.layers Γ.layers) {U : VarType} (u : Term σ Γ U) :
    Term.subst (Subst.inst Γ.focus 0 e) hf hθ (Term.mono hle u) = u := by
  rw [Term.subst_mono_id hle (Ctx.Le.refl Γ) hf hθ (Subst.inst_idOn hs _ _), Term.mono_self]

/-- Instantiation sends the slot to the term. -/
theorem Term.subst_inst_slot [ModalSys.KEdges] {Γ : Ctx} (t : Term σ Γ .Var)
    (hf : (Γ.bind 0 .Var).focus = Γ.focus)
    (hθ : (Subst.inst Γ.focus 0 (.tm Γ.trunc .Var t.restrict)).Ok (Γ.bind 0 .Var).layers
      Γ.layers) :
    Term.subst (Subst.inst Γ.focus 0 (.tm Γ.trunc .Var t.restrict)) hf hθ
      (Term.var (.root ⟨Γ.focus, .bnd 0⟩) (Ctx.ty_slot Γ 0 .Var)) = t := by
  have he : (Subst.inst Γ.focus 0 (.tm Γ.trunc .Var t.restrict) : Subst σ).at
      (.root ⟨Γ.focus, .bnd 0⟩) = .tm Γ.trunc .Var t.restrict := by
    simp only [Subst.at, Subst.inst, if_true]
  change SubE.toVar Γ _ _ = t
  rw [SubE.toVar_congr he _ ⟨rfl, Γ.trunc_at⟩]
  exact Term.restrict_mono t

/-- `x = u` with `x` the newest slot. -/
abbrev WFF.eqSlotL [ModalSys.KEdges] {Γ : Ctx} (hs : Γ.layers.BndBelow 0) (u : Term σ Γ .Var) :
    WFF σ (Γ.bind 0 .Var) 1 :=
  .eq (Term.var (.root ⟨Γ.focus, .bnd 0⟩) (Ctx.ty_slot Γ 0 .Var)) (Term.mono (Ctx.le_bind hs _) u)

/-- `u = x` with `x` the newest slot. -/
abbrev WFF.eqSlotR [ModalSys.KEdges] {Γ : Ctx} (hs : Γ.layers.BndBelow 0) (u : Term σ Γ .Var) :
    WFF σ (Γ.bind 0 .Var) 1 :=
  .eq (Term.mono (Ctx.le_bind hs _) u) (Term.var (.root ⟨Γ.focus, .bnd 0⟩) (Ctx.ty_slot Γ 0 .Var))

theorem WFF.inst_eqSlotL [ModalSys.KEdges] {Γ : Ctx} (hw : Γ.Wf) (u t : Term σ Γ .Var) :
    WFF.inst hw.2 hw.1 (WFF.eqSlotL hw.1 u) t = .eq t u := by
  simp only [WFF.inst, WFF.subst, Term.subst_inst_slot, Term.subst_inst_mono hw.1]

theorem WFF.inst_eqSlotR [ModalSys.KEdges] {Γ : Ctx} (hw : Γ.Wf) (u t : Term σ Γ .Var) :
    WFF.inst hw.2 hw.1 (WFF.eqSlotR hw.1 u) t = .eq u t := by
  simp only [WFF.inst, WFF.subst, Term.subst_inst_slot, Term.subst_inst_mono hw.1]

namespace Proof

/-- ⭐**Symmetry of `=`.** -/
def eq_symm [ModalSys.KEdges] {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} {a b : Term σ Γ .Var}
    (p : Proof σ Γ H (.eq a b)) : Proof σ Γ H (.eq b a) :=
  cast (WFF.inst_eqSlotL hw a b)
    (.eq_elim hw a b p (cast (WFF.inst_eqSlotL hw a a).symm (.eq_intro a)))

/-- ⭐**Transitivity of `=`.** -/
def eq_trans [ModalSys.KEdges] {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} {a b c : Term σ Γ .Var}
    (p : Proof σ Γ H (.eq a b)) (q : Proof σ Γ H (.eq b c)) : Proof σ Γ H (.eq a c) :=
  cast (WFF.inst_eqSlotR hw a c) (.eq_elim hw b c q (cast (WFF.inst_eqSlotR hw a b).symm p))

end Proof

end V13
