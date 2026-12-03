import QML.QML_v13_EqHRefl
import QML.QML_v13_SubstComp

/-!
# QML v13 — derived rules used by Leibniz

* `Proof.addHyps`: more hypotheses (admissible: membership is all a proof uses);
* `Proof.box_elim_top`: `□`-elimination into `□`'s own body, at a context whose focus is its top;
* ⭐`Proof.localise`: facts at any layers up to the focus, used on a smaller stack.  Each is carried
  to the focus there as `⇑ⁿφ` (`WFF.raise`), discharged as an implication, weakened and applied;
* the axioms T and 4 as rules at one focus (`Proof.box_here`, `Proof.box_dup`);
* instantiation of the newest slot at simple formulas (`Term.subst_inst_mono`,
  `Term.subst_inst_slot`), and with them `Proof.eq_symm` and `Proof.eq_trans` at base type.
-/

namespace V13

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## More hypotheses -/

/-- ⭐**More hypotheses**: a proof uses its hypotheses only through membership. -/
def Proof.addHyps : {Γ : Ctx} → {H H' : List (Hyp σ)} → {φ : WFF σ Γ 0} →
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
  | _, _, _, _, .box_elim hd h hb p, hs => .box_elim hd h hb (Proof.addHyps p hs)
  | _, _, _, _, .up_intro hh p, hs => .up_intro hh (Proof.addHyps p hs)
  | _, _, _, _, .up_elim hh p, hs => .up_elim hh (Proof.addHyps p hs)
  | _, _, _, _, .optx_intro hy ho p, hs => .optx_intro hy ho (Proof.addHyps p hs)
  | _, _, _, _, .optx_elim p q, hs =>
      .optx_elim (Proof.addHyps p hs) (Proof.addHyps q (List.cons_subset_cons _ hs))
  | _, _, _, _, .weak h hsub hin p, hs => .weak h (fun x hx => hs x (hsub x hx)) hin p
  | _, _, _, _, .D_open hD p, hs => .D_open hD (Proof.addHyps p hs)
  | _, _, _, _, .cover hw c h n p, hs =>
      .cover hw c h n (Proof.addHyps p (List.cons_subset_cons _ hs))

namespace Proof

/-- Weakening by a larger context, keeping the hypotheses. -/
def weakTo {Γ Γ' : Ctx} {H : List (Hyp σ)} (h : Γ.Le Γ')
    (hin : HypsIn H Γ.layers) {φ : WFF σ Γ 0} (p : Proof σ Γ H φ) : Proof σ Γ' H (φ.mono h) :=
  .weak h (fun _ hx => hx) hin p

/-- A hypothesis at the current context. -/
def hyp {Γ : Ctx} {H : List (Hyp σ)} {φ : WFF σ Γ 0} (hm : ⟨Γ, φ⟩ ∈ H) :
    Proof σ Γ H φ :=
  cast (WFF.mono_self _ _) (.ax hm (Ctx.Le.refl Γ))

/-- ⭐**`□`-elimination into the open layer above** (the arrow that is always there): no move. -/
def box_elim_one {Γ : Ctx} {H : List (Hyp σ)} (h : Γ.focus + 1 < Γ.layers.length)
    (hs : Γ.layers.BndBelow 0) {φ : WFF σ Γ.push 0} (p : Proof σ Γ H (.box φ)) :
    Proof σ (Γ.raise 1 h) H (φ.mono (Γ.push_le_raise h)) :=
  cast (WFF.move_id φ _ _ _ fun l _ => dropMap_one _ l) (.box_elim ModalSys.arr_one h hs p)

/-- ⭐**`□`-elimination into `□`'s body**, at a context whose focus is its top: the context grown
    by `□`'s fresh layer, then the rule. -/
def box_elim_top {Γ : Ctx} {H : List (Hyp σ)}
    (htop : Γ.focus + 1 = Γ.layers.length) (hs : Γ.layers.BndBelow 0) (hin : HypsIn H Γ.layers)
    {φ : WFF σ Γ.push 0} (p : Proof σ Γ H (.box φ)) : Proof σ Γ.push H φ :=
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
  have q := box_elim_one h' (hs.push _) (weakTo hle hin p)
  cast (by simp only [WFF.mono_mono, WFF.mono_self]) q

end Proof

namespace Proof

/-- A context's focus, rewritten by an equation. -/
def refocus {L : Stack} {j k : ℕ} {hj : j < L.length} {hk : k < L.length}
    (e : j = k) {H : List (Hyp σ)} {φ : WFF σ ⟨L, j, hj⟩ 0} (p : Proof σ ⟨L, j, hj⟩ H φ) :
    Proof σ ⟨L, k, hk⟩ H (φ.mono (Ctx.leAt hj hk e (Stack.Le.refl _))) := by
  subst e
  exact cast (WFF.mono_self _ _).symm p

end Proof

/-! ## A formula of a lower layer, at the focus -/

namespace Proof

/-- ⭐**T**: from `□φ`, `φ` here. -/
def box_here {Γ : Ctx} (hT : ModalSys.T = true) (hs : Γ.layers.BndBelow 0) {H : List (Hyp σ)}
    {φ : WFF σ Γ.push 0} (p : Proof σ Γ H (.box φ)) :
    Proof σ Γ H (φ.move (Γ.push_moves_here hT) (hs.push _)) :=
  .box_elim (ModalSys.arr_zero hT) Γ.wf hs p

/-- ⭐**4**: from `□φ`, `□□φ`, with `φ`'s `⇑`s repeated. -/
def box_dup {Γ : Ctx} (h4 : ModalSys.Four = true) (htop : Γ.focus + 1 = Γ.layers.length)
    (hs : Γ.layers.BndBelow 0) {H : List (Hyp σ)} (hin : HypsIn H Γ.layers)
    {φ : WFF σ Γ.push 0} (p : Proof σ Γ H (.box φ)) :
    Proof σ Γ H (.box (.box (φ.move (Γ.push_moves_two h4) (hs.push _)))) :=
  have hl : Γ.layers = Γ.layers.take (Γ.focus + 1) := by rw [htop, List.take_length]
  have e₁ : Γ.layers.Le Γ.push.layers := by
    rw [Ctx.push_layers]
    conv => lhs; rw [hl]
    exact Stack.Le.of_prefix (List.prefix_append _ _)
  have t₁ : Γ.push.focus + 1 = Γ.push.layers.length := by
    rw [Ctx.push_layers, Ctx.length_push_aux]; rfl
  have e₂ : Γ.push.layers.Le Γ.push.push.layers := by
    rw [Ctx.push_layers Γ.push, t₁, List.take_length]
    exact Stack.Le.of_prefix (List.prefix_append _ _)
  have h₂ : Γ.focus + 2 < Γ.push.push.layers.length := Γ.push.push.wf
  let X : Ctx := ⟨Γ.push.push.layers, Γ.focus, Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) h₂⟩
  have hX : Γ.Le X := ⟨rfl, e₁.trans e₂⟩
  have hb : X.layers.BndBelow 0 := (hs.push _).push _
  have q := Proof.box_elim (Γ := X) (ModalSys.arr_two h4 (Nat.le_refl 2)) h₂ hb (weakTo hX hin p)
  .box_intro htop (.box_intro t₁ (cast (WFF.move_mono φ _ _ _ _) q))

/-- `⇑`-introduction, `n` times. -/
def raise_intro : (n : ℕ) → {L : Stack} → {j k : ℕ} → {hj : j < L.length} →
    {hk : k < L.length} → (e : j + n = k) → {H : List (Hyp σ)} → {φ : WFF σ ⟨L, j, hj⟩ 0} →
    Proof σ ⟨L, j, hj⟩ H φ → Proof σ ⟨L, k, hk⟩ H (WFF.raise n hj hk e φ)
  | 0, _, _, _, _, _, e, _, _, p => refocus e p
  | n + 1, _, _, _, _, _, _, _, _, p => .up_intro _ (raise_intro n _ p)

/-- `⇑`-elimination, `n` times. -/
def raise_elim : (n : ℕ) → {L : Stack} → {j k : ℕ} → {hj : j < L.length} →
    {hk : k < L.length} → (e : j + n = k) → {H : List (Hyp σ)} → {φ : WFF σ ⟨L, j, hj⟩ 0} →
    Proof σ ⟨L, k, hk⟩ H (WFF.raise n hj hk e φ) → Proof σ ⟨L, j, hj⟩ H φ
  | 0, _, _, _, _, _, e, _, _, p =>
      cast (by rw [WFF.raise, WFF.mono_mono, WFF.mono_self]) (refocus e.symm p)
  | n + 1, _, _, _, _, _, _, _, _, p => raise_elim n _ (.up_elim _ p)

end Proof

/-! ## Facts carried to a smaller stack -/

theorem Hyp.le_grow (x : Hyp σ) {L : Stack} (hx : x.1.layers.Le L) :
    x.1.Le ⟨L, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ := ⟨rfl, hx⟩

/-- A hypothesis weakened to a larger stack, its layer kept. -/
def Hyp.grow (x : Hyp σ) {L : Stack} (hx : x.1.layers.Le L) :
    WFF σ ⟨L, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ 0 :=
  x.2.mono (x.le_grow hx)

/-- A proof of every member of `E`, at its own layer of the stack `L`. -/
def Supply (E : List (Hyp σ)) (L : Stack) (H : List (Hyp σ)) : Type :=
  ∀ (i : ℕ) (x : Hyp σ), E[i]? = some x → (hx : x.1.layers.Le L) →
    Proof σ ⟨L, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.length⟩ H (x.grow hx)

/-- The members of `E` lie at the layers of `Γ` up to its focus. -/
def HypsBelow (E : List (Hyp σ)) (Γ : Ctx) : Prop :=
  ∀ x ∈ E, x.1.layers.Le Γ.layers ∧ x.1.focus ≤ Γ.focus

/-- A formula of a layer up to the focus, carried to the focus. -/
def Hyp.carry (Γ : Ctx) (x : Hyp σ) (hx : x.1.layers.Le Γ.layers ∧ x.1.focus ≤ Γ.focus) :
    WFF σ Γ 0 :=
  WFF.raise (Γ.focus - x.1.focus) (Nat.lt_of_lt_of_le x.1.wf hx.1.length) Γ.wf (by omega)
    (x.grow hx.1)

theorem Hyp.carry_mono {Γ₀ Γ : Ctx} (hle : Γ₀.Le Γ) (x : Hyp σ)
    (hx : x.1.layers.Le Γ₀.layers ∧ x.1.focus ≤ Γ₀.focus)
    (hx' : x.1.layers.Le Γ.layers ∧ x.1.focus ≤ Γ.focus) :
    WFF.mono hle (Hyp.carry Γ₀ x hx) = Hyp.carry Γ x hx' := by
  obtain ⟨L₀, k, hk⟩ := Γ₀
  obtain ⟨L, k', hk'⟩ := Γ
  obtain ⟨e, hL⟩ := hle
  dsimp only at e hL
  subst e
  refine (WFF.raise_mono _ _ _ (Nat.lt_of_lt_of_le x.1.wf hx'.1.length) _ _ hL _).trans ?_
  unfold Hyp.carry Hyp.grow
  rw [WFF.mono_mono]

/-- `E`, every member carried to the focus. -/
def Hyp.carryAll (Γ : Ctx) : (E : List (Hyp σ)) → HypsBelow E Γ → List (Hyp σ)
  | [], _ => []
  | x :: E, h => ⟨Γ, Hyp.carry Γ x (h x List.mem_cons_self)⟩ ::
      Hyp.carryAll Γ E fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Hyp.mem_carryAll {Γ : Ctx} : ∀ {E : List (Hyp σ)} (h : HypsBelow E Γ) {i : ℕ} {x : Hyp σ}
    (_ : E[i]? = some x) (hx : x.1.layers.Le Γ.layers ∧ x.1.focus ≤ Γ.focus),
    ⟨Γ, Hyp.carry Γ x hx⟩ ∈ Hyp.carryAll Γ E h
  | [], _, _, _, hi, _ => by cases hi
  | _ :: _, _, 0, _, hi, _ => by
      cases hi
      exact List.mem_cons_self
  | _ :: _, h, _ + 1, _, hi, hx => List.mem_cons_of_mem _
      (Hyp.mem_carryAll (fun y hy => h y (List.mem_cons_of_mem _ hy)) hi hx)

theorem Hyp.carryAll_in {Γ : Ctx} : ∀ {E : List (Hyp σ)} (h : HypsBelow E Γ),
    HypsIn (Hyp.carryAll Γ E h) Γ.layers
  | [], _ => fun _ hx => by cases hx
  | _ :: _, _ => fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact Stack.Le.refl _
      · exact Hyp.carryAll_in _ y hy

/-- ⭐**Facts carried to a smaller stack**: what follows there from the facts of `E`, each carried
    to the focus, holds here, where every fact has a proof.  Each is discharged there as an
    implication, weakened and applied, so no hypothesis of this context is used there. -/
def Proof.localise {Γ₀ Γ : Ctx} (hle : Γ₀.Le Γ) {H : List (Hyp σ)} :
    (E : List (Hyp σ)) → (h : HypsBelow E Γ₀) → Supply E Γ.layers H → {θ : WFF σ Γ₀ 0} →
    Proof σ Γ₀ (Hyp.carryAll Γ₀ E h) θ → Proof σ Γ H (θ.mono hle)
  | [], _, _, _, p => .weak hle (fun _ h => by cases h) (fun _ h => by cases h) p
  | x :: E, h, S, _, p =>
      have hx := h x List.mem_cons_self
      have s := S 0 x rfl (hx.1.trans hle.layers)
      .imp_elim (Proof.localise hle E _ (fun i y hi => S (i + 1) y hi) (.imp_intro p))
        (Proof.cast (Hyp.carry_mono hle x hx ⟨hx.1.trans hle.layers, hle.focus ▸ hx.2⟩).symm
          (Proof.raise_intro _ _ s))

/-- The proof of a carried fact, from its carried form. -/
def Proof.uncarry {Γ : Ctx} {H : List (Hyp σ)} {x : Hyp σ}
    (hx : x.1.layers.Le Γ.layers ∧ x.1.focus ≤ Γ.focus) (p : Proof σ Γ H (Hyp.carry Γ x hx)) :
    Proof σ ⟨Γ.layers, x.1.focus, Nat.lt_of_lt_of_le x.1.wf hx.1.length⟩ H
      (x.grow hx.1) :=
  Proof.raise_elim _ _ p

/-! ## Instantiating the newest slot -/

theorem Ctx.le_bind {Γ : Ctx} {d : ℕ} (hs : Γ.layers.BndBelow d) (T : VarType) :
    Γ.Le (Γ.bind d T) :=
  ⟨rfl, Stack.le_bindAt hs Γ.focus T⟩

/-- The newest slot, typed. -/
theorem Ctx.ty_slot (Γ : Ctx) (d : ℕ) (T : VarType) :
    (Γ.bind d T).ty (.root ⟨Γ.focus, .bnd d⟩) = some T :=
  Ctx.ty_iff.mpr ⟨rfl, Stack.ref_of_decl (Stack.decl_bindAt_self Γ.wf d T)⟩

/-- Instantiation leaves a weakened term of the outer context as it was. -/
theorem Term.subst_inst_mono {Γ Γ' : Ctx} (hs : Γ.layers.BndBelow 0)
    (e : SubE σ) (hle : Γ.Le Γ') (hf : Γ'.focus = Γ.focus)
    (hθ : (Subst.inst Γ.focus 0 e).Ok Γ'.layers Γ.layers) {U : VarType} (u : Term σ Γ U) :
    Term.subst (Subst.inst Γ.focus 0 e) hf hθ (Term.mono hle u) = u := by
  rw [Term.subst_mono_id hle (Ctx.Le.refl Γ) hf hθ (Subst.inst_idOn hs _ _), Term.mono_self]

/-- Instantiation sends the slot to the term. -/
theorem Term.subst_inst_slot {Γ : Ctx} (t : Term σ Γ .Var)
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
abbrev WFF.eqSlotL {Γ : Ctx} (hs : Γ.layers.BndBelow 0) (u : Term σ Γ .Var) :
    WFF σ (Γ.bind 0 .Var) 1 :=
  .eq (Term.var (.root ⟨Γ.focus, .bnd 0⟩) (Ctx.ty_slot Γ 0 .Var)) (Term.mono (Ctx.le_bind hs _) u)

/-- `u = x` with `x` the newest slot. -/
abbrev WFF.eqSlotR {Γ : Ctx} (hs : Γ.layers.BndBelow 0) (u : Term σ Γ .Var) :
    WFF σ (Γ.bind 0 .Var) 1 :=
  .eq (Term.mono (Ctx.le_bind hs _) u) (Term.var (.root ⟨Γ.focus, .bnd 0⟩) (Ctx.ty_slot Γ 0 .Var))

theorem WFF.inst_eqSlotL {Γ : Ctx} (hw : Γ.Wf) (u t : Term σ Γ .Var) :
    WFF.inst hw.2 hw.1 (WFF.eqSlotL hw.1 u) t = .eq t u := by
  simp only [WFF.inst, WFF.subst, Term.subst_inst_slot, Term.subst_inst_mono hw.1]

theorem WFF.inst_eqSlotR {Γ : Ctx} (hw : Γ.Wf) (u t : Term σ Γ .Var) :
    WFF.inst hw.2 hw.1 (WFF.eqSlotR hw.1 u) t = .eq u t := by
  simp only [WFF.inst, WFF.subst, Term.subst_inst_slot, Term.subst_inst_mono hw.1]

namespace Proof

/-- ⭐**Symmetry of `=`.** -/
def eq_symm {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} {a b : Term σ Γ .Var}
    (p : Proof σ Γ H (.eq a b)) : Proof σ Γ H (.eq b a) :=
  cast (WFF.inst_eqSlotL hw a b)
    (.eq_elim hw a b p (cast (WFF.inst_eqSlotL hw a a).symm (.eq_intro a)))

/-- ⭐**Transitivity of `=`.** -/
def eq_trans {Γ : Ctx} (hw : Γ.Wf) {H : List (Hyp σ)} {a b c : Term σ Γ .Var}
    (p : Proof σ Γ H (.eq a b)) (q : Proof σ Γ H (.eq b c)) : Proof σ Γ H (.eq a c) :=
  cast (WFF.inst_eqSlotR hw a c) (.eq_elim hw b c q (cast (WFF.inst_eqSlotR hw a b).symm p))

end Proof

end V13
