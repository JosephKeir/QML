import QML.QML_v13_Lower
import QML.QML_v13_SatAgree

/-!
# QML v13 — satisfaction reads only the focus's ancestors (K, D, T, 4)

Spec §5.20, step 4.  Without B and 5 every move goes down (`Tree.Arrow.anc`), so every address at
the focus passes only through ancestors of the focus, and `⇑` returns to one.  A formula is
therefore satisfied alike by environments that agree on the focus's ancestors (`Env.AgreeP`,
`sat_agreeP`): what is read elsewhere, a closed branch beside the focus or roots added at other
places, does not matter.  This is the condition (U) of the conversion at the end (spec §5.20,
"Step 3 on paper"), in the form that also serves the renaming of sibling binders.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Addresses pass through ancestors -/

/-- Every position an address passes through satisfies `P` at its root's position. -/
theorem VarSymb.All.rt {P : Pos → Prop} : ∀ {v : VarSymb}, v.All P → P v.rt.pos
  | .root _, h => h
  | .step v _, h => VarSymb.All.rt (v := v) h.1

/-- Two properties along an address. -/
theorem VarSymb.All.and {P Q : Pos → Prop} : ∀ {v : VarSymb}, v.All P → v.All Q →
    v.All fun p => P p ∧ Q p
  | .root _, h, h' => ⟨h, h'⟩
  | .step _ _, h, h' => ⟨VarSymb.All.and h.1 h'.1, h.2, h'.2⟩

section anc

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

/-- ⭐**A well-typed address passes only through ancestors of where it lives** (K, D, T, 4). -/
theorem Tree.Ref.anc {L : Tree} : ∀ {v : VarSymb} {T : VarType}, L.Ref v T →
    v.All (· <:+ v.pos)
  | .root _, _, _ => List.suffix_refl _
  | .step _ .fst, _, ⟨_, h⟩ => ⟨Tree.Ref.anc h, List.suffix_refl _⟩
  | .step _ .snd, _, ⟨_, h⟩ => ⟨Tree.Ref.anc h, List.suffix_refl _⟩
  | .step _ (.box _), _, h =>
      ⟨(Tree.Ref.anc h.1).imp fun _ hp => hp.trans (Tree.Arrow.anc hB h5 h.2),
        List.suffix_refl _⟩
  | .step _ (.dia _), _, h =>
      ⟨(Tree.Ref.anc h.1).imp fun _ hp => hp.trans (Tree.Arrow.anc hB h5 h.2.1),
        List.suffix_refl _⟩

/-- A witness passes only through ancestors of where it lives. -/
theorem Tree.Wit.anc {L : Tree} : ∀ {y : VarSymb} {X : VarType}, L.Wit y X →
    y.All (· <:+ y.pos)
  | .root _, _, _ => List.suffix_refl _
  | .step _ (.dia _), _, h =>
      ⟨(Tree.Ref.anc hB h5 h.1).imp fun _ hp => hp.trans (Tree.Arrow.anc hB h5 h.2),
        List.suffix_refl _⟩
  | .step _ .fst, _, h => h.elim
  | .step _ .snd, _, h => h.elim
  | .step _ (.box _), _, h => h.elim

/-- The places a walk passed through are ancestors of where it ends (K, D, T, 4). -/
theorem Tree.Walk.anc {L : Tree} : ∀ {q : Pos} {P : List Pos}, L.Walk q P → ∀ p ∈ P, p <:+ q
  | _, [], _, _, hp => by cases hp
  | _, _ :: _, hw, p', hp' => by
      have h₁ := Tree.Arrow.anc hB h5 hw.1
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact h₁
      · exact (Tree.Walk.anc hw.2 p' hp').trans h₁

/-- ⭐**Every walk node is an ancestor of the focus** (K, D, T, 4). -/
theorem Ctx.node_anc (Γ : Ctx) (i : ℕ) : Γ.node i <:+ Γ.focus := by
  unfold Ctx.node
  rw [List.getD_eq_getElem?_getD]
  cases h : (Γ.focus :: Γ.past)[i]? with
  | none => exact List.suffix_refl _
  | some p =>
      rcases List.mem_cons.mp (List.mem_of_getElem? h) with rfl | hp
      · exact List.suffix_refl _
      · exact Tree.Walk.anc hB h5 Γ.walk p hp

end anc

/-- The last move of a walk ends at its place. -/
theorem Tree.Walk.head_arrow {L : Tree} {q : Pos} {P : List Pos} (hw : L.Walk q P) (hP : P ≠ []) :
    L.Arrow (P.head hP) q := by
  cases P with
  | nil => exact absurd rfl hP
  | cons p P => exact hw.1

/-! ## Agreement on the ancestors of a place -/

/-- ⭐**Two environments agree on the ancestors of `F`** in `L`: the same worlds there, and the
    same objects for the roots there. -/
structure Env.AgreeP (L : Tree) (F : Pos) (η η' : Env M) : Prop where
  world : ∀ p, p <:+ F → L.Has p → η.world p = η'.world p
  root : ∀ r : Root, r.pos <:+ F → L.Typed r → η.root r = η'.root r

namespace Env.AgreeP

variable {L : Tree} {F : Pos} {η η' : Env M}

theorem refl (L : Tree) (F : Pos) (η : Env M) : Env.AgreeP L F η η :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem symm (h : Env.AgreeP L F η η') : Env.AgreeP L F η' η :=
  ⟨fun p hp hL => (h.world p hp hL).symm, fun r hr hL => (h.root r hr hL).symm⟩

theorem trans {η'' : Env M} (h : Env.AgreeP L F η η') (h' : Env.AgreeP L F η' η'') :
    Env.AgreeP L F η η'' :=
  ⟨fun p hp hL => (h.world p hp hL).trans (h'.world p hp hL),
    fun r hr hL => (h.root r hr hL).trans (h'.root r hr hL)⟩

/-- Agreement on a whole tree is agreement on any place's ancestors. -/
theorem of_agree (h : Env.Agree L η η') (F : Pos) : Env.AgreeP L F η η' :=
  ⟨fun p _ hL => h.world p hL, fun r _ hL => h.root r hL⟩

/-- A smaller tree, and an ancestor's ancestors. -/
theorem anti {L₀ : Tree} {F₀ : Pos} (h : Env.AgreeP L F η η') (hL : L₀.Le L) (hF : F₀ <:+ F) :
    Env.AgreeP L₀ F₀ η η' :=
  ⟨fun p hp hp' => h.world p (hp.trans hF) (hL.sk.has p hp'),
    fun r hr hr' => h.root r (hr.trans hF) (hL.typed hr')⟩

/-- Into `□`: the new position goes to the same world. -/
theorem push {V : View} (h : Env.AgreeP V.tree V.focus η η') (f : Bool) (v : M.frame.W) :
    Env.AgreeP (V.push f).tree V.new (η.push V.new v) (η'.push V.new v) := by
  refine ⟨fun p hp hL => ?_, fun r hr hL => ?_⟩
  · simp only [Env.push]
    split_ifs with e
    · rfl
    · exact h.world p ((List.suffix_cons_iff.mp hp).resolve_left e)
        ((Tree.has_add hL).resolve_left e)
  · simp only [Env.push]
    split_ifs with e
    · rfl
    · exact h.root r ((List.suffix_cons_iff.mp hr).resolve_left e) (View.typed_push hL)

theorem openW {V : View} (h : Env.AgreeP V.tree V.focus η η') (y : VarSymb)
    (hy : ∃ X, V.Wit y X) : Env.AgreeP (V.openW y hy).tree (V.openW y hy).focus η η' :=
  ⟨fun p hp hL => h.world p hp (View.has_openW hL),
    fun r hr hL => h.root r hr (View.typed_openW hL)⟩

theorem set {Γ : Ctx} (h : Env.AgreeP Γ.tree Γ.focus η η') (T : VarType) (o : M.frame.Obj) :
    Env.AgreeP (Γ.bind T).tree (Γ.bind T).focus (η.set ⟨Γ.focus, .bnd Γ.sd⟩ o)
      (η'.set ⟨Γ.focus, .bnd Γ.sd⟩ o) := by
  refine ⟨fun p hp hL => h.world p hp (Ctx.has_bind hL), fun r hr hL => ?_⟩
  simp only [Env.set]
  split_ifs with e
  · rfl
  · exact h.root r hr (Ctx.typed_bind hL e)

theorem setAt {Γ : Ctx} (h : Env.AgreeP Γ.tree Γ.focus η η') (i : ℕ) (T : VarType)
    (o : M.frame.Obj) :
    Env.AgreeP (Γ.bindAt i T).tree (Γ.bindAt i T).focus (η.set ⟨Γ.node i, .bnd Γ.sd⟩ o)
      (η'.set ⟨Γ.node i, .bnd Γ.sd⟩ o) := by
  refine ⟨fun p hp hL => h.world p hp (Ctx.has_bindAt hL), fun r hr hL => ?_⟩
  simp only [Env.set]
  split_ifs with e
  · rfl
  · exact h.root r hr (Ctx.typed_bindAt hL e)

end Env.AgreeP

/-- ⭐**Agreeing environments give the same objects** at addresses through ancestors. -/
theorem Env.get_agreeP {L : Tree} {F : Pos} {η η' : Env M} (h : Env.AgreeP L F η η') :
    ∀ {v : VarSymb}, v.All (fun p => p <:+ F ∧ L.Has p) → L.Typed v.rt → η.get v = η'.get v
  | .root r, hv, ht => h.root r hv.1 ht
  | .step u s, hv, ht => by
      rw [Env.get_step, Env.get_step, Env.get_agreeP h hv.1 ht, h.world _ hv.2.1 hv.2.2]

section agree

variable (hB : ModalSys.B = false) (h5 : ModalSys.Five = false)
include hB h5

theorem Env.get_agreeP_ref {L : Tree} {F : Pos} {η η' : Env M} (h : Env.AgreeP L F η η')
    {v : VarSymb} {T : VarType} (hv : L.Ref v T) (hF : v.pos <:+ F) : η.get v = η'.get v :=
  Env.get_agreeP h (VarSymb.All.and ((Tree.Ref.anc hB h5 hv).imp fun _ hp => hp.trans hF)
    hv.all) hv.typed

theorem Env.get_agreeP_wit {L : Tree} {F : Pos} {η η' : Env M} (h : Env.AgreeP L F η η')
    {y : VarSymb} {X : VarType} (hy : L.Wit y X) (hF : y.pos <:+ F) : η.get y = η'.get y :=
  Env.get_agreeP h (VarSymb.All.and
    ((Tree.Wit.anc hB h5 hy).imp fun _ hp => hp.trans hF) hy.all) hy.typed

mutual
  theorem Func.interp_agreeP {V : View} {η η' : Env M} (h : Env.AgreeP V.tree V.focus η η') :
      {n : ℕ} → (g : Func σ V n) → Func.interp η g = Func.interp η' g
    | _, .F f => by
        simp only [Func.interp]; rw [h.world _ (List.suffix_refl _) V.here]
    | _, .eval g t => by
        simp only [Func.interp, Func.interp_agreeP h g, Term.interp_agreeP h t]

  /-- ⭐**Agreeing environments on the focus's ancestors give the same values.** -/
  theorem Term.interp_agreeP {V : View} {η η' : Env M} (h : Env.AgreeP V.tree V.focus η η') :
      {T : VarType} → (t : Term σ V T) → Term.interp η t = Term.interp η' t
    | _, .var v hv => Env.get_agreeP_ref hB h5 h hv.2 (by rw [hv.1])
    | _, .func f => by simp only [Term.interp, Func.interp_agreeP h f]
    | _, .unit => by
        simp only [Term.interp]; rw [h.world _ (List.suffix_refl _) V.here]
    | _, .pair s t => by
        simp only [Term.interp, Term.interp_agreeP h s, Term.interp_agreeP h t]
    | _, .boxtm t => by
        have ih : ∀ v, Term.interp (η.push V.new v) t = Term.interp (η'.push V.new v) t :=
          fun v => Term.interp_agreeP (h.push true v) t
        simp only [Term.interp, ih]
        rw [h.world _ (List.suffix_refl _) V.here]
    | _, .diatm y hy t => by
        have ih : ∀ v, Term.interp (η.push V.new v) t = Term.interp (η'.push V.new v) t :=
          fun v => Term.interp_agreeP ((h.push true v).openW y _) t
        have hg : ∀ v, (η.push V.new v).get y = (η'.push V.new v).get y := fun v =>
          hy.elim fun _ hX =>
            Env.get_agreeP_wit hB h5 (h.push true v) hX.1.2
              (by rw [hX.1.1]; exact List.suffix_refl _)
        simp only [Term.interp, ih, hg]
        rw [h.world _ (List.suffix_refl _) V.here]
end

theorem Rel.interp_agreeP {V : View} {η η' : Env M} (h : Env.AgreeP V.tree V.focus η η') :
    {n : ℕ} → (ρ : Rel σ V n) → Rel.interp η ρ = Rel.interp η' ρ
  | _, .R r => by simp only [Rel.interp]; rw [h.world _ (List.suffix_refl _) V.here]
  | _, .eval ρ t => by
      simp only [Rel.interp, Rel.interp_agreeP h ρ, Term.interp_agreeP hB h5 h t]

/-- ⭐⭐**Satisfaction reads only the focus's ancestors** (K, D, T, 4): environments that agree
    there satisfy the same formulas. -/
theorem sat_agreeP {Γ : Ctx} (φ : WFF σ Γ) :
    ∀ {η η' : Env M}, Env.AgreeP Γ.tree Γ.focus η η' → (sat η φ ↔ sat η' φ) := by
  induction φ with
  | atom ρ => intro η η' h; simp only [sat, Rel.interp_agreeP hB h5 h ρ]
  | eq s t =>
      intro η η' h
      simp only [sat, Term.interp_agreeP hB h5 h s, Term.interp_agreeP hB h5 h t]
  | top => intro _ _ _; exact Iff.rfl
  | bot => intro _ _ _; exact Iff.rfl
  | and φ ψ ihφ ihψ => intro η η' h; exact and_congr (ihφ h) (ihψ h)
  | or φ ψ ihφ ihψ => intro η η' h; exact or_congr (ihφ h) (ihψ h)
  | imp φ ψ ihφ ihψ => intro η η' h; exact imp_congr (ihφ h) (ihψ h)
  | @allAt Γ i hi T φ ih =>
      intro η η' h
      simp only [sat]
      rw [Frame.forall_dom (P := fun o => sat (η.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        Frame.forall_dom (P := fun o => sat (η'.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        h.world _ (Ctx.node_anc hB h5 Γ i) (Γ.has_node i)]
      exact forall_congr' fun o => imp_congr_right fun _ => imp_congr_right fun _ =>
        ih (h.setAt i T o)
  | @exAt Γ i hi T φ ih =>
      intro η η' h
      simp only [sat]
      rw [Frame.exists_dom (P := fun o => sat (η.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        Frame.exists_dom (P := fun o => sat (η'.set ⟨Γ.node i, .bnd Γ.sd⟩ o) φ),
        h.world _ (Ctx.node_anc hB h5 Γ i) (Γ.has_node i)]
      exact exists_congr fun o => and_congr_right fun _ => and_congr_right fun _ =>
        ih (h.setAt i T o)
  | @box Γ φ ih =>
      intro η η' h
      simp only [sat]
      rw [h.world _ (List.suffix_refl _) Γ.here]
      exact forall_congr' fun v => imp_congr_right fun _ => ih (h.push false v)
  | optx y hy φ ih =>
      intro η η' h
      simp only [sat]
      rw [hy.elim fun _ hX => Env.get_agreeP_wit hB h5 h hX.2 (by rw [hX.1])]
      exact and_congr_right fun _ => ih (h.openW y hy)
  | @up Γ hh φ ih =>
      intro η η' h
      refine ih (h.anti (Tree.Le.refl _) ?_)
      exact Tree.Arrow.anc hB h5 (Γ.walk.head_arrow hh)

end agree

end V13
