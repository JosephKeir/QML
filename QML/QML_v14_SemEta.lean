import QML.QML_v14_SemFits
import QML.QML_v14_SemEqH

/-!
# QML v14 — an η-expanded address means the address's object

`Term.interp_eta`: in a fitting environment, the η-expansion of a typed address (`Term.eta`) has
the object at the address (`Env.get`).  At `ν` and `◇` this is the extensionality of the carriers
(`Model.ev_inj`, `Model.pos_inj`, through `Model.nuVal_eq`, `Model.diaVal_eq`).  Used by the onto
laws (step 5c), whose formulas compare η-expanded slots.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature}

/-! ## Objects from their values -/

theorem Model.nuVal_eq (M : Model σ) {w : M.frame.W} {F : M.frame.W → SemTy M.frame.W}
    {I : M.frame.W → Option M.frame.Obj} (q : M.frame.Nec w F)
    (hq : ∀ v hv, I v = some ⟨w, F v, M.ev q v hv⟩) : M.nuVal w F I = some ⟨w, .nu w F, q⟩ := by
  have h : ∃ q : M.frame.Nec w F, ∀ v hv, I v = some ⟨w, F v, M.ev q v hv⟩ := ⟨q, hq⟩
  unfold Model.nuVal
  rw [dif_pos h]
  have e : h.choose = q := M.ev_inj fun v hv =>
    Frame.Obj.mk_inj (F := M.frame) (Option.some.inj ((h.choose_spec v hv).symm.trans (hq v hv)))
  rw [e]

theorem Model.diaVal_eq (M : Model σ) {w : M.frame.W} {F : M.frame.W → SemTy M.frame.W}
    {E : M.frame.W → Prop} {I : M.frame.W → Option M.frame.Obj} (q : M.frame.Pos w F)
    (hE : ∀ v, M.ext q v ↔ M.frame.R w v ∧ E v)
    (hI : ∀ v hv, I v = some ⟨v, F v, M.cont q v hv⟩) :
    M.diaVal w F E I = some ⟨w, .dia w F, q⟩ := by
  have h : ∃ q : M.frame.Pos w F, (∀ v, M.ext q v ↔ M.frame.R w v ∧ E v) ∧
      ∀ v (hv : M.ext q v), I v = some ⟨v, F v, M.cont q v hv⟩ := ⟨q, hE, hI⟩
  unfold Model.diaVal
  rw [dif_pos h]
  have e : h.choose = q := M.pos_inj (fun v => (h.choose_spec.1 v).trans (hE v).symm)
    fun v hp hq => Frame.Obj.mk_inj (F := M.frame)
      (Option.some.inj ((h.choose_spec.2 v hp).symm.trans (hI v hq)))
  rw [e]

/-! ## η-expansions -/

variable {M : Model.{u} σ}

/-- A typed address at the focus has an object of its type there. -/
theorem Env.Fits.get_at {η : Env M} {V : View} (hη : η.Fits V.tree) {w : Addr} {T : Ty}
    (hw : V.Ty w T) :
    ∃ x : M.frame.Dom (η.world V.focus) (η.sem (η.world V.focus) T),
      η.get η.ρ₀ w = some ⟨_, _, x⟩ := by
  have := hη.get w T hw.2
  rw [hw.1] at this
  exact this

/-- Terms equal up to their types have one value. -/
theorem Term.interp_heq' {η : Env M} {V : View} {T T' : Ty} (eT : T = T') {t : Term σ V T}
    {t' : Term σ V T'} (h : HEq t t') : Term.interp η t = Term.interp η t' := by
  subst eT
  cases h
  rfl

theorem Term.interp_cast_nu {η : Env M} {V : View} {B' B : Ty} (e : B'.abst 0 V.c = B)
    (t : Term σ V.child B') :
    Term.interp η (e ▸ Term.nutm t : Term σ V (.nu B)) = Term.interp η (Term.nutm t) := by
  subst e
  rfl

theorem Term.interp_cast_dia {η : Env M} {V : View} {A' A : Ty} (e : A'.abst 0 V.c = A)
    (x : Addr) (hx : ∃ X, V.Ty x (.dia X)) (hA : V.child.tree.WfTy V.c A')
    (t : Term σ (V.diaBody x hx) A') :
    Term.interp η (e ▸ Term.diatm x hx hA t : Term σ V (.dia A)) =
      Term.interp η (Term.diatm x hx hA t) := by
  subst e
  rfl

open Classical in
/-- ⭐**An η-expanded address has the address's object.** -/
theorem Term.interp_eta (η : Env M) : ∀ (T : Ty) {V : View} (w : Addr) (hw : V.Ty w T)
    (hT : V.tree.WfTy V.focus T), η.Fits V.tree →
    Term.interp η (Term.eta (σ := σ) T w hw hT) = η.get η.ρ₀ w
  | .base, V, w, hw, hT, _ => by rw [Term.eta]; rfl
  | .unit, V, w, hw, hT, hη => by
      obtain ⟨x, hx⟩ := hη.get_at hw
      rw [Term.eta, hx]
      rfl
  | .prod A B, V, w, hw, hT, hη => by
      obtain ⟨x, hx⟩ := hη.get_at hw
      have hx' : η.get η.ρ₀ w = some ⟨η.world V.focus,
          .prod (η.sem (η.world V.focus) A) (η.sem (η.world V.focus) B), x⟩ := hx
      rw [Term.eta]
      simp only [Term.interp]
      rw [Term.interp_eta η A _ _ _ hη, Term.interp_eta η B _ _ _ hη]
      simp only [Env.get, hx', Option.bind_some, Model.stepObj, Frame.Obj.pair,
        Frame.Obj.as_self, Option.map_some]
      rfl
  | .nu B, V, w, hw, hT, hη => by
      obtain ⟨x, hx⟩ := hη.get_at hw
      have hx' : η.get η.ρ₀ w = some ⟨η.world V.focus, .nu (η.world V.focus)
          (fun v => η.semTy (Bnd.cons v η.ρ₀) (η.world V.focus) B), x⟩ := hx
      have e : (B.inst 0 V.c).abst 0 V.c = B :=
        Ty.abst_inst (V.not_has_bd V.focus) 0 B (V.good.ref hw.2).2
      have hs := (V.good.ref hw.2).1
      rw [Term.eta]
      erw [Term.interp_cast_nu]
      simp only [Term.interp]
      rw [hx', e]
      refine Model.nuVal_eq M x fun v hv => ?_
      rw [Term.interp_eta (η.push V.c v) _ (V := V.child) _ _ _ (hη.push V.good V.here true hv)]
      have hv' : (η.push V.c v).wsem (η.push V.c v).ρ₀ (.free V.c) = v := if_pos rfl
      change ((η.push V.c v).get _ w).bind _ = _
      rw [← (Env.Agree.push_self η (V.not_has_bd V.focus) v).get hs, hx', Option.bind_some]
      rw [M.stepObj_app _ x (.free V.c) (by rw [hv']; exact hv)]
      generalize (η.push V.c v).wsem (η.push V.c v).ρ₀ (.free V.c) = W at hv' ⊢
      subst hv'
      rfl
  | .at (.free t) A, V, w, hw, hT, hη => by
      obtain ⟨x, hx⟩ := hη.get_at hw
      have hx' : η.get η.ρ₀ w = some ⟨η.world V.focus,
          .at (η.world t) (η.sem (η.world t) A), x⟩ := hx
      rw [Term.eta]
      simp only [Term.interp]
      rw [Term.interp_eta η A (V := V.at t hT.at_inv.1.has.2) _ _ _ hη]
      simp only [Env.get, hx', Option.bind_some, Model.stepObj, Option.map_some]
  | .at (.bnd _) _, _, _, _, hT, _ => absurd hT Tree.WfTy.not_at_bnd
  | .dia A, V, w, hw, hT, hη => by
      obtain ⟨x, hx⟩ := hη.get_at hw
      have hx' : η.get η.ρ₀ w = some ⟨η.world V.focus, .dia (η.world V.focus)
          (fun v => η.semTy (Bnd.cons v η.ρ₀) v A), x⟩ := hx
      have e : (A.inst 0 V.c).abst 0 V.c = A :=
        Ty.abst_inst (V.not_has_bd V.focus) 0 A (V.good.ref hw.2).2
      have hs := (V.good.ref hw.2).1
      have hc : V.c ≠ [] := List.cons_ne_nil _ _
      have key : ∀ v, (η.push V.c v).get η.ρ₀ (V.contC w) =
          if h : M.ext x v then (some ⟨v, _, M.cont x v h⟩ : Option M.frame.Obj) else none :=
          fun v => by
        have hv' : (η.push V.c v).wsem (η.push V.c v).ρ₀ (.free V.c) = v := if_pos rfl
        conv_lhs => rw [← Env.ρ₀_push η hc v]
        change ((η.push V.c v).get _ w).bind _ = _
        rw [← (Env.Agree.push_self η (V.not_has_bd V.focus) v).get hs, hx', Option.bind_some]
        simp only [Model.stepObj]
        generalize (η.push V.c v).wsem (η.push V.c v).ρ₀ (.free V.c) = W at hv' ⊢
        subst hv'
        rfl
      rw [Term.eta]
      erw [Term.interp_cast_dia]
      simp only [Term.interp]
      rw [hx', e]
      refine Model.diaVal_eq M x (fun v => ?_) (fun v hv => ?_)
      · rw [key]
        by_cases h : M.ext x v
        · simp [h, M.ext_R x h]
        · simp [h]
      · have hsome : ((η.push V.c v).get (η.push V.c v).ρ₀ (V.contC w)).isSome := by
          rw [Env.ρ₀_push η hc v, key, dif_pos hv]; rfl
        rw [Term.interp_eta (η.push V.c v) _ (V := V.diaBody w ⟨A, hw⟩) _ _ _
          ((hη.push V.good V.here true (M.ext_R x hv)).openW hsome), Env.ρ₀_push η hc v, key,
          dif_pos hv]
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

end V14
