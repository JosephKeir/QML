import QML.QML_v14_Soundness
import QML.QML_v14_EqH

/-!
# QML v14 — `≡` means identity

As V13's `QML_v13_SemEqH`.  ⭐`sat_eqH`: in a full model, `t ≡ s` holds exactly when `t` and `s`
have the same value.  At `ν.B` and `◇A` this is injective evaluation: a `ν`-object is its values
at the successors, a possible object its extent and its contents there.
-/

namespace V14

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-! ## Values read through introductions -/

theorem Frame.Obj.mk_inj {F : Frame.{u} σ} {w : F.W} {S : SemTy F.W F.R} {x y : F.Dom w S}
    (h : (⟨w, S, x⟩ : F.Obj) = ⟨w, S, y⟩) : x = y :=
  eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).2

/-- `ν`'s new branch is not the root position. -/
theorem Env.ρ₀_push (η : Env M) {c : Pos} (hc : c ≠ []) (v : M.frame.W) :
    (η.push c v).ρ₀ = η.ρ₀ :=
  funext fun _ => if_neg (Ne.symm hc)

theorem Term.interp_pair {η : Env M} {V : View} {A B : Ty} {s : Term σ V A} {t : Term σ V B}
    {w : M.frame.W} {S T : SemTy M.frame.W M.frame.R} {a : M.frame.Dom w S} {b : M.frame.Dom w T}
    (hs : Term.interp η s = some ⟨w, S, a⟩) (ht : Term.interp η t = some ⟨w, T, b⟩) :
    Term.interp η (.pair s t) =
      some ⟨w, .prod S T, ((a, b) : M.frame.Dom w S × M.frame.Dom w T)⟩ := by
  simp only [Term.interp, hs, ht, Option.bind_some, Frame.Obj.pair, Frame.Obj.as_self,
    Option.map_some]

/-- A weakened term has the original's value. -/
theorem Term.interp_wkTo {η : Env M} {V W : View} (hf : W.focus = V.focus)
    (hle : V.tree.Le W.tree) {T : Ty} (t : Term σ V T) :
    Term.interp η (Term.wkTo hf hle t) = Term.interp η t := by
  unfold Term.wkTo
  rw [Term.interp_cast]
  exact Term.interp_move _ ⟨fun _ _ => rfl, fun _ _ => rfl⟩ t

/-- A `ν`-object's value, through its body. -/
theorem Term.interp_nu (η : Env M) {V : View} {B : Ty} (t : Term σ V (.nu B)) :
    Term.interp η t = M.nuVal (η.world V.focus)
      (fun v _ => η.semTy (Bnd.cons v η.ρ₀) (η.world V.focus) B)
      (fun v => Term.interp (η.push V.c v) t.nuBody) := by
  cases t with
  | nutm t₀ => simp only [Term.interp, Term.nuBody, Term.interp_cast]

/-- A possible object's value, through what it holds and its content. -/
theorem Term.interp_dia (η : Env M) {V : View} {A : Ty} (t : Term σ V (.dia A)) :
    Term.interp η t = M.diaVal (η.world V.focus) (fun v _ => η.semTy (Bnd.cons v η.ρ₀) v A)
      (fun v => ((η.push V.c v).get η.ρ₀ (V.contC t.diaHeld)).isSome)
      (fun v => Term.interp (η.push V.c v) t.diaBodyTm) := by
  cases t with
  | diatm x hx hA u => simp only [Term.interp, Term.diaHeld, Term.diaBodyTm, Term.interp_cast]

/-! ## `≡` -/

variable (hM : M.Full)
include hM

/-- ⭐**`≡` means identity**: in a full model, `t ≡ s` holds iff `t` and `s` have the same
    value. -/
theorem sat_eqH :
    ∀ (T : Ty) {Γ : Ctx} {η : Env M}, η.Fits Γ.tree → ∀ (t s : Term σ Γ.toView T),
      sat η (WFF.eqH T t s) ↔ Term.interp η t = Term.interp η s
  | .base, _, _, hη, t, s => by
      obtain ⟨a, ha⟩ := Term.interp_some hM t hη
      simp only [WFF.eqH, sat]
      constructor
      · rintro ⟨o, h₁, h₂⟩
        exact h₁.trans h₂.symm
      · intro h
        exact ⟨_, ha, h ▸ ha⟩
  | .unit, _, _, hη, t, s => by
      obtain ⟨a, ha⟩ := Term.interp_some hM t hη
      obtain ⟨b, hb⟩ := Term.interp_some hM s hη
      simp only [WFF.eqH, sat, ha, hb, true_iff]
      rfl
  | .prod A B, _, _, hη, .pair t₁ t₂, .pair s₁ s₂ => by
      obtain ⟨a₁, ha₁⟩ := Term.interp_some hM t₁ hη
      obtain ⟨a₂, ha₂⟩ := Term.interp_some hM t₂ hη
      obtain ⟨b₁, hb₁⟩ := Term.interp_some hM s₁ hη
      obtain ⟨b₂, hb₂⟩ := Term.interp_some hM s₂ hη
      simp only [WFF.eqH, sat]
      rw [sat_eqH A hη, sat_eqH B hη, Term.interp_pair ha₁ ha₂, Term.interp_pair hb₁ hb₂,
        ha₁, ha₂, hb₁, hb₂]
      constructor
      · rintro ⟨h₁, h₂⟩
        rw [Frame.Obj.mk_inj (Option.some.inj h₁), Frame.Obj.mk_inj (Option.some.inj h₂)]
      · intro h
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Frame.Obj.mk_inj (Option.some.inj h))
        rw [e₁, e₂]
        exact ⟨rfl, rfl⟩
  | .at _ A, Γ, _, hη, .atm p ha u, .atm _ _ v => by
      obtain ⟨a, hu⟩ := Term.interp_some hM u hη
      obtain ⟨b, hv⟩ := Term.interp_some hM v hη
      simp only [WFF.eqH, sat]
      rw [sat_eqH A (Γ := Γ.goto p ha) hη u v]
      simp only [Term.interp, hu, hv, Option.map_some]
      constructor
      · intro h
        have e : a = b := Frame.Obj.mk_inj (Option.some.inj h)
        rw [e]
      · intro h
        have e : a = b := Frame.Obj.mk_inj (S := .at _ _) (Option.some.inj h)
        rw [e]
  | .nu B, Γ, η, hη, t, s => by
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ t η hη)
      obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hM _ _ s η hη)
      rw [Term.interp_nu η t] at ho ⊢
      rw [Term.interp_nu η s] at ho' ⊢
      simp only [WFF.eqH, sat]
      have key : ∀ v, M.frame.R (η.world Γ.focus) v →
          (sat (η.push (Γ.newAt Γ.focus) v) (WFF.eqH (B.inst 0 Γ.toView.c)
            (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
              (Tree.le_add_thaw _ _) t.nuBody)
            (Term.wkTo (V := Γ.toView.child) (W := (Γ.nu Γ.focus Γ.here).toView) rfl
              (Tree.le_add_thaw _ _) s.nuBody)) ↔
            Term.interp (η.push Γ.toView.c v) t.nuBody =
              Term.interp (η.push Γ.toView.c v) s.nuBody) := fun v hv => by
        rw [sat_eqH _ (hη.push Γ.good Γ.here false hv), Term.interp_wkTo, Term.interp_wkTo]
      refine (forall₂_congr key).trans ⟨Model.nuVal_congr, fun h v hv => ?_⟩
      have eo : o = o' := Option.some.inj (ho.symm.trans (h.trans ho'))
      subst eo
      obtain ⟨n, rfl, hn⟩ := Model.nuVal_some ho
      obtain ⟨n', e', hn'⟩ := Model.nuVal_some ho'
      obtain rfl := Frame.Obj.mk_inj e'
      exact (hn v hv).trans (hn' v hv).symm
  | .dia A, Γ, η, hη, t, s => by
      have hc : Γ.toView.c ≠ [] := List.cons_ne_nil _ _
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp (hM _ _ t η hη)
      obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp (hM _ _ s η hη)
      rw [Term.interp_dia η t] at ho ⊢
      rw [Term.interp_dia η s] at ho' ⊢
      simp only [WFF.eqH, sat, and_true, Env.ρ₀_push η hc]
      have fit : ∀ v (hv : M.frame.R (η.world Γ.focus) v)
          (h₁ : ((η.push Γ.toView.c v).get η.ρ₀ (Γ.toView.contC t.diaHeld)).isSome)
          (h₂ : ((η.push Γ.toView.c v).get η.ρ₀ (Γ.toView.contC s.diaHeld)).isSome),
          (η.push Γ.toView.c v).Fits (Γ.diaXXCtx _ _ t.diaHeld_ty s.diaHeld_ty).tree :=
        fun v hv h₁ h₂ =>
          ((hη.push Γ.good Γ.here false hv).openW (y := Γ.cont t.diaHeld)
            (by rw [Env.ρ₀_push η hc]; exact h₁)).openW (y := Γ.cont s.diaHeld)
            (by rw [Env.ρ₀_push η hc]; exact h₂)
      constructor
      · intro h
        refine Model.diaVal_congr (fun v hv => ⟨fun h₁ => (h v hv (Or.inl h₁)).2.1,
          fun h₂ => (h v hv (Or.inr h₂)).1⟩) fun v hv h₁ => ?_
        obtain ⟨h₁', h₂', h₃⟩ := h v hv (Or.inl h₁)
        have := (sat_eqH _ (fit v hv h₁' h₂') _ _).mp h₃
        rwa [Term.interp_wkTo, Term.interp_wkTo] at this
      · intro h v hv hor
        have eo : o = o' := Option.some.inj (ho.symm.trans (h.trans ho'))
        subst eo
        obtain ⟨q, rfl, eq, iq⟩ := Model.diaVal_some ho
        obtain ⟨q', e', eq', iq'⟩ := Model.diaVal_some ho'
        obtain rfl := Frame.Obj.mk_inj e'
        have both : M.ext q v := by
          rcases hor with h₁ | h₂
          · exact (eq v).mpr ⟨hv, h₁⟩
          · exact (eq' v).mpr ⟨hv, h₂⟩
        have h₁ := ((eq v).mp both).2
        have h₂ := ((eq' v).mp both).2
        refine ⟨h₁, h₂, (sat_eqH _ (fit v hv h₁ h₂) _ _).mpr ?_⟩
        rw [Term.interp_wkTo, Term.interp_wkTo, iq v both, iq' v both]
  termination_by T => T.size
  decreasing_by
    all_goals simp only [Ty.size, Ty.size_inst]
    all_goals omega

end V14
