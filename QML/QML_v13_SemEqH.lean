import QML.QML_v13_Full
import QML.QML_v13_SatSubst
import QML.QML_v13_EqH

/-!
# QML v13 — `≡` means identity

⭐`sat_eqH`: in every model, `t ≡ s` holds exactly when `t` and `s` have the same value (K's
edges).  At `□A` and `◇A` this is injective evaluation: a necessary object is its values at the
successors, a possible object its extent and its values there.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

/-- A possible object's content in `□`'s environment is present exactly in its extent. -/
theorem Env.get_push_dia_isSome {η : Env M} {f : ℕ} {e : VarSymb} (he : e.layer = f)
    {X : VarType} {p : M.frame.Pos X (η.world f)}
    (hx : η.get e = some ⟨η.world f, .VTypeDia X, p⟩) (v : M.frame.W) :
    ((η.push f v).get (.step e .dia)).isSome ↔ M.posExt p v := by
  by_cases hp : M.posExt p v
  · rw [Env.get_push_dia he hx hp]
    exact ⟨fun _ => hp, fun _ => rfl⟩
  · rw [Env.get_step, Env.get_push_of_some v hx (le_of_eq he), Option.bind_some]
    have hw : (η.push f v).world (VarSymb.step e .dia).layer.toNat = v := by
      rw [toNat_step_up rfl (by omega), he, Int.toNat_natCast]
      exact Env.push_world_succ η f v
    rw [hw, M.stepObj_dia_neg p hp]
    exact ⟨fun h => (by cases h), fun h => absurd h hp⟩

/-- The value of a pair. -/
theorem Term.interp_pair {η : Env M} {Γ : Ctx} {A B : VarType} {t : Term σ Γ A}
    {s : Term σ Γ B} {w : M.frame.W} {a : M.frame.Dom A w} {b : M.frame.Dom B w}
    (ht : Term.interp η t = some ⟨w, A, a⟩) (hs : Term.interp η s = some ⟨w, B, b⟩) :
    Term.interp η (Term.pair t s) =
      some ⟨w, .VTypeProd A B, ((a, b) : M.frame.Dom A w × M.frame.Dom B w)⟩ := by
  simp only [Term.interp, ht, hs, Option.bind_some, Frame.Obj.pair, Frame.Obj.as_mk,
    Option.map_some]

/-- ⭐**`≡` means identity**: in every model, `t ≡ s` holds iff `t` and `s` have the same value. -/
theorem sat_eqH [ModalSys.KEdges] :
    ∀ (T : VarType) {Γ : Ctx} {η : Env M}, η.Fits Γ.layers → ∀ (t s : Term σ Γ T) {d : ℕ},
      sat η (WFF.eqH T t s : WFF σ Γ d) ↔ Term.interp η t = Term.interp η s
  | .Var, Γ, η, hη, t, s, d => by
      obtain ⟨a, ha⟩ := Term.interp_typed M.full hη t
      simp only [WFF.eqH, sat]
      constructor
      · rintro ⟨o, h₁, h₂⟩
        exact h₁.trans h₂.symm
      · intro h
        exact ⟨_, ha, h ▸ ha⟩
  | .VTypeOne, Γ, η, hη, t, s, d => by
      obtain ⟨a, ha⟩ := Term.interp_typed M.full hη t
      obtain ⟨b, hb⟩ := Term.interp_typed M.full hη s
      simp only [WFF.eqH, sat, ha, hb, true_iff]
      rfl
  | .VTypeProd A B, Γ, η, hη, .pair t₁ t₂, .pair s₁ s₂, d => by
      obtain ⟨a₁, ha₁⟩ := Term.interp_typed M.full hη t₁
      obtain ⟨a₂, ha₂⟩ := Term.interp_typed M.full hη t₂
      obtain ⟨b₁, hb₁⟩ := Term.interp_typed M.full hη s₁
      obtain ⟨b₂, hb₂⟩ := Term.interp_typed M.full hη s₂
      simp only [WFF.eqH, sat]
      rw [sat_eqH A hη, sat_eqH B hη, Term.interp_pair ha₁ ha₂, Term.interp_pair hb₁ hb₂,
        ha₁, ha₂, hb₁, hb₂]
      constructor
      · rintro ⟨h₁, h₂⟩
        rw [Frame.Obj.mk_inj (Option.some.inj h₁), Frame.Obj.mk_inj (Option.some.inj h₂)]
      · intro h
        obtain ⟨e₁, e₂⟩ := Prod.mk.inj (Frame.Obj.mk_inj (Option.some.inj h) :
          ((a₁, a₂) : M.frame.Dom A _ × M.frame.Dom B _) = (b₁, b₂))
        rw [e₁, e₂]
        exact ⟨rfl, rfl⟩
  | .VTypeBox A, Γ, η, hη, .boxtm t, .boxtm s, d => by
      obtain ⟨n, hn⟩ := Term.interp_typed M.full hη (Term.boxtm t)
      obtain ⟨m, hm⟩ := Term.interp_typed M.full hη (Term.boxtm s)
      have hn' := hn
      have hm' := hm
      simp only [Term.interp] at hn' hm'
      obtain ⟨n₀, hn₀, sn⟩ := Model.boxVal_some hn'
      obtain ⟨m₀, hm₀, sm⟩ := Model.boxVal_some hm'
      cases hn₀
      cases hm₀
      simp only [WFF.eqH, sat]
      rw [hn, hm]
      constructor
      · intro h
        congr 3
        refine M.nec_inj fun v hv => Frame.Obj.mk_inj (Option.some.inj ?_)
        have hfit : (η.push Γ.focus v).Fits Γ.push.layers := by
          rw [Ctx.push_layers]; exact hη.push Γ.wf hv
        rw [← sn v hv, ← sm v hv]
        exact (sat_eqH A hfit t s).mp (h v hv)
      · intro h v hv
        have hfit : (η.push Γ.focus v).Fits Γ.push.layers := by
          rw [Ctx.push_layers]; exact hη.push Γ.wf hv
        rw [sat_eqH A hfit t s, sn v hv, sm v hv, Frame.Obj.mk_inj (Option.some.inj h)]
  | .VTypeDia A, Γ, η, hη, .diatm x hx t, .diatm x' hx' s, d => by
      obtain ⟨X, hX⟩ := hx
      obtain ⟨X', hX'⟩ := hx'
      obtain ⟨hxl, hxr⟩ := Ctx.ty_iff.mp hX
      obtain ⟨hxl', hxr'⟩ := Ctx.ty_iff.mp hX'
      obtain ⟨p₀, hp₀⟩ := (hη.get x).1 _ hxr
      obtain ⟨p₀', hp₀'⟩ := (hη.get x').1 _ hxr'
      obtain ⟨p, hp₁⟩ := Frame.exists_obj_of_eq
        (congrArg η.world (show x.layer.toNat = Γ.focus by rw [hxl, Int.toNat_natCast])) p₀
      obtain ⟨p', hp₁'⟩ := Frame.exists_obj_of_eq
        (congrArg η.world (show x'.layer.toNat = Γ.focus by rw [hxl', Int.toNat_natCast])) p₀'
      have hp : η.get x = some ⟨η.world Γ.focus, .VTypeDia X, p⟩ := by rw [hp₀, hp₁]
      have hp' : η.get x' = some ⟨η.world Γ.focus, .VTypeDia X', p'⟩ := by rw [hp₀', hp₁']
      obtain ⟨q, hq⟩ := Term.interp_typed M.full hη (Term.diatm x ⟨X, hX⟩ t)
      obtain ⟨q', hq'⟩ := Term.interp_typed M.full hη (Term.diatm x' ⟨X', hX'⟩ s)
      have hq₁ := hq
      have hq₁' := hq'
      simp only [Term.interp, hp, hp'] at hq₁ hq₁'
      obtain ⟨_, _, _, q₀, hpe, hqo, e₁, sq⟩ := Model.diaVal_some hq₁
      obtain ⟨_, _, _, q₀', hpe', hqo', e₂, sq'⟩ := Model.diaVal_some hq₁'
      cases hpe
      cases hpe'
      obtain rfl := Frame.Obj.mk_inj hqo
      obtain rfl := Frame.Obj.mk_inj hqo'
      have pres : ∀ v, ((η.push Γ.focus v).get (.step x .dia)).isSome ↔ M.posExt p v :=
        Env.get_push_dia_isSome hxl hp
      have pres' : ∀ v, ((η.push Γ.focus v).get (.step x' .dia)).isSome ↔ M.posExt p' v :=
        Env.get_push_dia_isSome hxl' hp'
      have hfit : ∀ v, M.frame.R (η.world Γ.focus) v → M.posExt p v → M.posExt p' v →
          (η.push Γ.focus v).Fits
            ((Γ.push.openW (.step x .dia)).openW (.step x' .dia)).layers := by
        intro v hv h₁ h₂
        rw [Ctx.openW_layers, Ctx.openW_layers, Ctx.push_layers]
        exact ((hη.push Γ.wf hv).openAt ((pres v).mpr h₁) _).openAt ((pres' v).mpr h₂) _
      simp only [WFF.eqH, sat, and_true]
      rw [hq, hq']
      constructor
      · intro h
        congr 3
        refine M.pos_inj (fun v => ⟨fun hv => ?_, fun hv => ?_⟩) fun v hv hv' => ?_
        · have hR := M.posExt_R p ((e₁ v).mp hv)
          obtain ⟨-, h₂, -⟩ := h v hR (Or.inl ((pres v).mpr ((e₁ v).mp hv)))
          exact (e₂ v).mpr ((pres' v).mp h₂)
        · have hR := M.posExt_R p' ((e₂ v).mp hv)
          obtain ⟨h₁, -, -⟩ := h v hR (Or.inr ((pres' v).mpr ((e₂ v).mp hv)))
          exact (e₁ v).mpr ((pres v).mp h₁)
        · have hR := M.posExt_R p ((e₁ v).mp hv)
          obtain ⟨h₁, h₂, h₃⟩ := h v hR (Or.inl ((pres v).mpr ((e₁ v).mp hv)))
          have := (sat_eqH A (hfit v hR ((pres v).mp h₁) ((pres' v).mp h₂)) _ _).mp h₃
          rw [Term.interp_mono, Term.interp_mono, sq v hv, sq' v hv'] at this
          exact Frame.Obj.mk_inj (Option.some.inj this)
      · intro h v hv hor
        have hqq := Frame.Obj.mk_inj (Option.some.inj h)
        have both : M.posExt p v ∧ M.posExt p' v := by
          rcases hor with h₁ | h₂
          · have := (e₁ v).mpr ((pres v).mp h₁)
            rw [hqq] at this
            exact ⟨(pres v).mp h₁, (e₂ v).mp this⟩
          · have := (e₂ v).mpr ((pres' v).mp h₂)
            rw [← hqq] at this
            exact ⟨(e₁ v).mp this, (pres' v).mp h₂⟩
        refine ⟨(pres v).mpr both.1, (pres' v).mpr both.2, ?_⟩
        rw [sat_eqH A (hfit v hv both.1 both.2), Term.interp_mono, Term.interp_mono,
          sq v ((e₁ v).mpr both.1), sq' v ((e₂ v).mpr both.2)]
        subst hqq
        rfl

end V13
