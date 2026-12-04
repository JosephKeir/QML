import QML.QML_v13_SatSubst

/-!
# QML v13 — `≡` means identity

⭐`sat_eqH`: in a model proper, `t ≡ s` holds exactly when `t` and `s` have the same value.  At `□A`
and `◇A` this is injective evaluation: a necessary object is its values at the successors, a
possible object its extent and its values there.
-/

namespace V13

universe u

set_option linter.unusedSectionVars false

variable [ModalSys] {σ : Signature} {M : Model.{u} σ}

theorem Term.interp_pair {η : Env M} {V : View} {A B : VarType} {s : Term σ V A}
    {t : Term σ V B} {w : M.frame.W} {a : M.frame.Dom A w} {b : M.frame.Dom B w}
    (hs : Term.interp η s = some ⟨w, A, a⟩) (ht : Term.interp η t = some ⟨w, B, b⟩) :
    Term.interp η (.pair s t) =
      some ⟨w, .VTypeProd A B, ((a, b) : M.frame.Dom A w × M.frame.Dom B w)⟩ := by
  simp only [Term.interp, hs, ht, Option.bind_some, Frame.Obj.pair, Frame.Obj.as_mk,
    Option.map_some]

variable (hM : M.Full)
include hM

/-- ⭐**`≡` means identity**: in a model proper, `t ≡ s` holds iff `t` and `s` have the same
    value. -/
theorem sat_eqH :
    ∀ (T : VarType) {Γ : Ctx} {η : Env M}, η.Fits Γ.tree → ∀ (t s : Term σ Γ.toView T),
      sat η (WFF.eqH T t s) ↔ Term.interp η t = Term.interp η s
  | .Var, Γ, η, hη, t, s => by
      obtain ⟨a, ha⟩ := Term.interp_typed hM hη t
      simp only [WFF.eqH, sat]
      constructor
      · rintro ⟨o, h₁, h₂⟩
        exact h₁.trans h₂.symm
      · intro h
        exact ⟨_, ha, h ▸ ha⟩
  | .VTypeOne, Γ, η, hη, t, s => by
      obtain ⟨a, ha⟩ := Term.interp_typed hM hη t
      obtain ⟨b, hb⟩ := Term.interp_typed hM hη s
      simp only [WFF.eqH, sat, ha, hb, true_iff]
      rfl
  | .VTypeProd A B, Γ, η, hη, .pair t₁ t₂, .pair s₁ s₂ => by
      obtain ⟨a₁, ha₁⟩ := Term.interp_typed hM hη t₁
      obtain ⟨a₂, ha₂⟩ := Term.interp_typed hM hη t₂
      obtain ⟨b₁, hb₁⟩ := Term.interp_typed hM hη s₁
      obtain ⟨b₂, hb₂⟩ := Term.interp_typed hM hη s₂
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
  | .VTypeBox A, Γ, η, hη, .boxtm t, .boxtm s => by
      obtain ⟨n, hn⟩ := Term.interp_typed hM hη (Term.boxtm t)
      obtain ⟨m, hm⟩ := Term.interp_typed hM hη (Term.boxtm s)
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
        have hfit := hη.push (V := Γ.toView) false hv
        rw [← sn v hv, ← sm v hv]
        have := (sat_eqH A hfit _ _).mp (h v hv)
        rwa [Term.interp_mono, Term.interp_mono] at this
      · intro h v hv
        have hfit := hη.push (V := Γ.toView) false hv
        rw [sat_eqH A hfit, Term.interp_mono, Term.interp_mono, sn v hv, sm v hv,
          Frame.Obj.mk_inj (Option.some.inj h)]
  | .VTypeDia A, Γ, η, hη, .diatm y hy t, .diatm y' hy' s => by
      obtain ⟨q, hq⟩ := Term.interp_typed hM hη (Term.diatm y hy t)
      obtain ⟨q', hq'⟩ := Term.interp_typed hM hη (Term.diatm y' hy' s)
      have hq₁ := hq
      have hq₁' := hq'
      simp only [Term.interp] at hq₁ hq₁'
      obtain ⟨q₀, hqo, e₁, sq⟩ := Model.diaVal_some hq₁
      obtain ⟨q₀', hqo', e₂, sq'⟩ := Model.diaVal_some hq₁'
      obtain rfl := Frame.Obj.mk_inj hqo
      obtain rfl := Frame.Obj.mk_inj hqo'
      have hfit : ∀ v, M.posExt q v → M.posExt q' v →
          (η.push Γ.new v).Fits (Γ.pushWW y y' hy hy').tree := by
        intro v h₁ h₂
        exact ((hη.push (V := Γ.toView) false ((e₁ v).mp h₁).1).openW (View.Poss.witF hy)
          ((e₁ v).mp h₁).2).openW (Ctx.witF₂ hy hy') ((e₂ v).mp h₂).2
      simp only [WFF.eqH, sat, and_true]
      rw [hq, hq']
      constructor
      · intro h
        congr 3
        refine M.pos_inj (fun v => ⟨fun hv => ?_, fun hv => ?_⟩) fun v hv hv' => ?_
        · obtain ⟨hR, h₁⟩ := (e₁ v).mp hv
          exact (e₂ v).mpr ⟨hR, (h v hR (Or.inl h₁)).2.1⟩
        · obtain ⟨hR, h₂⟩ := (e₂ v).mp hv
          exact (e₁ v).mpr ⟨hR, (h v hR (Or.inr h₂)).1⟩
        · obtain ⟨hR, h₁⟩ := (e₁ v).mp hv
          obtain ⟨-, -, h₃⟩ := h v hR (Or.inl h₁)
          have := (sat_eqH A (hfit v hv hv') _ _).mp h₃
          rw [Term.interp_mono, Term.interp_mono, sq v hv, sq' v hv'] at this
          exact Frame.Obj.mk_inj (Option.some.inj this)
      · intro h v hv hor
        have hqq := Frame.Obj.mk_inj (Option.some.inj h)
        have both : M.posExt q v ∧ M.posExt q' v := by
          rcases hor with h₁ | h₂
          · have := (e₁ v).mpr ⟨hv, h₁⟩
            exact ⟨this, hqq ▸ this⟩
          · have := (e₂ v).mpr ⟨hv, h₂⟩
            exact ⟨hqq ▸ this, this⟩
        refine ⟨((e₁ v).mp both.1).2, ((e₂ v).mp both.2).2, ?_⟩
        rw [sat_eqH A (hfit v both.1 both.2), Term.interp_mono, Term.interp_mono, sq v both.1,
          sq' v both.2]
        subst hqq
        rfl

end V13
