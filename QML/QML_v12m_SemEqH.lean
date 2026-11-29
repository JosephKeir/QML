import QML.QML_v12m_EqHDef
import QML.QML_v12m_SemHere

/-!
# QML v12m — `≡` is identity (the model class with `Opt` on)

⭐`Model.sat_eqH`: with `Opt` on, `t ≡ s` holds exactly when the two terms denote the same
object, at every type and across annotations (docs §12.4).  By recursion on the type.  At `◇`
types the formula says the two witnesses are present along the same arrows, with `≡` contents
there, and possible objects are their sections: with `Opt` on there are no shapes
(`ModalSys.shaped_false_of_opt`), so `Model.pos_inj` is extensional.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-- Agreement read backwards, along a weakening the other way. -/
theorem Env.Agree.flip {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W} {env : M.Env Γ w}
    {env' : M.Env Γ' w} (hag : Env.Agree h env env') (h' : Γ'.Le Γ) : Env.Agree h' env' env :=
  fun v T hv => (hag v T (h' v T hv)).symm

/-- ⭐**Keep along the identity, at any arrow** (T and 4 with `Opt`, docs §12.53): in the `□`
    view along `a`, the kept object's identity content is `x`'s content along `a`. -/
theorem Env.witT_boxPush_keep {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w) {x : VarSymb}
    {X : VarType} (hx : Γ.ref x = some (.VTypeDia X)) (a : M.frame.Acc w)
    (hk : ModalSys.keepOpt = true) (hz : Γ.boxIn.witT (.step x .keep) = some X)
    {c : M.frame.Back a} :
    (env.boxPush a c).witT (.step x .keep) hz = posPart (env.ref x hx) a := by
  obtain ⟨hk', -⟩ := ModalSys.keepOpt_flags hk
  obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk'
  unfold Env.witT
  have href : ∀ h, (env.boxPush a c).ref (.step x .keep) h =
      M.necEval (M.ops.posKeep hF (env.ref x hx)) a := fun _ => rfl
  rw [href, posPart_keep hF]
  obtain ⟨v, ⟨r⟩⟩ := a
  change posPart (env.ref x hx) ⟨v, ⟨M.frame.trans hF r (M.frame.refl hT v)⟩⟩ = _
  rw [M.frame.trans_refl hT hF]

/-- ⭐**`≡` is identity.** -/
theorem sat_eqH (hO : ModalSys.Opt = true) {d : ℕ} : ∀ {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (T : VarType) {a b : Ann T} (t : Term σ Γ T a) (s : Term σ Γ T b),
    M.sat env (eqH hO T t s : WFF σ Γ d) ↔ interp env t = interp env s
  | _, _, env, .Var, .var, .var, t, s => iff_of_eq (congrArg (M.sat env) (eqH_Var hO t s))
  | _, _, _, .VTypeOne, .one, .one, .unit, .unit => ⟨fun _ => rfl, fun _ => trivial⟩
  | _, _, env, .VTypeProd A B, .prod _ _, .prod _ _, .pair t₁ t₂, .pair s₁ s₂ => by
      change M.sat env (eqH hO A t₁ s₁) ∧ M.sat env (eqH hO B t₂ s₂) ↔
        (interp env t₁, interp env t₂) = (interp env s₁, interp env s₂)
      rw [sat_eqH hO env A t₁ s₁, sat_eqH hO env B t₂ s₂, Prod.mk.injEq]
  | _, w, env, .VTypeBox A, .box _, .box _, .boxtm t, .boxtm s => by
      change (∀ (w' : M.frame.Acc w) (c : M.frame.Back w'),
        M.sat (env.boxPush w' c) (eqH hO A t s)) ↔ _
      rw [forall_congr' fun w' => forall_congr' fun c => sat_eqH hO (env.boxPush w' c) A t s]
      constructor
      · intro hall
        apply M.nec_inj
        funext w'
        rw [box_beta env t w' (M.frame.someBack w'), box_beta env s w' (M.frame.someBack w')]
        exact hall w' _
      · intro heq w' c
        rw [← box_beta env t w' c, ← box_beta env s w' c, heq]
  | Γ, w, env, .VTypeDia A, .dia x _, .dia x' _, .diatm _ hx t, .diatm _ hx' s => by
      obtain ⟨X, hr⟩ := id hx
      obtain ⟨X', hr'⟩ := id hx'
      have hsh : ∀ hS : ModalSys.shaped = true,
          M.shape hS (interp env (Term.diatm x hx t)) =
            M.shape hS (interp env (Term.diatm x' hx' s)) :=
        fun hS => absurd hS (by rw [ModalSys.shaped_false_of_opt hO]; decide)
      by_cases hk : ModalSys.keepOpt = true
      · -- under T and 4 with `Opt`: the kept objects at the identity (`eqH_diaT`)
        rw [eqH_diaT hO hk hx hx' t s]
        obtain ⟨hk₁, -⟩ := ModalSys.keepOpt_flags hk
        obtain ⟨hT, hF⟩ := ModalSys.keepOnly_flags hk₁
        have hb : Γ.boxIn.witT (.step x .keep) = some X :=
          Ctx.witT_of hT hO ((Ctx.ref_nonproj _ rfl).trans (Ctx.boxIn_keep_of' hF hr rfl))
        have hb₀ : Γ.boxIn.witT (.step x' .keep) = some X' :=
          Ctx.witT_of hT hO ((Ctx.ref_nonproj _ rfl).trans (Ctx.boxIn_keep_of' hF hr' rfl))
        have hb' : (Γ.boxIn.optInT (.step x .keep)).witT (.step x' .keep) = some X' :=
          (Ctx.le_optInT _ _).witT hb₀
        have hW : ∀ a : M.frame.Acc w, (env.boxPush a).witT (.step x .keep) hb =
            posPart (env.ref x hr) a := fun a => Env.witT_boxPush_keep env hr a hk hb
        have hW' : ∀ a : M.frame.Acc w, (env.boxPush a).witT (.step x' .keep) hb₀ =
            posPart (env.ref x' hr') a := fun a => Env.witT_boxPush_keep env hr' a hk hb₀
        -- the second kept object read past the first
        have hW₁ : ∀ (a : M.frame.Acc w) (hd : ((env.boxPush a).witT (.step x .keep) hb).Dom),
            ((env.boxPush a).optPushT (.step x .keep) hb hd).witT (.step x' .keep) hb' =
              posPart (env.ref x' hr') a := fun a hd =>
          (Env.witT_agree (Env.agree_optPushT _ (Env.openedT_boxPush env a) hb hd) hb₀ hb').trans
            (hW' a)
        have key : ∀ (a : M.frame.Acc w) (hm : a ∈ (M.posEval (env.ref x hr)).1)
            (hm' : a ∈ (M.posEval (env.ref x' hr')).1)
            (hd : ((env.boxPush a).witT (.step x .keep) hb).Dom)
            (hd' : (((env.boxPush a).optPushT (.step x .keep) hb hd).witT (.step x' .keep)
              hb').Dom),
            M.sat (((env.boxPush a).optPushT (.step x .keep) hb hd).optPushT (.step x' .keep)
                hb' hd')
              (eqH hO A (Term.mono (Ctx.le_optInT _ _) (Term.mono (Ctx.le_diaIn_optInT hk _ x) t))
                (Term.mono ((Ctx.le_optInT _ _).optInT _)
                  (Term.mono (Ctx.le_diaIn_optInT hk _ x') s)) : WFF σ _ d) ↔
              interp (env.diaPush x hr ⟨a, hm⟩) t = interp (env.diaPush x' hr' ⟨a, hm'⟩) s := by
          intro a hm hm' hd hd'
          have hop₀ := Env.openedT_boxPush env a (c := M.frame.someBack _)
          have ag₁ := Env.agree_optPushT _ hop₀ hb hd
          have ag₂ := Env.agree_optPushT _ (hop₀.optPushT hb hd) hb' hd'
          have hd₀ : ((env.boxPush a).witT (.step x' .keep) hb₀).Dom := by rw [hW' a]; exact hm'
          have hc : (((env.boxPush a).optPushT (.step x .keep) hb hd).witT (.step x' .keep)
              hb').get hd' = ((env.boxPush a).witT (.step x' .keep) hb₀).get hd₀ :=
            Part.get_eq_get_of_eq _ _ (Env.witT_agree ag₁ hb₀ hb')
          have ag₂' := Env.optPushT_agree ag₁ hb₀ hd₀ hd' hc
          have dg₁ := Env.agree_optPushT_diaPush env hk hr ⟨a, hm⟩ hb hd (hW a)
          have dg₂ := Env.agree_optPushT_diaPush env hk hr' ⟨a, hm'⟩ hb₀ hd₀ (hW' a)
          rw [sat_eqH hO _ A, interp_mono ag₂,
            interp_mono (dg₁.flip (Ctx.le_diaIn_optInT hk _ x)), interp_mono ag₂',
            interp_mono (dg₂.flip (Ctx.le_diaIn_optInT hk _ x'))]
        constructor
        · intro hsat
          have hboth : ∀ a : M.frame.Acc w, a ∈ (M.posEval (env.ref x hr)).1 ∨
              a ∈ (M.posEval (env.ref x' hr')).1 →
              ∃ (hm : a ∈ (M.posEval (env.ref x hr)).1)
                (hm' : a ∈ (M.posEval (env.ref x' hr')).1),
                interp (env.diaPush x hr ⟨a, hm⟩) t = interp (env.diaPush x' hr' ⟨a, hm'⟩) s := by
            intro a hor
            obtain ⟨X₁, h₁, hd₁, X₂, h₂, hd₂, hin⟩ := hsat a (by back_scope) (hor.elim
              (fun hm => Or.inl ⟨X, hb, by rw [hW a]; exact hm, trivial⟩)
              (fun hm' => Or.inr ⟨X', hb₀, by rw [hW' a]; exact hm', trivial⟩))
            obtain rfl : X = X₁ := Option.some.inj (hb.symm.trans h₁)
            obtain rfl : X' = X₂ := Option.some.inj (hb'.symm.trans h₂)
            have hm : a ∈ (M.posEval (env.ref x hr)).1 := by rw [hW a] at hd₁; exact hd₁
            have hm' : a ∈ (M.posEval (env.ref x' hr')).1 := by
              rw [hW₁ a hd₁] at hd₂
              exact hd₂
            exact ⟨hm, hm', (key a hm hm' hd₁ hd₂).mp hin⟩
          refine M.pos_inj ?_ hsh
          rw [dia_beta env hx hr t, dia_beta env hx' hr' s]
          refine posSec_ext' (Set.ext fun a => ⟨fun hm => (hboth a (.inl hm)).2.1,
            fun hm' => (hboth a (.inr hm')).1⟩) fun a hm hm' => ?_
          exact (hboth a (.inl hm)).2.2
        · intro heq a c hor
          back_off c
          have hpos := congrArg M.posEval heq
          rw [dia_beta env hx hr t, dia_beta env hx' hr' s] at hpos
          obtain ⟨hE, hf⟩ := posSec_of_eq hpos
          have hE' : ∀ a, a ∈ (M.posEval (env.ref x hr)).1 ↔
              a ∈ (M.posEval (env.ref x' hr')).1 := fun a => by
            have hE₀ : (M.posEval (env.ref x hr)).1 = (M.posEval (env.ref x' hr')).1 := hE
            rw [hE₀]
          have hm : a ∈ (M.posEval (env.ref x hr)).1 := by
            rcases hor with ⟨X₁, h₁, hd₁, -⟩ | ⟨X₂, h₂, hd₂, -⟩
            · obtain rfl : X = X₁ := Option.some.inj (hb.symm.trans h₁)
              rw [hW a] at hd₁
              exact hd₁
            · obtain rfl : X' = X₂ := Option.some.inj (hb₀.symm.trans h₂)
              rw [hW' a] at hd₂
              exact (hE' a).mpr hd₂
          have hm' := (hE' a).mp hm
          have hd : ((env.boxPush a).witT (.step x .keep) hb).Dom := by rw [hW a]; exact hm
          have hd' : (((env.boxPush a).optPushT (.step x .keep) hb hd).witT (.step x' .keep)
              hb').Dom := by rw [hW₁ a hd]; exact hm'
          exact ⟨X, hb, hd, X', hb', hd', (key a hm hm' hd hd').mpr (hf a hm hm')⟩
      · have hk' : ModalSys.keepOpt = false := Bool.eq_false_iff.mpr hk
        rw [eqH_dia hO hx hx' t s hk']
        have hw : Γ.boxIn.wit x = some X := Ctx.boxIn_wit.mpr ⟨hO, hk', hr⟩
        have hw' : Γ.boxIn.wit x' = some X' := Ctx.boxIn_wit.mpr ⟨hO, hk', hr'⟩
        -- The inner `≡`, read in the two `◇` views.
        have key : ∀ (a : M.frame.Acc w) (c : M.frame.Back a)
            (hm : a ∈ (M.posEval (env.ref x hr)).1) (hm' : a ∈ (M.posEval (env.ref x' hr')).1),
            M.sat (((env.boxPush a c).optPush x hw hm).optPush x'
                ((Ctx.le_optIn _ x).wit _ _ hw') hm')
              (eqH hO A (Term.mono (Ctx.le_optIn _ x')
                  (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx hk') t))
                (Term.mono ((Ctx.le_optIn _ x).optIn x')
                  (Term.mono (Ctx.le_diaIn_boxIn_optIn' hO hx' hk') s)) : WFF σ _ d) ↔
              interp (env.diaPush x hr ⟨a, hm⟩ (M.frame.someBack a)) t =
                interp (env.diaPush x' hr' ⟨a, hm'⟩ (M.frame.someBack a)) s := by
          intro a c hm hm'
          rw [sat_eqH hO _ A,
            interp_mono (Env.agree_optPush _ ((Ctx.le_optIn _ x).wit _ _ hw') hm'),
            interp_mono (Env.diaPush_agree_optPush env hO hr ⟨a, hm⟩ (c := M.frame.someBack a)
              (c' := c) hk'),
            interp_mono (Env.optPush_agree (Env.agree_optPush (env.boxPush a c) hw hm) hw' hm' hm'
              rfl),
            interp_mono (Env.diaPush_agree_optPush env hO hr' ⟨a, hm'⟩ (c := M.frame.someBack a)
              (c' := c) hk')]
        constructor
        · intro hsat
          have hboth : ∀ a : M.frame.Acc w, a ∈ (M.posEval (env.ref x hr)).1 ∨
              a ∈ (M.posEval (env.ref x' hr')).1 →
              ∃ (hm : a ∈ (M.posEval (env.ref x hr)).1)
                (hm' : a ∈ (M.posEval (env.ref x' hr')).1),
                interp (env.diaPush x hr ⟨a, hm⟩ (M.frame.someBack a)) t =
                  interp (env.diaPush x' hr' ⟨a, hm'⟩ (M.frame.someBack a)) s := by
            intro a hor
            obtain ⟨X₁, h₁, hd₁, X₂, h₂, hd₂, hin⟩ := hsat a (M.frame.someBack a) (hor.elim
              (fun hm => Or.inl ⟨X, hw, hm, trivial⟩) (fun hm' => Or.inr ⟨X', hw', hm', trivial⟩))
            obtain rfl : X = X₁ := Option.some.inj (hw.symm.trans h₁)
            obtain rfl : X' = X₂ :=
              Option.some.inj (((Ctx.le_optIn _ x).wit _ _ hw').symm.trans h₂)
            exact ⟨hd₁, hd₂, (key a _ hd₁ hd₂).mp hin⟩
          refine M.pos_inj ?_ hsh
          rw [dia_beta env hx hr t (fun w₂ => M.frame.someBack w₂.1),
            dia_beta env hx' hr' s (fun w₂ => M.frame.someBack w₂.1)]
          refine posSec_ext' (Set.ext fun a => ⟨fun hm => (hboth a (.inl hm)).2.1,
            fun hm' => (hboth a (.inr hm')).1⟩) fun a hm hm' => ?_
          exact (hboth a (.inl hm)).2.2
        · intro heq a c hor
          have hpos := congrArg M.posEval heq
          rw [dia_beta env hx hr t (fun w₂ => M.frame.someBack w₂.1),
            dia_beta env hx' hr' s (fun w₂ => M.frame.someBack w₂.1)] at hpos
          obtain ⟨hE, hf⟩ := posSec_of_eq hpos
          have hE' : ∀ a, a ∈ (M.posEval (env.ref x hr)).1 ↔ a ∈ (M.posEval (env.ref x' hr')).1 :=
            fun a => by
              have hE₀ : (M.posEval (env.ref x hr)).1 = (M.posEval (env.ref x' hr')).1 := hE
              rw [hE₀]
          have hm : a ∈ (M.posEval (env.ref x hr)).1 := by
            rcases hor with ⟨X₁, h₁, hd₁, -⟩ | ⟨X₂, h₂, hd₂, -⟩
            · obtain rfl : X = X₁ := Option.some.inj (hw.symm.trans h₁)
              exact hd₁
            · obtain rfl : X' = X₂ := Option.some.inj (hw'.symm.trans h₂)
              exact (hE' a).mpr hd₂
          have hm' := (hE' a).mp hm
          exact ⟨X, hw, hm, X', (Ctx.le_optIn _ x).wit _ _ hw', hm',
            (key a c hm hm').mpr (hf a hm hm')⟩

end Model

end V12M
