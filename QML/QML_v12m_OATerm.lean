import QML.QML_v12m_OAModel
import QML.QML_v12m_GTrPathA

/-!
# QML v12m — the model for K4 and KD4 with `◇⁰`: the truth lemma for terms

As `OGTerm`, with arrow witnesses (docs §12.57, step 4):
* Reading at the end's arrow name is a chain (`oardC`: raise the stage, read at the name —
  `GTr.rdD`), so a possible term's content along a path is its translation into the arrow view
  (`ptrXAC`) followed by it (`oaContent_app`).
* `OAAgree C env`: every address reads as the denotation of its η-expansion translated by `C`.
  It passes into `□` along an arrow (`oaagree_boxPush`) and into `◇_x` along an arrow of `x`'s
  extent (`oaagree_diaPush`): the view's content `x.dia` is the content along the arrow.
* ⭐`interp_oatr`: in an environment agreeing with a chain, a term's value is the denotation of
  its translation — by induction on the term alone.
* ⭐`oacanonEnv`: the canonical environment — every address its η-expansion's denotation, and
  every witness root present exactly when the arrow witness is, with its name's denotation
  (`oacanonWit`).  `interp_oacanon`: the lemma for it.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hwa : ModalSys.arrowWit = true) (hM₀ : Theory.IsMCS M₀)

/-! ## Reading at the name, as a chain -/

/-- ⭐Reading the end's arrow view at its arrow name, as a chain: raise the stage past the name,
    read at the name. -/
noncomputable def oardC {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OAMem hwa hM₀ s t P h x) (i : ℕ) :
    GTr σ ((ctxOfE (glat t (pstg s t P h i))).optIn (awt s t P h x))
      (ctxOfE (glat t (max (pstg s t P h i) hm.name.i₀))) :=
  .mono (((gw hM₀ t).le (le_max_left _ _)).optIn _)
    (.rdD (oaO hwa) (ModalSys.T_false_of_arrowWit hF hwa)
      (TCanon.readsNameInD (Ctx.Flat.noTopDia (BWorld.flat _ _))
        (hm.name.decl (le_max_right _ _)) (hm.name.declName (le_max_right _ _))) (.nil _))

variable {hwa hM₀}

/-- A possible term's content: its translation into the arrow view, read at the name. -/
theorem oaContent_eq {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OAMem hwa hM₀ s t P h x) (hP : PathOk P) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    oaContent hwa hm hP hx b = (oardC hwa hM₀ hm i).app (pTrXA hwa hM₀ s t P h hP i x hx b).2 :=
  rfl

/-- ⭐A possible term's content along a member of its extent, as a chain. -/
theorem oaContent_app {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OAMem hwa hM₀ s t P h x) (hP : PathOk P) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).diaIn x) A a) :
    oaContent hwa hm hP hx b =
      ((ptrXAC hwa hM₀ s t P h hP i x hx).comp (oardC hwa hM₀ hm i)).app b := by
  rw [GTr.app_comp, ← pTrXA_app]
  rfl

/-- Equal possible objects have equal contents. -/
theorem oa_pos_ext_c {s : GW hF M₀} {A : VarType} {o o' : OARDom hM₀ (.VTypeDia A) s}
    (e : o = o') (b : GAcc hF M₀ s) (h : b ∈ o.E) (h' : b ∈ o'.E) :
    o.c ⟨b, h⟩ = o'.c ⟨b, h'⟩ := by
  subst e
  rfl

/-! ## Agreement through a chain -/


variable (hwa hM₀) in
/-- ⭐**Agreement through a chain**: every address reads as the denotation of its η-expansion
    translated by the chain. -/
def OAAgree {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (oamodel hF hwa hM₀).Env Γ w) : Prop :=
  ∀ v T (hv : Γ.ref v = some T), env.ref v hv =
    oatoDom hwa hM₀ T w (oaden hwa hM₀ w k (Ctx.Le.refl _) (C.app (Term.eta v T hv)).2)
      (oadefinable_den _ _)

/-- Agreement at the visible addresses gives agreement at every reachable one. -/
theorem oaagree_of_raw {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (oamodel hF hwa hM₀).Env Γ w)
    (h : ∀ v T (hlp : v.lastProj = false) (hv : Γ v = some T), env v T hv =
      oatoDom hwa hM₀ T w (oaden hwa hM₀ w k (Ctx.Le.refl _)
        (C.app (Term.eta v T ((Ctx.ref_nonproj Γ hlp).trans hv))).2) (oadefinable_den _ _)) :
    OAAgree hwa hM₀ C env := by
  intro v
  induction v with
  | root r => intro T hv; exact h _ _ rfl hv
  | step v st ih =>
      intro T hv
      by_cases hs : st.isStruct = true
      · rw [Model.Env.ref, dif_pos hs]
        split
        · rename_i U hU
          rw [ih U hU]
          have hT' : U.step st = some T := by
            rw [Ctx.ref_step_proj _ _ hs, hU] at hv
            exact hv
          cases st with
          | fst =>
              cases U <;> simp only [VarType.step, reduceCtorEq, Option.some.injEq] at hT'
              subst hT'
              exact oatoDom_congr (congrArg Prod.fst (oaden_sigma (Ctx.Le.refl _)
                (GTr.app_pair C _ _))) _ _
          | snd =>
              cases U <;> simp only [VarType.step, reduceCtorEq, Option.some.injEq] at hT'
              subst hT'
              exact oatoDom_congr (congrArg Prod.snd (oaden_sigma (Ctx.Le.refl _)
                (GTr.app_pair C _ _))) _ _
          | here =>
              cases U <;> simp only [VarType.step, reduceCtorEq] at hT'
              obtain ⟨hT₁, -⟩ := VarType.step_here hT'
              exact (oa_absurdT hwa hF hT₁).elim
          | box => cases hs
          | dia => cases hs
          | keep => cases hs
          | up _ _ => cases hs
          | «at» => cases hs
        · rename_i hU
          rw [Ctx.ref_step_proj _ _ hs, hU] at hv
          cases hv
      · rw [Model.Env.ref, dif_neg hs]
        exact h _ _ (show (VarSymb.step v st).lastProj = false from
          Bool.eq_false_iff.mpr hs) _

/-- ⭐Agreement passes into `□` along an arrow, the chain growing by the arrow's path. -/
theorem oaagree_boxPush {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (oamodel hF hwa hM₀).Env Γ w) (hag : OAAgree hwa hM₀ C env) (a : GAcc hF M₀ w) :
    OAAgree hwa hM₀ (C.box.comp (ptrCA hwa hM₀ w a.1 (pathOf a.2.down) (pathOf_eq a.2.down)
      (pathOf_ok a.2.down) k)) (env.boxPush a) := by
  refine oaagree_of_raw _ _ fun v T hlp hv => ?_
  match v, hv with
  | .step u .box, hv =>
      have hu : Γ.ref u = some (.VTypeBox T) := Ctx.boxIn_step_box hv
      have hk : ModalSys.keepOnly = false := by
        cases hk : ModalSys.keepOnly
        · rfl
        · change (if ModalSys.keepOnly then none else _) = _ at hv
          rw [if_pos hk] at hv
          cases hv
      change (oamodel hF hwa hM₀).necEval (env.ref u hu) a = _
      rw [hag u _ hu]
      refine oatoDom_congr ?_ _ _
      rw [GTr.app_comp, ← pTrA_app]
      refine (congrFun (oaden_sigma (Ctx.Le.refl _) (GTr.app_boxtm C _)) a).trans ?_
      change oaden hwa hM₀ a.1 _ (Ctx.Le.refl _) (pTrA hwa hM₀ w a.1 _ _ _ k
        (Term.mono (Ctx.Le.refl _).boxIn
          (C.box.app (Term.eta u.inner T (Ctx.ref_inner hu))).2)).2 = _
      rw [Term.mono_refl]
      exact oaden_sigma _ (pTrA_sigma hwa hM₀ _ _ _ _ _ _
        (C.box.app_sigma (Term.eta_congr (VarSymb.inner_box hk) T _ _)))
  | .step u .keep, hv =>
      obtain ⟨hF', hu, hkp⟩ := Ctx.boxIn_keep hv
      change (oamodel hF hwa hM₀).necEval (GFunc.eval (oaops hF hwa hM₀)
        (GFunc.keep hF' hkp) w (env.ref u hu)) a = _
      rw [hag u _ hu, oaeval_toDom]
      refine oatoDom_congr ?_ _ _
      change (oarawEval hwa hM₀ (GFunc.keep hF' hkp) w (oaden hwa hM₀ w k (Ctx.Le.refl _)
        (C.app (Term.eta u T hu)).2)) a = _
      rw [← oaden_applyG, GTr.app_comp, ← pTrA_app]
      refine (congrFun (oaden_sigma (Ctx.Le.refl _) ((GTr.applyG_app _ C _).trans
        ((C.app_sigma (applyG_keep_eta (hF := hF) hkp u hu)).trans
          (GTr.app_boxtm C _)))) a).trans ?_
      change oaden hwa hM₀ a.1 _ (Ctx.Le.refl _) (pTrA hwa hM₀ w a.1 _ _ _ k
        (Term.mono (Ctx.Le.refl _).boxIn (C.box.app (Term.eta (.step u .keep) T _)).2)).2 = _
      rw [Term.mono_refl]
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .dia, hv => cases hv
  | .step _ .here, hv => cases hv
  | .step _ .at, hv => cases hv

/-- The `□` part of a witness's view reads, along an arrow of the witness's extent, as along the
    plain arrow: a `□` view's term read at the name is itself (`oaContent_box`). -/
theorem oaagree_diaPush_box {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (oamodel hF hwa hM₀).Env Γ w) (hag : OAAgree hwa hM₀ C env) {x : VarSymb}
    {X : VarType} (hr : Γ.ref x = some (.VTypeDia X)) (a : GAcc hF M₀ w)
    (hm : OAMem hwa hM₀ w a.1 (pathOf a.2.down) (pathOf_eq a.2.down) (C.idx x))
    (v : VarSymb) {T : VarType} (hv : Γ.boxIn.ref v = some T)
    (hv' : (Γ.diaIn x).ref v = some T) :
    (env.boxPush a).ref v hv =
      oatoDom hwa hM₀ T a.1 (oaden hwa hM₀ a.1 _ (Ctx.Le.refl _)
        ((((C.dia x ⟨X, hr⟩).comp (ptrXAC hwa hM₀ w a.1 (pathOf a.2.down) (pathOf_eq a.2.down)
          (pathOf_ok a.2.down) k (C.idx x) (C.idx_decl ⟨X, hr⟩))).comp
            (oardC hwa hM₀ hm k)).app (Term.eta v T hv')).2) (oadefinable_den _ _) := by
  rw [oaagree_boxPush C env hag a v T hv]
  refine oatoDom_congr ?_ _ _
  rw [GTr.app_comp, GTr.app_comp, GTr.app_comp, ← pTrA_app, ← pTrXA_app,
    ← oaContent_eq hm (pathOf_ok a.2.down) (C.idx_decl ⟨X, hr⟩)]
  have h₁ := (GTr.dia_box_mono C x ⟨X, hr⟩ (Term.eta v T hv)).symm.trans
    ((C.dia x _).app_sigma (congrArg (Sigma.mk _) (Term.mono_eta _ _ _ _)))
  rw [← oaContent_sigma hm _ _ h₁]
  exact (oaContent_box (pathOf_ok a.2.down) hm _ _).symm

/-- ⭐Agreement passes into `◇_x` along an arrow of `x`'s extent: the chain grows by the path into
    the arrow view and the reading at the name. -/
theorem oaagree_diaPush {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (oamodel hF hwa hM₀).Env Γ w) (hag : OAAgree hwa hM₀ C env) {x : VarSymb}
    {X : VarType} (hr : Γ.ref x = some (.VTypeDia X))
    (a : ((oamodel hF hwa hM₀).posEval (env.ref x hr)).1)
    (hm : OAMem hwa hM₀ w a.1.1 (pathOf a.1.2.down) (pathOf_eq a.1.2.down) (C.idx x)) :
    OAAgree hwa hM₀ (((C.dia x ⟨X, hr⟩).comp (ptrXAC hwa hM₀ w a.1.1 (pathOf a.1.2.down)
      (pathOf_eq a.1.2.down) (pathOf_ok a.1.2.down) k (C.idx x) (C.idx_decl ⟨X, hr⟩))).comp
        (oardC hwa hM₀ hm k)) (env.diaPush x hr a) := by
  refine oaagree_of_raw _ _ fun v T hlp hv => ?_
  match v, hv with
  | .step u .dia, hv =>
      obtain ⟨hk, hux, -⟩ := Ctx.diaIn_dia hv
      subst u
      have hXT := Ctx.diaIn_step_dia hr hv
      subst hXT
      simp only [Model.Env.diaPush, Model.Env.diaPushVal]
      have hpq := hag x _ hr
      have hm₁ : a.1 ∈ ((oamodel hF hwa hM₀).posEval (oatoDom hwa hM₀ _ w
          (oaden hwa hM₀ w k (Ctx.Le.refl _) (C.app (Term.eta x _ hr)).2)
          (oadefinable_den _ _))).1 := hpq ▸ a.2
      rw [Model.posEval_snd_congr hpq a hm₁]
      change oatoDom hwa hM₀ X a.1.1 ((oaden hwa hM₀ w k (Ctx.Le.refl _)
        (C.app (Term.eta x _ hr)).2).c ⟨a.1, hm₁⟩) _ = _
      refine oatoDom_congr ?_ _ _
      have e := oaden_sigma (hwa := hwa) (hM₀ := hM₀) (Ctx.Le.refl _)
        (GTr.app_diatm C x ⟨X, hr⟩ (Term.eta x.content X (Ctx.ref_diaIn_content hr)))
      refine (oa_pos_ext_c e a.1 hm₁ (e ▸ hm₁)).trans ?_
      rw [GTr.app_comp, GTr.app_comp, ← pTrXA_app,
        ← oaContent_eq hm (pathOf_ok a.1.2.down) (C.idx_decl ⟨X, hr⟩)]
      change oaden hwa hM₀ a.1.1 _ (Ctx.Le.refl _) (oaContent hwa _ _ _ (Term.mono
        (Ctx.Le.refl _) ((C.dia x ⟨X, hr⟩).app
          (Term.eta x.content X (Ctx.ref_diaIn_content hr))).2)).2 = _
      rw [Term.mono_refl]
      exact oaden_sigma _ (oaContent_sigma hm _ _ ((C.dia x ⟨X, hr⟩).app_sigma
        (Term.eta_congr (VarSymb.content_dia hk) X _ _)))
  | .step u .at, hv =>
      obtain ⟨hk, -, -⟩ := Ctx.diaIn_at hv
      rw [(ModalSys.arrowWit_iff.mp hwa).2] at hk
      cases hk
  | .step u .box, hv =>
      exact oaagree_diaPush_box C env hag hr a.1 hm (.step u .box)
        ((Ctx.ref_nonproj _ rfl).trans hv) ((Ctx.ref_nonproj _ rfl).trans hv)
  | .step u .keep, hv =>
      exact oaagree_diaPush_box C env hag hr a.1 hm (.step u .keep)
        ((Ctx.ref_nonproj _ rfl).trans hv) ((Ctx.ref_nonproj _ rfl).trans hv)
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .here, hv => cases hv

/-! ## The truth lemma for terms -/

mutual
  theorem interpFunc_oatr : ∀ {Γ : Ctx} {n : ℕ} (g : Func σ Γ n) {w : GW hF M₀} {k : ℕ}
      (C : GTr σ Γ (ctxOfE (glat w k))) {env : (oamodel hF hwa hM₀).Env Γ w},
      OAAgree hwa hM₀ C env → ∀ (args : Fin n → (gw hM₀ w).D)
        (ts : Fin n → Term σ (ctxOfE (glat w k)) .Var .var),
        (∀ j, args j = (gw hM₀ w).cls k (ts j)) →
        Model.interpFunc env g args =
          (gw hM₀ w).cls k (.func ((Spine.ofFn ts).fill (C.appF g)))
    | _, _, .F ⟨f, rfl⟩, w, k, C, env, _, args, ts, hts => by
        rw [GTr.appF_F]
        change (gw hM₀ w).canonFunc f (fun j => args (Fin.cast rfl j)) = _
        rw [show (fun j => args (Fin.cast rfl j)) = fun j => (gw hM₀ w).cls k (ts j) from
            funext fun j => hts j, BWorld.canonFunc_cls]
    | _, _, .eval g t, w, k, C, env, hag, args, ts, hts => by
        change Model.interpFunc env g (Fin.cons (Model.interp env t) args) = _
        have h0 : Model.interp env t = (gw hM₀ w).cls k (Canon.varTerm (C.app t)) := by
          rw [interp_oatr t C hag]
          refine ((oaden_varTerm (hwa := hwa) (hM₀ := hM₀) w k (Ctx.Le.refl _)
            (C.app t)).symm.trans (oaden_var_mono _ _)).trans ?_
          rw [Term.mono_refl]
        rw [interpFunc_oatr g C hag (Fin.cons (Model.interp env t) args)
          (Fin.cons (Canon.varTerm (C.app t)) ts)
          (fun j => by cases j using Fin.cases <;> simp [h0, hts]), Spine.ofFn_cons,
          GTr.appF_eval]
        rfl
    termination_by _ _ g => g.size
    decreasing_by
      all_goals simp only [Func.size]
      all_goals omega

  /-- ⭐**The truth lemma for terms**: in an environment agreeing with a chain, a term's value is
      the denotation of its translation. -/
  theorem interp_oatr : ∀ {Γ : Ctx} {A : VarType} {a : Ann A} (X : Term σ Γ A a) {w : GW hF M₀}
      {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k))) {env : (oamodel hF hwa hM₀).Env Γ w},
      OAAgree hwa hM₀ C env →
      Model.interp env X =
        oatoDom hwa hM₀ A w (oaden hwa hM₀ w k (Ctx.Le.refl _) (C.app X).2)
          (oadefinable_den _ _)
    | _, _, _, .var v hv, _, _, _, _, hag => hag v .Var hv
    | _, _, _, .func f, w, k, C, env, hag => by
        change Model.interpFunc env f Fin.elim0 =
          oaden hwa hM₀ w k (Ctx.Le.refl _) (C.app (.func f)).2
        rw [interpFunc_oatr f C hag Fin.elim0 Fin.elim0 (fun j => j.elim0),
          oaden_sigma (Ctx.Le.refl _) (GTr.app_func C f)]
        change _ = (gw hM₀ w).cls k (Term.mono (Ctx.Le.refl _) (.func (C.appF f)))
        rw [Term.mono_refl]
        rfl
    | _, _, _, .unit, _, _, _, _, _ => rfl
    | _, _, _, .pair s t, _, _, C, _, hag =>
        Prod.ext ((interp_oatr s C hag).trans (oatoDom_congr (congrArg Prod.fst
            (oaden_sigma (Ctx.Le.refl _) (GTr.app_pair C s t))).symm _ _))
          ((interp_oatr t C hag).trans (oatoDom_congr (congrArg Prod.snd
            (oaden_sigma (Ctx.Le.refl _) (GTr.app_pair C s t))).symm _ _))
    | _, _, _, .boxtm X, w, k, C, env, hag => by
        apply (oamodel hF hwa hM₀).nec_inj
        funext a
        rw [Model.box_beta, interp_oatr X _ (oaagree_boxPush C env hag a)]
        refine oatoDom_congr ?_ _ _
        rw [GTr.app_comp, ← pTrA_app]
        refine Eq.symm ((congrFun (oaden_sigma (Ctx.Le.refl _) (GTr.app_boxtm C X)) a).trans ?_)
        change oaden hwa hM₀ a.1 _ (Ctx.Le.refl _) (pTrA hwa hM₀ w a.1 _ _ _ k
          (Term.mono (Ctx.Le.refl _).boxIn (C.box.app X).2)).2 = _
        rw [Term.mono_refl]
    | _, _, _, .diatm x hx Y, w, k, C, env, hag => by
        obtain ⟨X', hr⟩ := id hx
        refine (oamodel hF hwa hM₀).pos_inj ?_
          fun hSh => (oa_absurd hwa (ModalSys.noOpt_of_shaped hSh)).elim
        rw [Model.dia_beta env hx hr Y]
        have e2 := oaden_sigma (hwa := hwa) (hM₀ := hM₀) (Ctx.Le.refl _)
          (GTr.app_diatm C x hx (Term.eta x.content X' (Ctx.ref_diaIn_content hr)))
        have hpq : env.ref x hr = oatoDom hwa hM₀ _ w (oaden hwa hM₀ w k (Ctx.Le.refl _)
            (.diatm (C.idx x) (C.idx_decl hx) ((C.dia x hx).app
              (Term.eta x.content X' (Ctx.ref_diaIn_content hr))).2)) (oadefinable_den _ _) :=
          (hag x _ hr).trans (oatoDom_congr e2 _ _)
        rw [oatoDom_congr (oaden_sigma (Ctx.Le.refl _) (GTr.app_diatm C x hx Y)) _
          (oadefinable_den _ _)]
        refine Model.posSec_ext hpq _ _ fun a => ?_
        have key : ∀ b, b ∈ ((oamodel hF hwa hM₀).posEval (env.ref x hr)).1 →
            OAMem hwa hM₀ w b.1 (pathOf b.2.down) (pathOf_eq b.2.down) (C.idx x) := by
          rw [hpq]
          exact fun _ hb => hb
        have hm := key a.1 a.2
        rw [interp_oatr Y _ (oaagree_diaPush C env hag hr a hm)]
        refine oatoDom_congr ?_ _ _
        rw [GTr.app_comp, GTr.app_comp, ← pTrXA_app,
          ← oaContent_eq hm (pathOf_ok a.1.2.down) (C.idx_decl hx)]
        change _ = oaden hwa hM₀ a.1.1 _ (Ctx.Le.refl _)
          (oaContent hwa _ _ _ (Term.mono (Ctx.Le.refl _) ((C.dia x hx).app Y).2)).2
        rw [Term.mono_refl]
    termination_by _ _ _ X => X.size
    decreasing_by
      all_goals simp only [Term.size]
      all_goals omega
end

/-! ## The canonical environment -/

/-- An arrow name's root has the witness's content type at a stage past both. -/
theorem oacanonWit_ref {s : GW hF M₀} {i : ℕ} {y : VarSymb} {X : VarType}
    (hy : (ctxOfE (glat s i)).wit y = some X) (d : BWorld.ArrName (oaO hwa) (gw hM₀ s) y) :
    (ctxOfE (glat s (max i d.i₀))).ref (.root (.free d.c)) = some X := by
  have h₁ : (ctxOfE (glat s (max i d.i₀))).wit y = some X :=
    (gle hM₀ s (le_max_left _ _)).wit _ _ hy
  have h₂ := d.decl (le_max_right i d.i₀)
  change (ctxOfE (glat s (max i d.i₀))).wit y = some d.A at h₂
  rw [h₁] at h₂
  cases h₂
  exact d.declName (le_max_right _ _)

variable (hwa hM₀) in
/-- ⭐**A witness root's canonical value**: present exactly when the arrow witness is, its content
    the denotation of the arrow name. -/
noncomputable def oacanonWit (s : GW hF M₀) (i : ℕ) (y : VarSymb) (X : VarType)
    (hy : (ctxOfE (glat s i)).wit y = some X) : Part ((oaframe hF hwa hM₀).Dom X s) :=
  ⟨BWorld.ArrPres (oaO hwa) (gw hM₀ s) y, fun hp =>
    oatoDom hwa hM₀ X s (oaden hwa hM₀ s (max i hp.name.i₀) (Ctx.Le.refl _)
      (Term.eta (.root (.free hp.name.c)) X (oacanonWit_ref (hwa := hwa) hy hp.name)))
      (oadefinable_den _ _)⟩

variable (hwa hM₀) in
/-- ⭐The canonical environment: every visible address denotes its η-expansion, every witness
    root its canonical value. -/
noncomputable def oacanonEnv (s : GW hF M₀) (i : ℕ) :
    (oamodel hF hwa hM₀).Env (ctxOfE (glat s i)) s where
  val v T hv := oatoDom hwa hM₀ T s (oaden hwa hM₀ s i (Ctx.Le.refl _) (Term.eta v T
    ((Ctx.ref_nonproj _ (Ctx.Presented.noProjLast _ v T hv)).trans hv))) (oadefinable_den _ _)
  wit y X hy := oacanonWit hwa hM₀ s i y X hy
  opened z Z _ hv := ((Ctx.Flat.noTopDia inferInstance) z .dia Z (Or.inl rfl) hv).elim

theorem oaagree_canon (s : GW hF M₀) (i : ℕ) :
    OAAgree hwa hM₀ (.nil _) (oacanonEnv hwa hM₀ s i) :=
  oaagree_of_raw _ _ fun _ _ _ _ => rfl

/-- ⭐**In an environment agreeing with the canonical one, a term's value is its denotation.** -/
theorem interp_oacanon {Γ : Ctx} {A : VarType} {a : Ann A} (t : Term σ Γ A a) {s : GW hF M₀}
    {i : ℕ} {e : Γ.Le (ctxOfE (glat s i))} {env : (oamodel hF hwa hM₀).Env Γ s}
    (hag : Model.Env.Agree e env (oacanonEnv hwa hM₀ s i)) :
    Model.interp env t =
      oatoDom hwa hM₀ A s (oaden hwa hM₀ s i e t) (oadefinable_den (hwa := hwa) e t) := by
  have hag' : OAAgree hwa hM₀ (.mono e (.nil _)) env := fun v T hv => by
    rw [Model.Env.ref_agree hag v hv, oaagree_canon s i v T (e.ref hv)]
    exact oatoDom_congr (oaden_sigma _ (congrArg (Sigma.mk _) (Term.mono_eta e v T hv)).symm) _ _
  rw [interp_oatr t _ hag']
  exact oatoDom_congr ((oaden_mono e t s i (Ctx.Le.refl _)).trans rfl) _ _

end GArrow

end V12M
