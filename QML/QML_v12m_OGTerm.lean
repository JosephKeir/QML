import QML.QML_v12m_OGModel
import QML.QML_v12m_GTrPath

/-!
# QML v12m — the `◇⁰` canonical model on the growing tree: the truth lemma for terms

The `Opt`-off model's route (`GCanonTerm`): agreement through chains, the chain growing at each
push into a view.
* Reading at the end's identity name is a chain (`ogrdC`: raise the stage, collapse onto the
  identity view, read at the name — `GTr.rd`), so a possible term's content along a path is its
  kept translation (`ptrXKC`) followed by it (`ogContent_app`).
* `OGAgree C env`: every address reads as the denotation of its η-expansion translated by `C`.
  It passes into `□` along an arrow (`ogagree_boxPush`) and into `◇_x` along an arrow of `x`'s
  extent (`ogagree_diaPush`): under T and 4 the view's content is `x.keep.at`, its value the
  content along the arrow.
* ⭐`interp_ogtr`: in an environment agreeing with a chain, a term's value is the denotation of its
  translation — by induction on the term alone.
* `ogcanonEnv`, `interp_ogcanon`: the canonical environment, and the lemma for it.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys] [ModalSys.NoArrowWit]

namespace GArrow

open BArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms]
  {hF : ModalSys.Four = true} {l₀ : List Entry} {M₀ : Set (WFF σ (ctxOfE l₀) 0)}

variable (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) (hM₀ : Theory.IsMCS M₀)

/-! ## Reading at the name, as a chain -/

/-- ⭐Reading a kept view at the end's identity name, as a chain: raise the stage past the name,
    collapse onto the identity view, read at the name. -/
noncomputable def ogrdC {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) (i : ℕ) :
    GTr σ ((ctxOfE (glat t (pstg s t P h i))).kView (some (kw s t P h x)))
      (ctxOfE (glat t (max (pstg s t P h i) hm.name.i₀))) :=
  .mono (((ogw hM₀ t).le (le_max_left _ _)).diaIn _)
    (.col (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ ⟨_, hm.name.decl (le_max_right _ _)⟩)
      (.rd hO (TCanon.readsNameIn hT hO (ctxOfE_noTopAt _) (hm.name.decl (le_max_right _ _))
        (hm.name.declName (le_max_right _ _))) (.nil _)))

variable {hT hO hM₀}

/-- A possible term's content: its kept translation, read at the name. -/
theorem ogContent_eq {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView (some x)) A a) :
    ogContent hm hx b = (ogrdC hT hO hM₀ hm i).app (pTrXK hM₀ s t P h i x hx b).2 :=
  rfl

/-- ⭐A possible term's content along a member of its extent is its kept translation read at the
    name, as a chain. -/
theorem ogContent_app {s t : GW hF M₀} {P : List ℕ} {h : t.1 = nodeOf s.1 P} {x : VarSymb}
    (hm : OGMem hT hO hM₀ s t P h x) {i : ℕ}
    (hx : ∃ X, (ctxOfE (glat s i)).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (b : Term σ ((ctxOfE (glat s i)).kView (some x)) A a) :
    ogContent hm hx b = ((ptrXKC hM₀ s t P h i x hx).comp (ogrdC hT hO hM₀ hm i)).app b := by
  rw [GTr.app_comp, ← pTrXK_app]
  rfl

/-- Equal possible objects have equal contents. -/
theorem og_pos_ext_c {s : GW hF M₀} {A : VarType} {o o' : OGRDom hM₀ (.VTypeDia A) s}
    (e : o = o') (b : GAcc hF M₀ s) (h : b ∈ o.E) (h' : b ∈ o'.E) :
    o.c ⟨b, h⟩ = o'.c ⟨b, h'⟩ := by
  subst e
  rfl

/-! ## Agreement through a chain -/


variable (hT hO hM₀) in
/-- ⭐**Agreement through a chain**: every address reads as the denotation of its η-expansion
    translated by the chain. -/
def OGAgree {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (ogmodel hF hT hO hM₀).Env Γ w) : Prop :=
  ∀ v T (hv : Γ.ref v = some T), env.ref v hv =
    ogtoDom hT hO hM₀ T w (ogden hT hO hM₀ w k (Ctx.Le.refl _) (C.app (Term.eta v T hv)).2)
      (ogdefinable_den _ _)

/-- Agreement at the visible addresses gives agreement at every reachable one. -/
theorem ogagree_of_raw {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (ogmodel hF hT hO hM₀).Env Γ w)
    (h : ∀ v T (hlp : v.lastProj = false) (hv : Γ v = some T), env v T hv =
      ogtoDom hT hO hM₀ T w (ogden hT hO hM₀ w k (Ctx.Le.refl _)
        (C.app (Term.eta v T ((Ctx.ref_nonproj Γ hlp).trans hv))).2) (ogdefinable_den _ _)) :
    OGAgree hT hO hM₀ C env := by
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
              exact ogtoDom_congr (congrArg Prod.fst (ogden_sigma (Ctx.Le.refl _)
                (GTr.app_pair C _ _))) _ _
          | snd =>
              cases U <;> simp only [VarType.step, reduceCtorEq, Option.some.injEq] at hT'
              subst hT'
              exact ogtoDom_congr (congrArg Prod.snd (ogden_sigma (Ctx.Le.refl _)
                (GTr.app_pair C _ _))) _ _
          | here =>
              cases U <;> simp only [VarType.step, reduceCtorEq] at hT'
              rename_i A
              obtain ⟨hT₁, rfl⟩ := VarType.step_here hT'
              change ogtoDom hT hO hM₀ _ w (ogden hT hO hM₀ w k (Ctx.Le.refl _)
                (C.app (Term.eta v (.VTypeBox A) hU)).2 ⟨w, ⟨grefl hT₁ w⟩⟩) _ = _
              refine ogtoDom_congr ?_ _ _
              refine (congrFun (ogden_sigma (Ctx.Le.refl _)
                (GTr.app_boxtm C (Term.eta v.inner A (Ctx.ref_inner hU)))) _).trans ?_
              rw [ogden_boxtm_path (Ctx.Le.refl _) _ w (grefl hT₁ w) [] rfl (Or.inr hT₁)]
              change ogden hT hO hM₀ w k (Ctx.Le.refl _) (Term.mono (glat_le_of_eq rfl k)
                (Term.collapse (Ctx.collapses_boxIn_self hT₁ _)
                  (Term.mono (Ctx.Le.refl _).boxIn (C.box.app _).2))) = _
              rw [Term.mono_refl, Term.mono_refl]
              exact (ogden_sigma _ ((C.app_sigma ((Term.collapse_eta _ _ _ _).trans
                (Term.eta_congr (VarSymb.inner_collapse_zero v) _ _ _))).symm.trans
                (GTr.app_collapse hT₁ C _))).symm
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
theorem ogagree_boxPush {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (ogmodel hF hT hO hM₀).Env Γ w) (hag : OGAgree hT hO hM₀ C env) (a : GAcc hF M₀ w) :
    OGAgree hT hO hM₀ (C.box.comp (ptrC hM₀ w a.1 (pathOf a.2.down) (pathOf_eq a.2.down)
      (pathOf_ok a.2.down) k)) (env.boxPush a) := by
  refine ogagree_of_raw _ _ fun v T hlp hv => ?_
  match v, hv with
  | .step u .box, hv =>
      have hu : Γ.ref u = some (.VTypeBox T) := Ctx.boxIn_step_box hv
      have hk : ModalSys.keepOnly = false := by
        cases hk : ModalSys.keepOnly
        · rfl
        · change (if ModalSys.keepOnly then none else _) = _ at hv
          rw [if_pos hk] at hv
          cases hv
      change (ogmodel hF hT hO hM₀).necEval (env.ref u hu) a = _
      rw [hag u _ hu]
      refine ogtoDom_congr ?_ _ _
      rw [GTr.app_comp, ← pTr_app]
      refine (congrFun (ogden_sigma (Ctx.Le.refl _) (GTr.app_boxtm C _)) a).trans ?_
      change ogden hT hO hM₀ a.1 _ (Ctx.Le.refl _) (pTr hM₀ w a.1 _ _ _ k
        (Term.mono (Ctx.Le.refl _).boxIn
          (C.box.app (Term.eta u.inner T (Ctx.ref_inner hu))).2)).2 = _
      rw [Term.mono_refl]
      exact ogden_sigma _ (pTr_sigma hM₀ _ _ _ _ _ _
        (C.box.app_sigma (Term.eta_congr (VarSymb.inner_box hk) T _ _)))
  | .step u .keep, hv =>
      obtain ⟨hF', hu, hkp⟩ := Ctx.boxIn_keep hv
      change (ogmodel hF hT hO hM₀).necEval (GFunc.eval (ogops hF hT hO hM₀)
        (GFunc.keep hF' hkp) w (env.ref u hu)) a = _
      rw [hag u _ hu, ogeval_toDom]
      refine ogtoDom_congr ?_ _ _
      change (ograwEval hM₀ (GFunc.keep hF' hkp) w (ogden hT hO hM₀ w k (Ctx.Le.refl _)
        (C.app (Term.eta u T hu)).2)) a = _
      rw [← ogden_applyG, GTr.app_comp, ← pTr_app]
      refine (congrFun (ogden_sigma (Ctx.Le.refl _) ((GTr.applyG_app _ C _).trans
        ((C.app_sigma (applyG_keep_eta (hF := hF) hkp u hu)).trans
          (GTr.app_boxtm C _)))) a).trans ?_
      change ogden hT hO hM₀ a.1 _ (Ctx.Le.refl _) (pTr hM₀ w a.1 _ _ _ k
        (Term.mono (Ctx.Le.refl _).boxIn (C.box.app (Term.eta (.step u .keep) T _)).2)).2 = _
      rw [Term.mono_refl]
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .dia, hv => cases hv
  | .step _ .here, hv => cases hv
  | .step _ .at, hv => cases hv

/-- The `□` part of a witness's view reads, along an arrow of the witness's extent, as along the
    plain arrow: reading a `□` view's term at the name collapses it (`ogContent_box`). -/
theorem ogagree_diaPush_box {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (ogmodel hF hT hO hM₀).Env Γ w) (hag : OGAgree hT hO hM₀ C env) {x : VarSymb}
    {X : VarType} (hr : Γ.ref x = some (.VTypeDia X)) (a : GAcc hF M₀ w)
    (hm : OGMem hT hO hM₀ w a.1 (pathOf a.2.down) (pathOf_eq a.2.down) (C.idx x))
    (v : VarSymb) {T : VarType} (hv : Γ.boxIn.ref v = some T)
    (hv' : (Γ.diaIn x).ref v = some T) :
    (env.boxPush a).ref v hv =
      ogtoDom hT hO hM₀ T a.1 (ogden hT hO hM₀ a.1 _ (Ctx.Le.refl _)
        ((((C.dia x ⟨X, hr⟩).comp (ptrXKC hM₀ w a.1 (pathOf a.2.down) (pathOf_eq a.2.down) k
          (C.idx x) (C.idx_decl ⟨X, hr⟩))).comp (ogrdC hT hO hM₀ hm k)).app
            (Term.eta v T hv')).2) (ogdefinable_den _ _) := by
  rw [ogagree_boxPush C env hag a v T hv]
  refine ogtoDom_congr ?_ _ _
  rw [GTr.app_comp, GTr.app_comp, GTr.app_comp, ← pTr_app, ← pTrXK_app,
    ← ogContent_eq hm (C.idx_decl ⟨X, hr⟩)]
  have h₁ := (GTr.dia_box_mono C x ⟨X, hr⟩ (Term.eta v T hv)).symm.trans
    ((C.dia x _).app_sigma (congrArg (Sigma.mk _) (Term.mono_eta _ _ _ _)))
  rw [← ogContent_sigma hm _ h₁]
  exact (ogContent_box (pathOf_ok a.2.down) hm _ _).symm

/-- ⭐Agreement passes into `◇_x` along an arrow of `x`'s extent: the chain grows by the kept path
    and the reading at the name. -/
theorem ogagree_diaPush {Γ : Ctx} {w : GW hF M₀} {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k)))
    (env : (ogmodel hF hT hO hM₀).Env Γ w) (hag : OGAgree hT hO hM₀ C env) {x : VarSymb}
    {X : VarType} (hr : Γ.ref x = some (.VTypeDia X))
    (a : ((ogmodel hF hT hO hM₀).posEval (env.ref x hr)).1)
    (hm : OGMem hT hO hM₀ w a.1.1 (pathOf a.1.2.down) (pathOf_eq a.1.2.down) (C.idx x)) :
    OGAgree hT hO hM₀ (((C.dia x ⟨X, hr⟩).comp (ptrXKC hM₀ w a.1.1 (pathOf a.1.2.down)
      (pathOf_eq a.1.2.down) k (C.idx x) (C.idx_decl ⟨X, hr⟩))).comp (ogrdC hT hO hM₀ hm k))
      (env.diaPush x hr a) := by
  refine ogagree_of_raw _ _ fun v T hlp hv => ?_
  match v, hv with
  | .step u .at, hv =>
      obtain ⟨hk, rfl, -⟩ := Ctx.diaIn_at hv
      have hXT := Ctx.diaIn_step_at hr hv
      subst hXT
      simp only [Model.Env.diaPush, Model.Env.diaPushVal]
      have hpq := hag x _ hr
      have hm₁ : a.1 ∈ ((ogmodel hF hT hO hM₀).posEval (ogtoDom hT hO hM₀ _ w
          (ogden hT hO hM₀ w k (Ctx.Le.refl _) (C.app (Term.eta x _ hr)).2)
          (ogdefinable_den _ _))).1 := hpq ▸ a.2
      rw [Model.posEval_snd_congr hpq a hm₁]
      change ogtoDom hT hO hM₀ X a.1.1 ((ogden hT hO hM₀ w k (Ctx.Le.refl _)
        (C.app (Term.eta x _ hr)).2).c ⟨a.1, hm₁⟩) _ = _
      refine ogtoDom_congr ?_ _ _
      have e := ogden_sigma (hT := hT) (hO := hO) (hM₀ := hM₀) (Ctx.Le.refl _)
        (GTr.app_diatm C x ⟨X, hr⟩ (Term.eta x.content X (Ctx.ref_diaIn_content hr)))
      refine (og_pos_ext_c e a.1 hm₁ (e ▸ hm₁)).trans ?_
      rw [GTr.app_comp, GTr.app_comp, ← pTrXK_app, ← ogContent_eq hm (C.idx_decl ⟨X, hr⟩)]
      change ogden hT hO hM₀ a.1.1 _ (Ctx.Le.refl _) (ogContent _ _ (Term.mono (Ctx.Le.refl _)
        ((C.dia x ⟨X, hr⟩).app (Term.eta x.content X (Ctx.ref_diaIn_content hr))).2)).2 = _
      rw [Term.mono_refl]
      exact ogden_sigma _ (ogContent_sigma hm _ ((C.dia x ⟨X, hr⟩).app_sigma
        (Term.eta_congr (VarSymb.content_keepOpt hk) X _ _)))
  | .step u .dia, hv =>
      obtain ⟨hk, -, -⟩ := Ctx.diaIn_dia hv
      have hk' : ModalSys.keepOpt = true := by
        simp [ModalSys.keepOpt, ModalSys.keepOnly, hT, hF, hO]
      rw [hk'] at hk
      cases hk
  | .step u .box, hv =>
      exact ogagree_diaPush_box C env hag hr a.1 hm (.step u .box)
        ((Ctx.ref_nonproj _ rfl).trans hv) ((Ctx.ref_nonproj _ rfl).trans hv)
  | .step u .keep, hv =>
      exact ogagree_diaPush_box C env hag hr a.1 hm (.step u .keep)
        ((Ctx.ref_nonproj _ rfl).trans hv) ((Ctx.ref_nonproj _ rfl).trans hv)
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .here, hv => cases hv

/-! ## The truth lemma for terms -/

mutual
  theorem interpFunc_ogtr : ∀ {Γ : Ctx} {n : ℕ} (g : Func σ Γ n) {w : GW hF M₀} {k : ℕ}
      (C : GTr σ Γ (ctxOfE (glat w k))) {env : (ogmodel hF hT hO hM₀).Env Γ w},
      OGAgree hT hO hM₀ C env → ∀ (args : Fin n → (ogw hM₀ w).D)
        (ts : Fin n → Term σ (ctxOfE (glat w k)) .Var .var),
        (∀ j, args j = (ogw hM₀ w).cls k (ts j)) →
        Model.interpFunc env g args =
          (ogw hM₀ w).cls k (.func ((Spine.ofFn ts).fill (C.appF g)))
    | _, _, .F ⟨f, rfl⟩, w, k, C, env, _, args, ts, hts => by
        rw [GTr.appF_F]
        change (ogw hM₀ w).canonFunc f (fun j => args (Fin.cast rfl j)) = _
        rw [show (fun j => args (Fin.cast rfl j)) = fun j => (ogw hM₀ w).cls k (ts j) from
            funext fun j => hts j, BWorld.canonFunc_cls]
    | _, _, .eval g t, w, k, C, env, hag, args, ts, hts => by
        change Model.interpFunc env g (Fin.cons (Model.interp env t) args) = _
        have h0 : Model.interp env t = (ogw hM₀ w).cls k (Canon.varTerm (C.app t)) := by
          rw [interp_ogtr t C hag]
          refine ((ogden_varTerm (hT := hT) (hO := hO) (hM₀ := hM₀) w k (Ctx.Le.refl _)
            (C.app t)).symm.trans (ogden_var_mono _ _)).trans ?_
          rw [Term.mono_refl]
        rw [interpFunc_ogtr g C hag (Fin.cons (Model.interp env t) args)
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
  theorem interp_ogtr : ∀ {Γ : Ctx} {A : VarType} {a : Ann A} (X : Term σ Γ A a) {w : GW hF M₀}
      {k : ℕ} (C : GTr σ Γ (ctxOfE (glat w k))) {env : (ogmodel hF hT hO hM₀).Env Γ w},
      OGAgree hT hO hM₀ C env →
      Model.interp env X =
        ogtoDom hT hO hM₀ A w (ogden hT hO hM₀ w k (Ctx.Le.refl _) (C.app X).2)
          (ogdefinable_den _ _)
    | _, _, _, .var v hv, _, _, _, _, hag => hag v .Var hv
    | _, _, _, .func f, w, k, C, env, hag => by
        change Model.interpFunc env f Fin.elim0 =
          ogden hT hO hM₀ w k (Ctx.Le.refl _) (C.app (.func f)).2
        rw [interpFunc_ogtr f C hag Fin.elim0 Fin.elim0 (fun j => j.elim0),
          ogden_sigma (Ctx.Le.refl _) (GTr.app_func C f)]
        change _ = (ogw hM₀ w).cls k (Term.mono (Ctx.Le.refl _) (.func (C.appF f)))
        rw [Term.mono_refl]
        rfl
    | _, _, _, .unit, _, _, _, _, _ => rfl
    | _, _, _, .pair s t, _, _, C, _, hag =>
        Prod.ext ((interp_ogtr s C hag).trans (ogtoDom_congr (congrArg Prod.fst
            (ogden_sigma (Ctx.Le.refl _) (GTr.app_pair C s t))).symm _ _))
          ((interp_ogtr t C hag).trans (ogtoDom_congr (congrArg Prod.snd
            (ogden_sigma (Ctx.Le.refl _) (GTr.app_pair C s t))).symm _ _))
    | _, _, _, .boxtm X, w, k, C, env, hag => by
        apply (ogmodel hF hT hO hM₀).nec_inj
        funext a
        rw [Model.box_beta, interp_ogtr X _ (ogagree_boxPush C env hag a)]
        refine ogtoDom_congr ?_ _ _
        rw [GTr.app_comp, ← pTr_app]
        refine Eq.symm ((congrFun (ogden_sigma (Ctx.Le.refl _) (GTr.app_boxtm C X)) a).trans ?_)
        change ogden hT hO hM₀ a.1 _ (Ctx.Le.refl _) (pTr hM₀ w a.1 _ _ _ k
          (Term.mono (Ctx.Le.refl _).boxIn (C.box.app X).2)).2 = _
        rw [Term.mono_refl]
    | _, _, _, .diatm x hx Y, w, k, C, env, hag => by
        obtain ⟨X', hr⟩ := id hx
        refine (ogmodel hF hT hO hM₀).pos_inj ?_
          fun hSh => (og_absurd hO (ModalSys.noOpt_of_shaped hSh)).elim
        rw [Model.dia_beta env hx hr Y]
        have e2 := ogden_sigma (hT := hT) (hO := hO) (hM₀ := hM₀) (Ctx.Le.refl _)
          (GTr.app_diatm C x hx (Term.eta x.content X' (Ctx.ref_diaIn_content hr)))
        have hpq : env.ref x hr = ogtoDom hT hO hM₀ _ w (ogden hT hO hM₀ w k (Ctx.Le.refl _)
            (.diatm (C.idx x) (C.idx_decl hx) ((C.dia x hx).app
              (Term.eta x.content X' (Ctx.ref_diaIn_content hr))).2)) (ogdefinable_den _ _) :=
          (hag x _ hr).trans (ogtoDom_congr e2 _ _)
        rw [ogtoDom_congr (ogden_sigma (Ctx.Le.refl _) (GTr.app_diatm C x hx Y)) _
          (ogdefinable_den _ _)]
        refine Model.posSec_ext hpq _ _ fun a => ?_
        have key : ∀ b, b ∈ ((ogmodel hF hT hO hM₀).posEval (env.ref x hr)).1 →
            OGMem hT hO hM₀ w b.1 (pathOf b.2.down) (pathOf_eq b.2.down) (C.idx x) := by
          rw [hpq]
          exact fun _ hb => hb
        have hm := key a.1 a.2
        rw [interp_ogtr Y _ (ogagree_diaPush C env hag hr a hm)]
        refine ogtoDom_congr ?_ _ _
        rw [GTr.app_comp, GTr.app_comp, ← pTrXK_app, ← ogContent_eq hm (C.idx_decl hx)]
        change _ = ogden hT hO hM₀ a.1.1 _ (Ctx.Le.refl _)
          (ogContent _ _ (Term.mono (Ctx.Le.refl _) ((C.dia x hx).app Y).2)).2
        rw [Term.mono_refl]
    termination_by _ _ _ X => X.size
    decreasing_by
      all_goals simp only [Term.size]
      all_goals omega
end

/-! ## The canonical environment -/

variable (hT hO hM₀) in
/-- ⭐The canonical environment: every visible address denotes its η-expansion. -/
noncomputable def ogcanonEnv (s : GW hF M₀) (i : ℕ) :
    (ogmodel hF hT hO hM₀).Env (ctxOfE (glat s i)) s where
  val v T hv := ogtoDom hT hO hM₀ T s (ogden hT hO hM₀ s i (Ctx.Le.refl _) (Term.eta v T
    ((Ctx.ref_nonproj _ (Ctx.Presented.noProjLast _ v T hv)).trans hv))) (ogdefinable_den _ _)

theorem ogagree_canon (s : GW hF M₀) (i : ℕ) :
    OGAgree hT hO hM₀ (.nil _) (ogcanonEnv hT hO hM₀ s i) :=
  ogagree_of_raw _ _ fun _ _ _ _ => rfl

/-- ⭐**In an environment agreeing with the canonical one, a term's value is its denotation.** -/
theorem interp_ogcanon {Γ : Ctx} {A : VarType} {a : Ann A} (t : Term σ Γ A a) {s : GW hF M₀}
    {i : ℕ} {e : Γ.Le (ctxOfE (glat s i))} {env : (ogmodel hF hT hO hM₀).Env Γ s}
    (hag : Model.Env.Agree e env (ogcanonEnv hT hO hM₀ s i)) :
    Model.interp env t = ogtoDom hT hO hM₀ A s (ogden hT hO hM₀ s i e t) (ogdefinable_den e t) := by
  have hag' : OGAgree hT hO hM₀ (.mono e (.nil _)) env := fun v T hv => by
    rw [Model.Env.ref_agree hag v hv, ogagree_canon s i v T (e.ref hv)]
    exact ogtoDom_congr (ogden_sigma _ (congrArg (Sigma.mk _) (Term.mono_eta e v T hv)).symm) _ _
  rw [interp_ogtr t _ hag']
  exact ogtoDom_congr ((ogden_mono e t s i (Ctx.Le.refl _)).trans rfl) _ _

end GArrow

end V12M
