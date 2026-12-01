import QML.QML_v12m_OBModel
import QML.QML_v12m_GTr

/-!
# QML v12m — OB's model: the truth lemma for terms (docs §12.92 2, E2)

OA's `OATerm` on `OBData`.  The translation steps are substitutions (`GTr.sub`): an arrow's
`eSW` (`obtrC`), its witness view (`obtrXC`), and the reading at the name (`obrdC`, `readS`'s
substitution, in place of OA's `GTr.rdD`, which needs `⇑` off).

* `OBAgree C env`: every address reads as the denotation of its η-expansion translated by `C`.
  It passes into `□` along an arrow (`obagree_boxPush`) and into `◇_x` along an arrow of `x`'s
  extent (`obagree_diaPush`), **for any arrow back** (it reads values only; the arrow back is
  `⇑`'s, through the stack).
* ⭐`interp_obtr`: in an environment agreeing with a chain, a term's value is the denotation of
  its translation.
* ⭐`obcanonEnv`: the canonical environment — every address its η-expansion's denotation, every
  witness root present exactly when `ArrPres`, with its name's denotation (`obcanonWit`); no home
  (a flat language), so the stack is empty.  `interp_obcanon`.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] {D : OBData σ}
  {hU : ModalSys.upOn = true}

/-! ## The translations as chains -/

variable (D hU) in
/-- An arrow's translation as a chain. -/
noncomputable def obtrC {s t : D.W} (h : D.R s t) (i : ℕ) :
    GTr σ ((D.w s).ctx i).boxIn ((D.w t).ctx (D.stg s t i)) :=
  .sub (eSW σ _ (D.f s t) (D.fw s t)) (ok_eSW (D.entOk h i) (D.witOk h i))
    (coh_eSW (D.entOk h i) (D.witOk h i)) (.nil _)

variable (D hU) in
/-- An arrow's witness translation as a chain. -/
noncomputable def obtrXC {s t : D.W} (h : D.R s t) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) :
    GTr σ (((D.w s).ctx i).diaIn x) (((D.w t).ctx (D.stg s t i)).optIn (obawt D s t x)) :=
  .mono (Ctx.le_diaIn_boxIn_optIn' (obO hU) hx (obKO hU))
    (.sub ((eSW σ _ (D.f s t) (D.fw s t)).optIn x (eIdxW (D.f s t) (D.fw s t) x))
      (Subst.ok_optIn (ok_eSW (D.entOk h i) (D.witOk h i)) (obO hU)
        (boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec)
        ((coh_eSW (D.entOk h i) (D.witOk h i)).wit (obO hU) x _
          (boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec) [] (WitE.lands_nil rfl)
          (by up_free)) rfl)
      (Subst.coh_optIn (ok_eSW (D.entOk h i) (D.witOk h i))
        (coh_eSW (D.entOk h i) (D.witOk h i)) (obO hU)
        (boxIn_wit_of (arrowWit_of_upOn hU) hx.choose_spec) rfl) (.nil _))

/-- Reading the end's arrow view at its name, as a chain: raise the stage past the name, read at
    the name (`readS`'s substitution). -/
noncomputable def obrdC {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x) (i : ℕ) :
    GTr σ (((D.w a.1).ctx (D.stg s a.1 i)).optIn (obawt D s a.1 x))
      ((D.w a.1).ctx (max (D.stg s a.1 i) hm.name.i₀)) :=
  .mono (((D.w a.1).le (le_max_left _ _)).optIn _)
    (.sub ((nameSub (obO hU) hm.name (le_max_right _ _)).optVal (obawt D s a.1 x))
      (Subst.ok_optVal (nameSub_ok (obO hU) hm.name (le_max_right _ _)) (obO hU)
        (hm.name.decl (le_max_right _ _)) (setWit_val_isVal _))
      (Subst.coh_optVal (nameSub_ok (obO hU) hm.name (le_max_right _ _))
        (nameSub_coh (obO hU) hm.name (le_max_right _ _)) (obO hU)
        (hm.name.decl (le_max_right _ _)) (setWit_val_isVal _)) (.nil _))

theorem obTr_app {s t : D.W} (h : D.R s t) (i : ℕ) {A : VarType} {a : Ann A}
    (b : Term σ ((D.w s).ctx i).boxIn A a) : obTr D h i b = (obtrC D h i).app b :=
  rfl

theorem obTrX_app {s t : D.W} (h : D.R s t) (i : ℕ) (x : VarSymb)
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType} {a : Ann A}
    (u : Term σ (((D.w s).ctx i).diaIn x) A a) :
    obTrX D hU h i x hx u = (obtrXC D hU h i x hx).app u :=
  rfl

/-- A possible term's content: its translation into the arrow view, read at the name. -/
theorem obContent_eq {s : D.W} (a : D.Acc s) {x : VarSymb} (hm : OBMem D hU s a x) {i : ℕ}
    (hx : ∃ X, ((D.w s).ctx i).ref x = some (.VTypeDia X)) {A : VarType} {c : Ann A}
    (b : Term σ (((D.w s).ctx i).diaIn x) A c) :
    obContent a hm hx b = (obrdC a hm i).app (obTrX D hU a.2.down i x hx b).2 :=
  rfl

/-- Equal possible objects have equal contents. -/
theorem ob_pos_ext_c {s : D.W} {A : VarType} {o o' : OBRDom D (.VTypeDia A) s}
    (e : o = o') (b : D.Acc s) (h : b ∈ o.E) (h' : b ∈ o'.E) :
    o.c ⟨b, h⟩ = o'.c ⟨b, h'⟩ := by
  subst e
  rfl

/-! ## Agreement through a chain -/

variable (D hU) in
/-- ⭐**Agreement through a chain**: every address reads as the denotation of its η-expansion
    translated by the chain. -/
def OBAgree {Γ : Ctx} {w : D.W} {k : ℕ} (C : GTr σ Γ ((D.w w).ctx k))
    (env : (obmodel D hU).Env Γ w) : Prop :=
  ∀ v T (hv : Γ.ref v = some T), env.ref v hv =
    obtoDom D hU T w (obden D hU w k (Ctx.Le.refl _) (C.app (Term.eta v T hv)).2)
      (obdefinable_den _ _)

/-- Agreement at the visible addresses gives agreement at every reachable one. -/
theorem obagree_of_raw {Γ : Ctx} {w : D.W} {k : ℕ} (C : GTr σ Γ ((D.w w).ctx k))
    (env : (obmodel D hU).Env Γ w)
    (h : ∀ v T (hlp : v.lastProj = false) (hv : Γ v = some T), env v T hv =
      obtoDom D hU T w (obden D hU w k (Ctx.Le.refl _)
        (C.app (Term.eta v T ((Ctx.ref_nonproj Γ hlp).trans hv))).2) (obdefinable_den _ _)) :
    OBAgree D hU C env := by
  intro v
  induction v with
  | root r => intro T hv; exact h _ _ rfl hv
  | step v st ih =>
      intro T hv
      by_cases hs : st.isStruct = true
      · rw [Model.Env.ref, dif_pos hs]
        split
        · rename_i U hU'
          rw [ih U hU']
          have hT' : U.step st = some T := by
            rw [Ctx.ref_step_proj _ _ hs, hU'] at hv
            exact hv
          cases st with
          | fst =>
              cases U <;> simp only [VarType.step, reduceCtorEq, Option.some.injEq] at hT'
              subst hT'
              exact obtoDom_congr (congrArg Prod.fst (obden_sigma (Ctx.Le.refl _)
                (GTr.app_pair C _ _))) _ _
          | snd =>
              cases U <;> simp only [VarType.step, reduceCtorEq, Option.some.injEq] at hT'
              subst hT'
              exact obtoDom_congr (congrArg Prod.snd (obden_sigma (Ctx.Le.refl _)
                (GTr.app_pair C _ _))) _ _
          | here =>
              cases U <;> simp only [VarType.step, reduceCtorEq] at hT'
              obtain ⟨hT₁, -⟩ := VarType.step_here hT'
              exact (ob_absurdT hU hT₁).elim
          | box => cases hs
          | dia => cases hs
          | keep => cases hs
          | up _ _ => cases hs
          | «at» => cases hs
        · rename_i hU'
          rw [Ctx.ref_step_proj _ _ hs, hU'] at hv
          cases hv
      · rw [Model.Env.ref, dif_neg hs]
        exact h _ _ (show (VarSymb.step v st).lastProj = false from
          Bool.eq_false_iff.mpr hs) _

/-- ⭐Agreement passes into `□` along an arrow, the chain growing by the arrow, for any arrow
    back. -/
theorem obagree_boxPush {Γ : Ctx} {w : D.W} {k : ℕ} (C : GTr σ Γ ((D.w w).ctx k))
    (env : (obmodel D hU).Env Γ w) (hag : OBAgree D hU C env) (a : D.Acc w)
    (c : (obframe D hU).Back a) :
    OBAgree D hU (C.box.comp (obtrC D a.2.down k)) (env.boxPush a c) := by
  refine obagree_of_raw _ _ fun v T hlp hv => ?_
  match v, hv with
  | .step u .box, hv =>
      have hu : Γ.ref u = some (.VTypeBox T) := Ctx.boxIn_step_box hv
      have hk : ModalSys.keepOnly = false := by
        cases hk : ModalSys.keepOnly
        · rfl
        · change (if ModalSys.keepOnly then none else _) = _ at hv
          rw [if_pos hk] at hv
          cases hv
      change (obmodel D hU).necEval (env.ref u hu) a = _
      rw [hag u _ hu]
      refine obtoDom_congr ?_ _ _
      rw [GTr.app_comp, ← obTr_app]
      refine (congrFun (obden_sigma (Ctx.Le.refl _) (GTr.app_boxtm C _)) a).trans ?_
      change obden D hU a.1 _ (Ctx.Le.refl _) (obTr D a.2.down k
        (Term.mono (Ctx.Le.refl _).boxIn
          (C.box.app (Term.eta u.inner T (Ctx.ref_inner hu))).2)).2 = _
      rw [Term.mono_refl]
      exact obden_sigma _ (congrArg (fun p => obTr D a.2.down k p.2)
        (C.box.app_sigma (Term.eta_congr (VarSymb.inner_box hk) T _ _)))
  | .step u .keep, hv =>
      obtain ⟨hF', -, -⟩ := Ctx.boxIn_keep hv
      exact (ob_absurdF hU hF').elim
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .dia, hv => cases hv
  | .step _ .here, hv => cases hv
  | .step _ .at, hv => cases hv

/-- The `□` part of a witness's view reads, along an arrow of the witness's extent, as along the
    plain arrow (`obContent_box`). -/
theorem obagree_diaPush_box {Γ : Ctx} {w : D.W} {k : ℕ} (C : GTr σ Γ ((D.w w).ctx k))
    (env : (obmodel D hU).Env Γ w) (hag : OBAgree D hU C env) {x : VarSymb}
    {X : VarType} (hr : Γ.ref x = some (.VTypeDia X)) (a : D.Acc w)
    (c : (obframe D hU).Back a) (hm : OBMem D hU w a (C.idx x))
    (v : VarSymb) {T : VarType} (hv : Γ.boxIn.ref v = some T)
    (hv' : (Γ.diaIn x).ref v = some T) :
    (env.boxPush a c).ref v hv =
      obtoDom D hU T a.1 (obden D hU a.1 _ (Ctx.Le.refl _)
        ((((C.dia x ⟨X, hr⟩).comp (obtrXC D hU a.2.down k (C.idx x)
          (C.idx_decl ⟨X, hr⟩))).comp (obrdC a hm k)).app (Term.eta v T hv')).2)
        (obdefinable_den _ _) := by
  rw [obagree_boxPush C env hag a c v T hv]
  refine obtoDom_congr ?_ _ _
  rw [GTr.app_comp, GTr.app_comp, GTr.app_comp, ← obTr_app, ← obTrX_app,
    ← obContent_eq a hm (C.idx_decl ⟨X, hr⟩)]
  have h₁ := (GTr.dia_box_mono C x ⟨X, hr⟩ (Term.eta v T hv)).symm.trans
    ((C.dia x _).app_sigma (congrArg (Sigma.mk _) (Term.mono_eta _ _ _ _)))
  rw [← obContent_sigma a hm _ h₁]
  exact (obContent_box a hm _ _).symm

/-- ⭐Agreement passes into `◇_x` along an arrow of `x`'s extent, for any arrow back: the chain
    grows by the arrow into the arrow view and the reading at the name. -/
theorem obagree_diaPush {Γ : Ctx} {w : D.W} {k : ℕ} (C : GTr σ Γ ((D.w w).ctx k))
    (env : (obmodel D hU).Env Γ w) (hag : OBAgree D hU C env) {x : VarSymb}
    {X : VarType} (hr : Γ.ref x = some (.VTypeDia X))
    (a : ((obmodel D hU).posEval (env.ref x hr)).1) (c : (obframe D hU).Back a.1)
    (hm : OBMem D hU w a.1 (C.idx x)) :
    OBAgree D hU (((C.dia x ⟨X, hr⟩).comp (obtrXC D hU a.1.2.down k (C.idx x)
      (C.idx_decl ⟨X, hr⟩))).comp (obrdC a.1 hm k)) (env.diaPush x hr a c) := by
  refine obagree_of_raw _ _ fun v T hlp hv => ?_
  match v, hv with
  | .step u .dia, hv =>
      obtain ⟨hk, hux, -⟩ := Ctx.diaIn_dia hv
      subst u
      have hXT := Ctx.diaIn_step_dia hr hv
      subst hXT
      simp only [Model.Env.diaPush, Model.Env.diaPushVal]
      have hpq := hag x _ hr
      have hm₁ : a.1 ∈ ((obmodel D hU).posEval (obtoDom D hU _ w
          (obden D hU w k (Ctx.Le.refl _) (C.app (Term.eta x _ hr)).2)
          (obdefinable_den _ _))).1 := hpq ▸ a.2
      rw [Model.posEval_snd_congr hpq a hm₁]
      change obtoDom D hU X a.1.1 ((obden D hU w k (Ctx.Le.refl _)
        (C.app (Term.eta x _ hr)).2).c ⟨a.1, hm₁⟩) _ = _
      refine obtoDom_congr ?_ _ _
      have e := obden_sigma (D := D) (hU := hU) (Ctx.Le.refl _)
        (GTr.app_diatm C x ⟨X, hr⟩ (Term.eta x.content X (Ctx.ref_diaIn_content hr)))
      refine (ob_pos_ext_c e a.1 hm₁ (e ▸ hm₁)).trans ?_
      rw [GTr.app_comp, GTr.app_comp, ← obTrX_app,
        ← obContent_eq a.1 hm (C.idx_decl ⟨X, hr⟩)]
      change obden D hU a.1.1 _ (Ctx.Le.refl _) (obContent a.1 _ _ (Term.mono
        (Ctx.Le.refl _) ((C.dia x ⟨X, hr⟩).app
          (Term.eta x.content X (Ctx.ref_diaIn_content hr))).2)).2 = _
      rw [Term.mono_refl]
      exact obden_sigma _ (obContent_sigma a.1 hm _ ((C.dia x ⟨X, hr⟩).app_sigma
        (Term.eta_congr (VarSymb.content_dia hk) X _ _)))
  | .step u .at, hv =>
      obtain ⟨hk, -, -⟩ := Ctx.diaIn_at hv
      rw [obKO hU] at hk
      cases hk
  | .step u .box, hv =>
      exact obagree_diaPush_box C env hag hr a.1 c hm (.step u .box)
        ((Ctx.ref_nonproj _ rfl).trans hv) ((Ctx.ref_nonproj _ rfl).trans hv)
  | .step u .keep, hv =>
      exact obagree_diaPush_box C env hag hr a.1 c hm (.step u .keep)
        ((Ctx.ref_nonproj _ rfl).trans hv) ((Ctx.ref_nonproj _ rfl).trans hv)
  | .root _, hv => cases hv
  | .step _ .fst, hv => cases hv
  | .step _ .snd, hv => cases hv
  | .step _ .here, hv => cases hv

/-! ## The truth lemma for terms -/

mutual
  theorem interpFunc_obtr : ∀ {Γ : Ctx} {n : ℕ} (g : Func σ Γ n) {w : D.W} {k : ℕ}
      (C : GTr σ Γ ((D.w w).ctx k)) {env : (obmodel D hU).Env Γ w},
      OBAgree D hU C env → ∀ (args : Fin n → (D.w w).D)
        (ts : Fin n → Term σ ((D.w w).ctx k) .Var .var),
        (∀ j, args j = (D.w w).cls k (ts j)) →
        Model.interpFunc env g args =
          (D.w w).cls k (.func ((Spine.ofFn ts).fill (C.appF g)))
    | _, _, .F ⟨f, rfl⟩, w, k, C, env, _, args, ts, hts => by
        rw [GTr.appF_F]
        change (D.w w).canonFunc f (fun j => args (Fin.cast rfl j)) = _
        rw [show (fun j => args (Fin.cast rfl j)) = fun j => (D.w w).cls k (ts j) from
            funext fun j => hts j, BWorld.canonFunc_cls]
    | _, _, .eval g t, w, k, C, env, hag, args, ts, hts => by
        change Model.interpFunc env g (Fin.cons (Model.interp env t) args) = _
        have h0 : Model.interp env t = (D.w w).cls k (Canon.varTerm (C.app t)) := by
          rw [interp_obtr t C hag]
          refine ((obden_varTerm (D := D) (hU := hU) w k (Ctx.Le.refl _)
            (C.app t)).symm.trans (obden_var_mono _ _)).trans ?_
          rw [Term.mono_refl]
        rw [interpFunc_obtr g C hag (Fin.cons (Model.interp env t) args)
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
  theorem interp_obtr : ∀ {Γ : Ctx} {A : VarType} {a : Ann A} (X : Term σ Γ A a) {w : D.W}
      {k : ℕ} (C : GTr σ Γ ((D.w w).ctx k)) {env : (obmodel D hU).Env Γ w},
      OBAgree D hU C env →
      Model.interp env X =
        obtoDom D hU A w (obden D hU w k (Ctx.Le.refl _) (C.app X).2) (obdefinable_den _ _)
    | _, _, _, .var v hv, _, _, _, _, hag => hag v .Var hv
    | _, _, _, .func f, w, k, C, env, hag => by
        change Model.interpFunc env f Fin.elim0 =
          obden D hU w k (Ctx.Le.refl _) (C.app (.func f)).2
        rw [interpFunc_obtr f C hag Fin.elim0 Fin.elim0 (fun j => j.elim0),
          obden_sigma (Ctx.Le.refl _) (GTr.app_func C f)]
        change _ = (D.w w).cls k (Term.mono (Ctx.Le.refl _) (.func (C.appF f)))
        rw [Term.mono_refl]
        rfl
    | _, _, _, .unit, _, _, _, _, _ => rfl
    | _, _, _, .pair s t, _, _, C, _, hag =>
        Prod.ext ((interp_obtr s C hag).trans (obtoDom_congr (congrArg Prod.fst
            (obden_sigma (Ctx.Le.refl _) (GTr.app_pair C s t))).symm _ _))
          ((interp_obtr t C hag).trans (obtoDom_congr (congrArg Prod.snd
            (obden_sigma (Ctx.Le.refl _) (GTr.app_pair C s t))).symm _ _))
    | _, _, _, .boxtm X, w, k, C, env, hag => by
        apply (obmodel D hU).nec_inj
        funext a
        rw [Model.box_beta, interp_obtr X _ (obagree_boxPush C env hag a _)]
        refine obtoDom_congr ?_ _ _
        rw [GTr.app_comp, ← obTr_app]
        refine Eq.symm ((congrFun (obden_sigma (Ctx.Le.refl _) (GTr.app_boxtm C X)) a).trans ?_)
        change obden D hU a.1 _ (Ctx.Le.refl _) (obTr D a.2.down k
          (Term.mono (Ctx.Le.refl _).boxIn (C.box.app X).2)).2 = _
        rw [Term.mono_refl]
    | _, _, _, .diatm x hx Y, w, k, C, env, hag => by
        obtain ⟨X', hr⟩ := id hx
        refine (obmodel D hU).pos_inj ?_
          fun hSh => (ob_absurd hU (ModalSys.noOpt_of_shaped hSh)).elim
        rw [Model.dia_beta env hx hr Y]
        have e2 := obden_sigma (D := D) (hU := hU) (Ctx.Le.refl _)
          (GTr.app_diatm C x hx (Term.eta x.content X' (Ctx.ref_diaIn_content hr)))
        have hpq : env.ref x hr = obtoDom D hU _ w (obden D hU w k (Ctx.Le.refl _)
            (.diatm (C.idx x) (C.idx_decl hx) ((C.dia x hx).app
              (Term.eta x.content X' (Ctx.ref_diaIn_content hr))).2)) (obdefinable_den _ _) :=
          (hag x _ hr).trans (obtoDom_congr e2 _ _)
        rw [obtoDom_congr (obden_sigma (Ctx.Le.refl _) (GTr.app_diatm C x hx Y)) _
          (obdefinable_den _ _)]
        refine Model.posSec_ext hpq _ _ fun a => ?_
        have key : ∀ b, b ∈ ((obmodel D hU).posEval (env.ref x hr)).1 →
            OBMem D hU w b (C.idx x) := by
          rw [hpq]
          exact fun _ hb => hb
        have hm := key a.1 a.2
        rw [interp_obtr Y _ (obagree_diaPush C env hag hr a _ hm)]
        refine obtoDom_congr ?_ _ _
        rw [GTr.app_comp, GTr.app_comp, ← obTrX_app,
          ← obContent_eq a.1 hm (C.idx_decl hx)]
        change _ = obden D hU a.1.1 _ (Ctx.Le.refl _)
          (obContent a.1 _ _ (Term.mono (Ctx.Le.refl _) ((C.dia x hx).app Y).2)).2
        rw [Term.mono_refl]
    termination_by _ _ _ X => X.size
    decreasing_by
      all_goals simp only [Term.size]
      all_goals omega
end

/-! ## The canonical environment -/

/-- An arrow name's root has the witness's content type at a stage past both. -/
theorem obcanonWit_ref {s : D.W} {i : ℕ} {y : VarSymb} {X : VarType}
    (hy : ((D.w s).ctx i).wit y = some X) (d : BWorld.ArrName (obO hU) (D.w s) y) :
    ((D.w s).ctx (max i d.i₀)).ref (.root (.free d.c)) = some X := by
  have h₁ : ((D.w s).ctx (max i d.i₀)).wit y = some X :=
    ((D.w s).le (le_max_left _ _)).wit _ _ hy
  have h₂ := d.decl (le_max_right i d.i₀)
  rw [h₁] at h₂
  cases h₂
  exact d.declName (le_max_right _ _)

variable (D hU) in
/-- ⭐**A witness root's canonical value**: present exactly when `ArrPres`, its content the
    denotation of the name. -/
noncomputable def obcanonWit (s : D.W) (i : ℕ) (y : VarSymb) (X : VarType)
    (hy : ((D.w s).ctx i).wit y = some X) : Part ((obframe D hU).Dom X s) :=
  ⟨BWorld.ArrPres (obO hU) (D.w s) y, fun hp =>
    obtoDom D hU X s (obden D hU s (max i hp.name.i₀) (Ctx.Le.refl _)
      (Term.eta (.root (.free hp.name.c)) X (obcanonWit_ref (hU := hU) hy hp.name)))
      (obdefinable_den _ _)⟩

variable (D hU) in
/-- ⭐The canonical environment: every visible address denotes its η-expansion, every witness
    root its canonical value; a flat language has no home, so the stack is empty. -/
noncomputable def obcanonEnv (s : D.W) (i : ℕ) : (obmodel D hU).Env ((D.w s).ctx i) s where
  val v T hv := obtoDom D hU T s (obden D hU s i (Ctx.Le.refl _) (Term.eta v T
    ((Ctx.ref_nonproj _ (Ctx.Presented.noProjLast _ v T hv)).trans hv))) (obdefinable_den _ _)
  wit y X hy := obcanonWit D hU s i y X hy
  opened z Z _ hv := ((Ctx.Flat.noTopDia inferInstance) z .dia Z (Or.inl rfl) hv).elim
  up _ := Frame.Stack.absentAll _

theorem obagree_canon (s : D.W) (i : ℕ) : OBAgree D hU (.nil _) (obcanonEnv D hU s i) :=
  obagree_of_raw _ _ fun _ _ _ _ => rfl

/-- ⭐**In an environment agreeing with the canonical one, a term's value is its denotation.** -/
theorem interp_obcanon {Γ : Ctx} {A : VarType} {a : Ann A} (t : Term σ Γ A a) {s : D.W}
    {i : ℕ} {e : Γ.Le ((D.w s).ctx i)} {env : (obmodel D hU).Env Γ s}
    (hag : Model.Env.Agree e env (obcanonEnv D hU s i)) :
    Model.interp env t = obtoDom D hU A s (obden D hU s i e t) (obdefinable_den e t) := by
  have hag' : OBAgree D hU (.mono e (.nil _)) env := fun v T hv => by
    rw [Model.Env.ref_agree hag v hv, obagree_canon s i v T (e.ref hv)]
    exact obtoDom_congr (obden_sigma _ (congrArg (Sigma.mk _) (Term.mono_eta e v T hv)).symm) _ _
  rw [interp_obtr t _ hag']
  exact obtoDom_congr ((obden_mono e t s i (Ctx.Le.refl _)).trans rfl) _ _

end OBArrow

end V12M
