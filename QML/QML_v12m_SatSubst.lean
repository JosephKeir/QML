import QML.QML_v12m_SemSubstUp

/-!
# QML v12m — semantics of substitution (formulas)

⭐`sat_subst`: a substituted formula holds in an environment exactly when the formula holds in the
substituted environment.  The binder case uses `substEnv_under` (the substituted environment of
`θ.under` is the substituted environment of `θ`, extended); the modal cases use `substEnv_box`
and `substEnv_dia`.
-/

namespace V12M

variable [ModalSys]

namespace Model

variable {σ : Signature} {M : Model.{u, v} σ}

/-! ## Environments respecting their opened witnesses -/

/-! ## Into the view of a witness -/

/-- The content of a witness entry, read in the view of its image, is the entry's value. -/
theorem entryVal_optBody {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {z : VarSymb}
    {Z : VarType} (hz : Δ.wit z = some Z) (hd : (env.wit z Z hz).Dom) :
    ∀ {e : WitE σ Δ} {X : VarType} (he : e.OkW X) (hwt : e.isWit = true)
      (hw : e.idxAlong [] = z) (hd' : (witVal env e he).Dom),
      entryVal (env.optPush z hz hd) (e.optBody z)
          (WitE.okRef_optBody he hwt hw) = (witVal env e he).get hd'
  | .absent, _, _, h, _, _ => nomatch h
  | .val _, _, _, h, _, _ => nomatch h
  | .ren w', X, he, _, hw, hd' => by
      have hw' : w' = z := hw
      subst hw'
      have hXZ : X = Z := Option.some.inj (he.symm.trans hz)
      subst hXZ
      change Env.ref (env.optPush w' hz hd) (.step w' .dia)
        (WitE.okRef_optBody (X := X) (e := WitE.ren w') he rfl rfl) = (env.wit w' X he).get hd'
      rw [Env.ref, dif_neg (by decide : ¬ Step.dia.isStruct = true)]
      change (if hv : VarSymb.step w' .dia = .step w' .dia then _ else _) = _
      rw [dif_pos rfl]
  | .tm w' b, X, he, _, hw, hd' => by
      have hw' : w' = z := hw
      subst hw'
      obtain ⟨⟨Z', hZ'⟩, rfl⟩ := he
      rw [part_get_eq (witVal_tm env hz b _) hd']
      rw [entryVal_congr _ (show (WitE.tm w' b : WitE σ Δ).optBody w' =
        SubE.tm (Term.mono (Ctx.Le.refl _) b) from dif_pos rfl) _ rfl]
      change interp _ (Term.mono (Ctx.Le.refl _) b) = interp _ b
      rw [Term.mono_refl]
  | .hide, _, he, _, _, _ => False.elim he

/-- A present value's witness value is its content's value. -/
theorem witVal_val {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) :
    ∀ {e : WitE σ Δ} {X : VarType} (he : e.OkW X) (hv : e.isVal = true),
      witVal env e he = Part.some (entryVal env e.valBody (WitE.okRef_valBody he hv))
  | .val t, _, he, _ => by
      obtain rfl := he
      rfl
  | .ren _, _, _, h => nomatch h
  | .tm _ _, _, _, h => nomatch h
  | .absent, _, _, h => nomatch h
  | .hide, _, he, _ => False.elim he

/-- An absent value's witness value is absent. -/
theorem witVal_absent {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {X : VarType}
    (he : (WitE.absent : WitE σ Δ).OkW X) : witVal env .absent he = Part.none :=
  rfl

/-- An entry neither landing on a witness nor present has an absent value. -/
theorem witVal_none {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) :
    ∀ {e : WitE σ Δ} {X : VarType} (he : e.OkW X), e.isWit = false → e.isVal = false →
      witVal env e he = Part.none
  | .absent, _, _, _, _ => rfl
  | .ren _, _, _, h, _ => nomatch h
  | .tm _ _, _, _, h, _ => nomatch h
  | .val _, _, _, _, h => nomatch h
  | .hide, _, he, _, _ => False.elim he

theorem witVal_dom {Δ : Ctx} {w : M.frame.W} (env : M.Env Δ w) {z : VarSymb} {Z : VarType}
    (hz : Δ.wit z = some Z) :
    ∀ {e : WitE σ Δ} {X : VarType} (he : e.OkW X) (_hwt : e.isWit = true)
      (_hw : e.idxAlong [] = z), (witVal env e he).Dom ↔ (env.wit z Z hz).Dom
  | .absent, _, _, h, _ => nomatch h
  | .val _, _, _, h, _ => nomatch h
  | .ren w', X, he, _, hw => by
      have hw' : w' = z := hw
      subst hw'
      have hXZ : X = Z := Option.some.inj (he.symm.trans hz)
      subst hXZ
      exact Iff.rfl
  | .tm w' b, X, he, _, hw => by
      have hw' : w' = z := hw
      subst hw'
      obtain ⟨_, rfl⟩ := he
      rw [witVal_tm env hz b]
      exact Iff.rfl
  | .hide, _, he, _, _ => False.elim he

/-- ⭐**A substituted witness is its entry's value**, under coherence: an opened witness is read
    off its content (`Model.substEnv`), and its entry goes to an opened witness
    (`Subst.Coh.openedTo`) whose content the entry's content is (`Subst.Coh.opened`). -/
theorem substEnv_wit {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hnp : Γ.NoProjLast) (env : M.Env Δ w)
    (hO : ModalSys.Opt = true) {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X)
    (h : (θ.wit y).OkW X) : (substEnv θ hθ hnp env).wit y X hy = witVal env (θ.wit y) h := by
  by_cases ho : Γ (.step y .dia) = some X
  · by_cases hwt : (θ.wit y).isWit = true
    · obtain ⟨Z, hZ, hZd⟩ := hc.openedTo hO y X _ hy ho rfl hwt
      obtain ⟨hdz, -⟩ := env.opened _ Z hZ hZd
      have hdom := (witVal_dom env hZ h hwt rfl).mpr hdz
      rw [(substEnv θ hθ hnp env).wit_opened hy ho]
      refine (Part.eq_some_iff.mpr ⟨hdom, ?_⟩).symm
      rw [← entryVal_optBody env hZ hdz h hwt rfl hdom,
        ← entryVal_congr _ (hc.opened hO y X _ hy ho rfl) (SubE.okRef_mono _ (hθ _ X rfl ho)) _]
      exact entryVal_mono (Env.agree_optPush env hZ hdz) _ _
    · have hwt₀ : (θ.wit y).isWit = false := Bool.eq_false_iff.mpr hwt
      have hv : (θ.wit y).isVal = true := by
        cases hvv : (θ.wit y).isVal
        · exfalso
          have he := WitE.absent_of h hwt₀ hvv
          have h₁ := hc.opened hO y X _ hy ho rfl
          have h₂ := hθ _ X rfl ho
          rw [he] at h₁
          revert h₂
          generalize θ (.step y .dia) = e at h₁
          cases e with
          | hide => exact id
          | ren _ => cases h₁
          | tm _ => cases h₁
        · rfl
      rw [(substEnv θ hθ hnp env).wit_opened hy ho, witVal_val env h hv]
      congr 1
      exact entryVal_congr env (Subst.valBody_of_opened hc hO hy ho hv) _ _
  · exact substEnv_wit_of_not θ hθ hnp env hy ho h

/-- ⭐**Into the view of a witness**: the substituted environment of `θ.optIn` is the substituted
    environment's view of the witness. -/
theorem substEnv_optIn {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) (hO : ModalSys.Opt = true)
    {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) {z : VarSymb} {Z : VarType}
    (hw : (θ.wit y).idxAlong [] = z) (hwt : (θ.wit y).isWit = true) (hz : Δ.wit z = some Z)
    (hd : (env.wit z Z hz).Dom) (hd' : ((substEnv θ hθ hnp env).wit y X hy).Dom) :
    substEnv (θ.optIn y z) (Subst.ok_optIn hθ hO hy hw hwt) (hnp.optIn y)
        (env.optPush z hz hd) =
      (substEnv θ hθ hnp env).optPush y hy hd' := by
  refine Env.ext_val (fun v T hv => ?_) (fun y' X' hy' hn => ?_) (fun _ => rfl)
  swap
  · have hne : y' ≠ y := fun he => by
      subst he
      exact hn (Ctx.optIn_content (Option.some.inj (hy.symm.trans hy') ▸ hy))
    have hdne : VarSymb.step y' .dia ≠ .step y .dia := fun he => hne (by cases he; rfl)
    have hn' : Γ (.step y' .dia) ≠ some X' := by rwa [Ctx.optIn_ne hdne] at hn
    rw [substEnv_wit_substWit _ _ _ _ hy' hn]
    change _ = (substEnv θ hθ hnp env).wit y' X' hy'
    rw [substEnv_wit_substWit θ hθ hnp env hy' hn']
    exact substWit_mono (Env.agree_optPush env hz hd) (fun _ _ _ => rfl) (fun _ => rfl) _ _
  by_cases hcv : v = .step y .dia
  · subst hcv
    have hXT : X = T := by
      rw [Ctx.optIn_content hy] at hv
      exact Option.some.inj hv
    subst hXT
    change entryVal _ (if VarSymb.step y .dia = .step y .dia then (θ.wit y).optBody z
      else (θ (.step y .dia)).mono (Ctx.le_optIn Δ z)) _ =
      (if hv' : VarSymb.step y .dia = .step y .dia then _ else _)
    rw [dif_pos rfl]
    rw [entryVal_congr _ (if_pos rfl) _ (WitE.okRef_optBody (hθ.wit hO y X hy) hwt hw)]
    have hsw := substEnv_wit θ hθ hc hnp env hO hy (hθ.wit hO y X hy)
    have hd'' : (witVal env (θ.wit y) (hθ.wit hO y X hy)).Dom := hsw ▸ hd'
    rw [entryVal_optBody env hz hd (hθ.wit hO y X hy) hwt hw hd'']
    change _ = ((substEnv θ hθ hnp env).wit y X hy).get hd'
    exact part_get_eq (p := witVal env (θ.wit y) (hθ.wit hO y X hy)) hsw.symm hd''
  · have hv' : Γ v = some T := by rwa [Ctx.optIn_ne hcv] at hv
    change entryVal _ (if v = .step y .dia then (θ.wit y).optBody z
      else (θ v).mono (Ctx.le_optIn Δ z)) _ = (if hv'' : v = .step y .dia then _ else _)
    rw [dif_neg hcv]
    rw [entryVal_congr _ (if_neg hcv) _ (SubE.okRef_mono _ (hθ v T (hnp v T hv') hv'))]
    exact entryVal_mono (Env.agree_optPush env hz hd) _ _

/-- ⭐**Into the body of `◇⁰_y` read at a present value**: the substituted environment of
    `θ.optVal` is the substituted environment's view of the witness, which is present. -/
theorem substEnv_optVal {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) (hO : ModalSys.Opt = true)
    {y : VarSymb} {X : VarType} (hy : Γ.wit y = some X) (hv : (θ.wit y).isVal = true)
    (hd' : ((substEnv θ hθ hnp env).wit y X hy).Dom) :
    substEnv (θ.optVal y) (Subst.ok_optVal hθ hO hy hv) (hnp.optIn y) env =
      (substEnv θ hθ hnp env).optPush y hy hd' := by
  refine Env.ext_val (fun v T hv' => ?_) (fun y' X' hy' hn => ?_) (fun _ => rfl)
  swap
  · have hne : y' ≠ y := fun he => by
      subst he
      exact hn (Ctx.optIn_content (Option.some.inj (hy.symm.trans hy') ▸ hy))
    have hdne : VarSymb.step y' .dia ≠ .step y .dia := fun he => hne (by cases he; rfl)
    have hn' : Γ (.step y' .dia) ≠ some X' := by rwa [Ctx.optIn_ne hdne] at hn
    rw [substEnv_wit_substWit _ _ _ _ hy' hn]
    change _ = (substEnv θ hθ hnp env).wit y' X' hy'
    rw [substEnv_wit_substWit θ hθ hnp env hy' hn']
    rfl
  by_cases hcv : v = .step y .dia
  · subst hcv
    have hXT : X = T := by
      rw [Ctx.optIn_content hy] at hv'
      exact Option.some.inj hv'
    subst hXT
    change entryVal env (if VarSymb.step y .dia = .step y .dia then (θ.wit y).valBody
      else θ (.step y .dia)) _ = (if hv'' : VarSymb.step y .dia = .step y .dia then _ else _)
    rw [dif_pos rfl]
    rw [entryVal_congr _ (if_pos rfl) _ (WitE.okRef_valBody (hθ.wit hO y X hy) hv)]
    have hsw := (substEnv_wit θ hθ hc hnp env hO hy (hθ.wit hO y X hy)).trans
      (witVal_val env (hθ.wit hO y X hy) hv)
    change _ = ((substEnv θ hθ hnp env).wit y X hy).get hd'
    rw [part_get_eq hsw hd']
    rfl
  · have hv'' : Γ v = some T := by rwa [Ctx.optIn_ne hcv] at hv'
    change entryVal env (if v = .step y .dia then (θ.wit y).valBody else θ v) _ =
      (if h : v = .step y .dia then _ else _)
    rw [dif_neg hcv]
    rw [entryVal_congr _ (if_neg hcv) _ (hθ v T (hnp v T hv'') hv'')]
    rfl

theorem substEnv_under {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hnp : Γ.NoProjLast) (env : M.Env Δ w) {d d' : ℕ} (T : VarType)
    (h : Δ.RootFresh (.bnd d')) (o : M.frame.Dom T w) :
    substEnv (θ.under d d' T h) (Subst.ok_under hθ T h) (hnp.insert (.bnd d) T)
        (env.extend (.bnd d') o) =
      (substEnv θ hθ hnp env).extend (.bnd d) o := by
  refine Env.ext_val (fun v U hv => ?_) (fun y X hy hn => ?_) (fun _ => rfl)
  swap
  · have hrt : y.rt ≠ .bnd d := Ctx.insert_wit_rt hy
    have hn' : Γ (.step y .dia) ≠ some X := by
      rwa [Ctx.insert_ne_rt (v := .step y .dia) (Γ := Γ) hrt] at hn
    rw [substEnv_wit_substWit _ _ _ _ hy hn]
    change _ = (substEnv θ hθ hnp env).wit y X (Ctx.insert_wit_some hy)
    rw [substEnv_wit_substWit θ hθ hnp env (Ctx.insert_wit_some hy) hn']
    exact substWit_mono (Env.agree_extend env h o) (fun _ _ _ => rfl)
      (fun y => Ctx.insert_wit_of_fresh h y) _ _
  by_cases hvr : v = .root (.bnd d)
  · subst hvr
    have hTU : T = U := by simpa [Ctx.insert] using hv
    subst hTU
    rw [Env.extend_root (substEnv θ hθ hnp env) _ o hv]
    exact (entryVal_congr _
      (show θ.under d d' T h (.root (.bnd d)) = .ren (.root (.bnd d')) from if_pos rfl) _
      (Ctx.ref_insert_root Δ _ T)).trans (Env.extend_root env _ o (Ctx.ref_insert_root Δ _ T))
  · have hv' : Γ v = some U := Ctx.insert_ne_some hv hvr
    rw [Env.extend_ne (substEnv θ hθ hnp env) _ o hv hvr hv']
    exact (entryVal_congr _
      (show θ.under d d' T h v = (θ v).mono (Ctx.le_insert h T) from if_neg hvr) _
      (SubE.okRef_mono _ (hθ v U (hnp v U hv') hv'))).trans
      (entryVal_mono (Env.agree_extend env h o) _ _)

/-! ## Into the identity view (M2, docs §12.30) -/

/-- `Opt` and T are not both on (`Opt` off, or T off). -/
macro "witT_off" : tactic => `(tactic| first
  | exact fun _ hO => absurd hO (by rw [show ModalSys.Opt = false by opt_off]; decide)
  | exact fun hT _ => (ModalSys.NoT.absurd hT).elim)

/-- A possible object's entry is present at the identity arrow where its image is. -/
theorem posPart_entryVal_dom (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) {Δ : Ctx}
    {w : M.frame.W} (env : M.Env Δ w) {z : VarSymb} {Z : VarType} (hz : Δ.witT z = some Z) :
    ∀ {e : SubE σ Δ} {X : VarType} (he : e.OkRef (.VTypeDia X)) (_hw : e.idxAlong [] = z),
      (posPart (entryVal env e he) (M.frame.reflAcc hT w)).Dom ↔ (env.witT z hz).Dom
  | .ren w', X, he, hw => by
      have hw' : w' = z := hw
      subst hw'
      have hXZ : X = Z := Option.some.inj ((Ctx.witT_of hT hO he).symm.trans hz)
      subst hXZ
      exact Iff.rfl
  | .tm s, X, he, hw => by
      cases s with
      | diatm x hx b =>
          have hxz : x = z := hw
          subst hxz
          cases he
          obtain ⟨Y, hr⟩ := id hx
          have hYZ : Y = Z := Option.some.inj ((Ctx.witT_of hT hO hr).symm.trans hz)
          subst hYZ
          change _ ∈ (M.posEval (interp env (Term.diatm x hx b))).1 ↔
            _ ∈ (M.posEval (env.ref x hr)).1
          rw [dia_beta env hx hr b]
      | _ => cases he
  | .hide, _, he, _ => False.elim he

/-- ⭐**The content at the identity arrow of a substituted possible object** is the entry's value
    there: a renaming's identity content, or a possible term's body read at the current world
    (`dia_beta`, collapsed onto the identity view). -/
theorem entryVal_atBody (hT : ModalSys.T = true) (hO : ModalSys.Opt = true) {Δ : Ctx}
    {w : M.frame.W} (env : M.Env Δ w) (hop : env.OpenedT) {z : VarSymb} {Z : VarType}
    (hz : Δ.witT z = some Z) (hd : (env.witT z hz).Dom) :
    ∀ {e : SubE σ Δ} {X : VarType} (he : e.OkRef (.VTypeDia X)) (hw : e.idxAlong [] = z)
      (hd' : (posPart (entryVal env e he) (M.frame.reflAcc hT w)).Dom),
      entryVal (env.optPushT z hz hd) (e.atBody z) (SubE.okRef_atBody hT hO he hw) =
        (posPart (entryVal env e he) (M.frame.reflAcc hT w)).get hd'
  | .ren w', X, he, hw, hd' => by
      have hw' : w' = z := hw
      subst hw'
      have hXZ : X = Z := Option.some.inj ((Ctx.witT_of hT hO he).symm.trans hz)
      subst hXZ
      change Env.ref (env.optPushT w' hz hd) (.step w' .at)
        ((Ctx.ref_nonproj _ rfl).trans (Ctx.optInT_content hz)) = _
      rw [Env.ref, dif_neg (by decide : ¬ Step.at.isStruct = true)]
      change (if hv : VarSymb.step w' .at = .step w' .at then _ else _) = _
      rw [dif_pos rfl]
      rfl
  | .tm s, X, he, hw, hd' => by
      cases s with
      | diatm x hx b =>
          have hxz : x = z := hw
          subst hxz
          cases he
          obtain ⟨Y, hr⟩ := id hx
          have hYZ : Y = Z := Option.some.inj ((Ctx.witT_of hT hO hr).symm.trans hz)
          subst hYZ
          have hdb := dia_beta env hx hr b
          have hm : M.frame.reflAcc hT w ∈ (M.posEval (env.ref x hr)).1 := by
            have h₀ : M.frame.reflAcc hT w ∈ (M.posEval (interp env (Term.diatm x hx b))).1 := hd'
            rw [hdb] at h₀
            exact h₀
          rw [entryVal_congr _ (show (SubE.tm (Term.diatm x hx b) : SubE σ Δ).atBody x =
            SubE.tm (Term.collapse (Ctx.collapses_diaIn_optInT' ⟨hT, hO, rfl⟩ hx) b)
            from dif_pos ⟨hT, hO, rfl⟩) _ rfl]
          change interp (env.optPushT x hz hd) (Term.collapse _ b) =
            (M.posEval (interp env (Term.diatm x hx b))).2 ⟨_, hd'⟩
          rw [interp_collapse (Env.collapseAgree_diaIn_optInT hT hO env hop hr hm hd) b]
          exact (sec_apply hdb ⟨_, hd'⟩ hm).symm
      | _ => cases he
  | .hide, _, he, _, _ => False.elim he

/-- ⭐**Into the identity view**: the substituted environment of `θ.optInT` is the substituted
    environment's identity view. -/
theorem substEnv_optInT {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {w : M.frame.W} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hnp : Γ.NoProjLast) (env : M.Env Δ w) (hop : env.OpenedT)
    {y : VarSymb} {X : VarType} (hy : Γ.witT y = some X) (hw : (θ.at y).idxAlong [] = ι y)
    {Z : VarType} (hz : Δ.witT (ι y) = some Z) (hd : (env.witT (ι y) hz).Dom)
    (hd' : ((substEnv θ hθ hnp env).witT y hy).Dom) :
    substEnv (θ.optInT y (ι y)) (Subst.ok_optInT hθ hy hw) (hnp.optInT y)
        (env.optPushT (ι y) hz hd) =
      (substEnv θ hθ hnp env).optPushT y hy hd' := by
  obtain ⟨hT, hO, hr⟩ := Ctx.witT_spec hy
  refine Env.ext_val (fun v T hv => ?_) (fun y' X' hy' hn => ?_) (fun _ => rfl)
  swap
  · have hdne : VarSymb.step y' .dia ≠ .step y .at := fun he => by cases he
    have hn' : Γ (.step y' .dia) ≠ some X' := by rwa [Ctx.optInT_ne hdne] at hn
    rw [substEnv_wit_substWit _ _ _ _ hy' hn]
    change _ = (substEnv θ hθ hnp env).wit y' X' hy'
    rw [substEnv_wit_substWit θ hθ hnp env hy' hn']
    exact substWit_mono (Env.agree_optPushT env hop hz hd) (fun _ _ _ => rfl) (fun _ => rfl) _ _
  by_cases hcv : v = .step y .at
  · subst hcv
    have hXT : X = T := by
      rw [Ctx.optInT_content hy] at hv
      exact Option.some.inj hv
    subst hXT
    change entryVal _ (if VarSymb.step y .at = .step y .at then (θ.at y).atBody (ι y)
      else (θ (.step y .at)).mono (Ctx.le_optInT Δ (ι y))) _ =
      (if hv' : VarSymb.step y .at = .step y .at then _ else _)
    rw [dif_pos rfl]
    rw [entryVal_congr _ (if_pos rfl) _ (SubE.okRef_atBody hT hO (Subst.okRef_at hθ hr) hw)]
    have hW : (substEnv θ hθ hnp env).witT y hy =
        posPart (entryVal env (θ.at y) (Subst.okRef_at hθ hr)) (M.frame.reflAcc hT w) := by
      unfold Env.witT
      rw [substEnv_ref θ hθ hnp env y]
    have hd'' : (posPart (entryVal env (θ.at y) (Subst.okRef_at hθ hr))
        (M.frame.reflAcc hT w)).Dom := hW ▸ hd'
    rw [entryVal_atBody hT hO env hop hz hd (Subst.okRef_at hθ hr) hw hd'']
    exact part_get_eq hW.symm hd''
  · have hv' : Γ v = some T := by rwa [Ctx.optInT_ne hcv] at hv
    change entryVal _ (if v = .step y .at then (θ.at y).atBody (ι y)
      else (θ v).mono (Ctx.le_optInT Δ (ι y))) _ = (if hv'' : v = .step y .at then _ else _)
    rw [dif_neg hcv]
    rw [entryVal_congr _ (if_neg hcv) _ (SubE.okRef_mono _ (hθ v T (hnp v T hv') hv'))]
    exact entryVal_mono (Env.agree_optPushT env hop hz hd) _ _

theorem relSat_subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} (θ : Subst σ Δ) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (hnp : Γ.NoProjLast) {w : M.frame.W} (env : M.Env Δ w) :
    ∀ {n : ℕ} (ρ : Rel σ Γ n) (args : Fin n → M.frame.D w),
      relSat env (Rel.subst ι θ hθ hc ρ) args ↔ relSat (substEnv θ hθ hnp env) ρ args
  | _, .R _, _ => Iff.rfl
  | _, .eval ρ t, args => by
      change relSat env (Rel.subst ι θ hθ hc ρ)
          (Fin.cons (interp env (Term.subst ι θ hθ hc t)) args) ↔
        relSat (substEnv θ hθ hnp env) ρ (Fin.cons (interp (substEnv θ hθ hnp env) t) args)
      rw [interp_subst θ hθ hc hnp env t]
      exact relSat_subst θ hθ hc hnp env ρ _

/-- ⭐**Substitution lemma** for formulas, in general: over `WFF.subst`'s `⇑` conditions
    (`Ctx.HomeSlotsI`, `Ctx.UpFreshI`), and with `⇑` in force given T and 4 off (`WFF.subst`'s junk
    there), a target stack whose present homes are genuine (`StackGen`), and source homes with no
    projection last (`Ctx.HomesNPL`). -/
theorem sat_substG : ∀ {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    [_sΓ : Γ.HomeSlotsI d] [_sΔ : Δ.HomeSlotsI d'] [_fΔ : Δ.UpFreshI]
    (hnp : Γ.NoProjLast) {w : M.frame.W} (env : M.Env Δ w) (φ : WFF σ Γ d)
    (_hop : ModalSys.T = true → ModalSys.Opt = true → env.OpenedT := by witT_off)
    (_hTF : ModalSys.upOn = true → ModalSys.T = false ∧ ModalSys.Four = false)
    (_hg : ∀ hU : ModalSys.upOn = true, StackGen (env.up hU))
    (_hnpH : ModalSys.upOn = true → Γ.HomesNPL)
    (_hnpΔ : ModalSys.upOn = true → Δ.NoProjLast ∧ Δ.HomesNPL),
    M.sat env (WFF.subst ι θ hθ hc hΓ hΔ φ) ↔ M.sat (substEnv θ hθ hnp env) φ
  | _, _, _, _, _, θ, hθ, hc, _, _, _, _, _, hnp, _, env, .atom ρ, _, _, _, _, _ =>
      relSat_subst θ hθ hc hnp env ρ Fin.elim0
  | _, _, _, _, _, θ, hθ, hc, _, _, _, _, _, hnp, _, env, .eq t s, _, _, _, _, _ => by
      change interp env (Term.subst _ θ hθ hc t) = interp env (Term.subst _ θ hθ hc s) ↔ _
      rw [interp_subst θ hθ hc hnp env t, interp_subst θ hθ hc hnp env s]
      exact Iff.rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .top, _, _, _, _, _ => Iff.rfl
  | _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, .bot, _, _, _, _, _ => Iff.rfl
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, hnp, _, env, .and φ ψ, hop, hTF, hg, hnpH, hnpΔ =>
      and_congr
        (sat_substG (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) θ hθ hc hΓ hΔ
          hnp env φ hop hTF hg hnpH hnpΔ)
        (sat_substG (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) θ hθ hc hΓ hΔ
          hnp env ψ hop hTF hg hnpH hnpΔ)
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, hnp, _, env, .or φ ψ, hop, hTF, hg, hnpH, hnpΔ =>
      or_congr
        (sat_substG (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) θ hθ hc hΓ hΔ
          hnp env φ hop hTF hg hnpH hnpΔ)
        (sat_substG (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) θ hθ hc hΓ hΔ
          hnp env ψ hop hTF hg hnpH hnpΔ)
  | _, _, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, hnp, _, env, .imp φ ψ, hop, hTF, hg, hnpH, hnpΔ =>
      imp_congr
        (sat_substG (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) θ hθ hc hΓ hΔ
          hnp env φ hop hTF hg hnpH hnpΔ)
        (sat_substG (_sΓ := sΓ) (_sΔ := sΔ) (_fΔ := fΔ) θ hθ hc hΓ hΔ
          hnp env ψ hop hTF hg hnpH hnpΔ)
  | _, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, hnp, _, env, .all T φ, hop, hTF, hg, hnpH, hnpΔ =>
      forall_congr' fun o =>
        (sat_substG (_sΓ := ⟨fun hU => (sΓ.slots hU).insert _ T⟩)
          (_sΔ := ⟨fun hU => (sΔ.slots hU).insert _ T⟩) (θ.under d d' T hΔ.rf)
          (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf) (hΓ.insert T)
          (hΔ.insert T) (hnp.insert (.bnd d) T) (env.extend (.bnd d') o) φ
          (fun hT hO => (hop hT hO).extend hΔ.rf o) hTF hg hnpH
          (fun hU => ⟨(hnpΔ hU).1.insert (.bnd d') T, (hnpΔ hU).2⟩)).trans
        (iff_of_eq (congrArg (fun e => M.sat e φ) (substEnv_under θ hθ hnp env T hΔ.rf o)))
  | _, _, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, hnp, _, env, .ex T φ, hop, hTF, hg, hnpH, hnpΔ =>
      exists_congr fun o =>
        (sat_substG (_sΓ := ⟨fun hU => (sΓ.slots hU).insert _ T⟩)
          (_sΔ := ⟨fun hU => (sΔ.slots hU).insert _ T⟩) (θ.under d d' T hΔ.rf)
          (Subst.ok_under hθ T hΔ.rf) (Subst.coh_under hθ hc hΓ T hΔ.rf) (hΓ.insert T)
          (hΔ.insert T) (hnp.insert (.bnd d) T) (env.extend (.bnd d') o) φ
          (fun hT hO => (hop hT hO).extend hΔ.rf o) hTF hg hnpH
          (fun hU => ⟨(hnpΔ hU).1.insert (.bnd d') T, (hnpΔ hU).2⟩)).trans
        (iff_of_eq (congrArg (fun e => M.sat e φ) (substEnv_under θ hθ hnp env T hΔ.rf o)))
  | _, Γ, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, hnp, _, env, .box φ, _, hTF, hg, hnpH, hnpΔ =>
      forall_congr' fun w' => forall_congr' fun c =>
        (sat_substG (_sΓ := ⟨fun hU => Ctx.HomeSlots.boxIn hΓ (sΓ.slots hU)⟩)
          (_sΔ := ⟨fun hU => Ctx.HomeSlots.boxIn hΔ (sΔ.slots hU)⟩)
          (_fΔ := ⟨fun hU hF => (fΔ.fresh hU hF).boxIn hF⟩) θ.box (Subst.ok_box hθ)
          (Subst.coh_box hθ hc) hΓ.boxIn hΔ.boxIn (Ctx.noProjLast_boxIn Γ) (env.boxPush w' c) φ
          (fun _ _ => env.openedT_boxPush w') hTF
          (fun hU => Env.stackGen_boxPush env w' hU (hg hU))
          (fun hU => Ctx.HomesNPL.boxIn hnp (hnpH hU))
          (fun hU => ⟨Ctx.noProjLast_boxIn _, Ctx.HomesNPL.boxIn (hnpΔ hU).1 (hnpΔ hU).2⟩)).trans
        (iff_of_eq (congrArg (fun e => M.sat e φ) (substEnv_box θ hθ hnp env w')))
  | ι, Γ, _, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, hnp, _, env, .dia x hx φ, _,
      hTF, hg, hnpH, hnpΔ => by
      have hw : (θ.at x).idxAlong [] = ι x := hx.elim fun _ hX => hc x _ hX [] (by up_free)
      constructor
      · rintro ⟨Y, hr₁, w', c, hsat⟩
        obtain ⟨X, hr⟩ := hx
        have hE : (M.posEval (env.ref (ι x) hr₁)).1 =
            (M.posEval ((substEnv θ hθ hnp env).ref x hr)).1 := by
          rw [substEnv_ref θ hθ hnp env x hr, entryVal_dia_ext env _ hw hr₁]
        refine ⟨X, hr, ⟨w'.1, hE ▸ w'.2⟩, c, ?_⟩
        rw [← substEnv_dia θ hθ hnp env ⟨X, hr⟩ hr hr₁ hw w' _]
        exact (sat_substG (_sΓ := ⟨fun hU => Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) x⟩)
          (_sΔ := ⟨fun hU => Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι x)⟩)
          (_fΔ := ⟨fun hU hF => (fΔ.fresh hU hF).diaIn hF (ι x)⟩) (θ.dia x (ι x))
          (Subst.ok_dia hθ ⟨X, hr⟩ hw) (Subst.coh_dia hθ hc ⟨X, hr⟩) (hΓ.diaIn x)
          (hΔ.diaIn (ι x)) (Ctx.noProjLast_diaIn Γ x) (env.diaPush (ι x) hr₁ w' c) φ
          (fun _ _ => env.openedT_diaPush _ _ _) hTF
          (fun hU => Env.stackGen_boxPush env w'.1 hU (hg hU))
          (fun hU => Ctx.HomesNPL.diaIn hnp (hnpH hU) x)
          (fun hU => ⟨Ctx.noProjLast_diaIn _ (ι x),
            Ctx.HomesNPL.diaIn (hnpΔ hU).1 (hnpΔ hU).2 (ι x)⟩)).mp hsat
      · rintro ⟨X, hr, w₂, c, hsat⟩
        obtain ⟨Y, hr₁⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) hw
        have hE : (M.posEval (env.ref (ι x) hr₁)).1 =
            (M.posEval ((substEnv θ hθ hnp env).ref x hr)).1 := by
          rw [substEnv_ref θ hθ hnp env x hr, entryVal_dia_ext env _ hw hr₁]
        refine ⟨Y, hr₁, ⟨w₂.1, hE.symm ▸ w₂.2⟩, c, ?_⟩
        refine (sat_substG (_sΓ := ⟨fun hU => Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) x⟩)
          (_sΔ := ⟨fun hU => Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι x)⟩)
          (_fΔ := ⟨fun hU hF => (fΔ.fresh hU hF).diaIn hF (ι x)⟩) (θ.dia x (ι x))
          (Subst.ok_dia hθ hx hw) (Subst.coh_dia hθ hc hx) (hΓ.diaIn x) (hΔ.diaIn (ι x))
          (Ctx.noProjLast_diaIn Γ x) (env.diaPush (ι x) hr₁ ⟨w₂.1, hE.symm ▸ w₂.2⟩ c) φ
          (fun _ _ => env.openedT_diaPush _ _ _) hTF
          (fun hU => Env.stackGen_boxPush env w₂.1 hU (hg hU))
          (fun hU => Ctx.HomesNPL.diaIn hnp (hnpH hU) x)
          (fun hU => ⟨Ctx.noProjLast_diaIn _ (ι x),
            Ctx.HomesNPL.diaIn (hnpΔ hU).1 (hnpΔ hU).2 (ι x)⟩)).mpr ?_
        rw [substEnv_dia θ hθ hnp env hx hr hr₁ hw ⟨w₂.1, hE.symm ▸ w₂.2⟩ w₂.2]
        exact hsat
  | ι, Γ, Δ, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, hnp, _, env, .optx hO .arrow y hy φ, hop,
      hTF, hg, hnpH, hnpΔ => by
      obtain ⟨X, hX⟩ := hy
      by_cases hwt : (θ.wit y).isWit = false
      · by_cases hv : (θ.wit y).isVal = true
        · rw [WFF.subst_optx_val _ _ _ _ _ _ hO y _ φ hwt hv]
          have hsw := (substEnv_wit θ hθ hc hnp env hO hX (hθ.wit hO y X hX)).trans
            (witVal_val env (hθ.wit hO y X hX) hv)
          have hd : ((substEnv θ hθ hnp env).wit y X hX).Dom := by rw [hsw]; trivial
          rw [sat_substG (_sΓ := ⟨fun hU => (sΓ.slots hU).optIn y⟩) (_sΔ := sΔ) (_fΔ := fΔ)
            (θ.optVal y) (Subst.ok_optVal hθ hO hX hv) (Subst.coh_optVal hθ hc hO hX hv)
            (hΓ.optIn y) hΔ (hnp.optIn y) env φ hop hTF hg hnpH hnpΔ,
            substEnv_optVal θ hθ hc hnp env hO hX hv hd]
          constructor
          · intro hs
            exact ⟨X, hX, hd, hs⟩
          · rintro ⟨X', hX', hd', hs⟩
            obtain rfl : X = X' := Option.some.inj (hX.symm.trans hX')
            exact hs
        · have hv₀ : (θ.wit y).isVal = false := Bool.eq_false_iff.mpr hv
          rw [WFF.subst_optx_absent _ _ _ _ _ _ hO y _ φ hwt hv₀]
          have hsw := (substEnv_wit θ hθ hc hnp env hO hX (hθ.wit hO y X hX)).trans
            (witVal_none env (hθ.wit hO y X hX) hwt hv₀)
          constructor
          · intro h
            exact h.elim
          · rintro ⟨X', hX', hd', _⟩
            obtain rfl : X = X' := Option.some.inj (hX.symm.trans hX')
            rw [hsw] at hd'
            exact hd'.elim
      have hwt : (θ.wit y).isWit = true := Bool.not_eq_false _ ▸ hwt
      rw [WFF.subst_optx_wit _ _ _ _ _ _ hO y _ φ hwt]
      have hw : (θ.wit y).idxAlong [] = ι y := hc.wit hO y X hX [] (WitE.lands_nil hwt) (by up_free)
      obtain ⟨Z, hZ⟩ := WitE.wit_of (hθ.wit hO y X hX) hwt hw
      have hdom : ((substEnv θ hθ hnp env).wit y X hX).Dom ↔ (env.wit (ι y) Z hZ).Dom := by
        rw [substEnv_wit θ hθ hc hnp env hO hX (hθ.wit hO y X hX)]
        exact witVal_dom env hZ (hθ.wit hO y X hX) hwt hw
      constructor
      · rintro ⟨Z', hZ', hd, hsat⟩
        have hZZ : Z = Z' := Option.some.inj (hZ.symm.trans hZ')
        subst hZZ
        refine ⟨X, hX, hdom.mpr hd, ?_⟩
        rw [← substEnv_optIn θ hθ hc hnp env hO hX hw hwt hZ hd (hdom.mpr hd)]
        exact (sat_substG (_sΓ := ⟨fun hU => (sΓ.slots hU).optIn y⟩)
          (_sΔ := ⟨fun hU => (sΔ.slots hU).optIn (ι y)⟩) (θ.optIn y (ι y))
          (Subst.ok_optIn hθ hO hX hw hwt) (Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y)
          (hΔ.optIn (ι y)) (hnp.optIn y) (env.optPush (ι y) hZ hd) φ
          (fun hT hO' => (hop hT hO').optPush hZ hd) hTF hg hnpH
          (fun hU => ⟨(hnpΔ hU).1.optIn (ι y), (hnpΔ hU).2⟩)).mp hsat
      · rintro ⟨X', hX', hd', hsat⟩
        have hXX : X = X' := Option.some.inj (hX.symm.trans hX')
        subst hXX
        refine ⟨Z, hZ, hdom.mp hd', ?_⟩
        refine (sat_substG (_sΓ := ⟨fun hU => (sΓ.slots hU).optIn y⟩)
          (_sΔ := ⟨fun hU => (sΔ.slots hU).optIn (ι y)⟩) (θ.optIn y (ι y))
          (Subst.ok_optIn hθ hO hX hw hwt) (Subst.coh_optIn hθ hc hO hX hwt) (hΓ.optIn y)
          (hΔ.optIn (ι y)) (hnp.optIn y) (env.optPush (ι y) hZ (hdom.mp hd')) φ
          (fun hT hO' => (hop hT hO').optPush hZ _) hTF hg hnpH
          (fun hU => ⟨(hnpΔ hU).1.optIn (ι y), (hnpΔ hU).2⟩)).mpr ?_
        rw [substEnv_optIn θ hθ hc hnp env hO hX hw hwt hZ (hdom.mp hd') hd']
        exact hsat
  /- ⭐**`⇑`** (docs §12.67, 3d): one level out by `θ.up` (`sat_subst_up`), or both false where
     the substitution's home level is absent. -/
  | ι, Γ, Δ, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, fΔ, hnp, _, env, .up hU hh φ, _, hTF, hg,
      hnpH, hnpΔ => by
      obtain ⟨hT, hF⟩ := hTF hU
      simp only [WFF.subst, dif_pos (show ModalSys.T = false ∧ ModalSys.Four = false from
        ⟨hT, hF⟩)]
      split
      · rename_i l hl
        obtain ⟨⟨_, hl', hlc⟩, hrest, -⟩ := Subst.up_data hc hU hh hl
        rw [sat_up, sat_up]
        exact sat_subst_up θ hθ hc hnp (hnpH hU) (hnpΔ hU).2.homeD env hU hh hF
          (fΔ.fresh hU hF).self (hg hU) hl
          (Subst.ok_up hθ hl' hlc) φ _ fun E hE =>
            sat_substG (_sΓ := ⟨fun _ => (sΓ.slots hU).up⟩) (_sΔ := ⟨fun _ => (sΔ.slots hU).up⟩)
              (_fΔ := ⟨fun _ _ => (fΔ.fresh hU hF).up⟩)
              (θ.up Γ hU hF (fΔ.fresh hU hF).self l) (Subst.ok_up hθ hl' hlc)
              (Subst.coh_up hθ hT hl' hlc hrest) (hΓ.up (sΓ.slots hU)) (hΔ.up (sΔ.slots hU))
              (Ctx.noProjLast_upFrom (hnpH hU).homeD) E φ
              (fun hT' _ => absurd hT' (by rw [hT]; decide)) hTF hE (fun _ => (hnpH hU).up)
              (fun _ => ⟨Ctx.noProjLast_upFrom (hnpΔ hU).2.homeD, (hnpΔ hU).2.up⟩)
      · rename_i hl
        rw [sat_up, substEnv_upView_none θ hθ hnp env hU hl]
        exact Iff.rfl
  | ι, Γ, Δ, _, _, θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, hnp, _, env, .optx hO .ident y hy φ, hop,
      hTF, hg, hnpH, hnpΔ => by
      obtain ⟨X, hX⟩ := hy
      obtain ⟨hT, -, hr⟩ := Ctx.witT_spec hX
      have hw : (θ.at y).idxAlong [] = ι y := hc y _ hr [] (by up_free)
      obtain ⟨Z, hZ₀⟩ := SubE.ref_witness (Subst.okRef_at hθ hr) hw
      have hZ : Δ.witT (ι y) = some Z := Ctx.witT_of hT hO hZ₀
      have hop' := hop hT hO
      have hW : (substEnv θ hθ hnp env).witT y hX =
          posPart (entryVal env (θ.at y) (Subst.okRef_at hθ hr)) (M.frame.reflAcc hT _) := by
        unfold Env.witT
        rw [substEnv_ref θ hθ hnp env y]
      have hdom : ((substEnv θ hθ hnp env).witT y hX).Dom ↔ (env.witT (ι y) hZ).Dom := by
        rw [hW]
        exact posPart_entryVal_dom hT hO env hZ (Subst.okRef_at hθ hr) hw
      constructor
      · rintro ⟨Z', hZ', hd, hsat⟩
        obtain rfl : Z = Z' := Option.some.inj (hZ.symm.trans hZ')
        refine ⟨X, hX, hdom.mpr hd, ?_⟩
        rw [← substEnv_optInT θ hθ hnp env hop' hX hw hZ hd (hdom.mpr hd)]
        exact (sat_substG (_sΓ := ⟨fun hU => (sΓ.slots hU).optInT y⟩)
          (_sΔ := ⟨fun hU => (sΔ.slots hU).optInT (ι y)⟩) (θ.optInT y (ι y))
          (Subst.ok_optInT hθ hX hw) (Subst.coh_optInT hθ hc hX) (hΓ.optInT y)
          (hΔ.optInT (ι y)) (hnp.optInT y) (env.optPushT (ι y) hZ hd) φ
          (fun _ _ => hop'.optPushT hZ hd) hTF hg hnpH
          (fun hU => ⟨(hnpΔ hU).1.optInT (ι y), (hnpΔ hU).2⟩)).mp hsat
      · rintro ⟨X', hX', hd', hsat⟩
        obtain rfl : X = X' := Option.some.inj (hX.symm.trans hX')
        refine ⟨Z, hZ, hdom.mp hd', ?_⟩
        refine (sat_substG (_sΓ := ⟨fun hU => (sΓ.slots hU).optInT y⟩)
          (_sΔ := ⟨fun hU => (sΔ.slots hU).optInT (ι y)⟩) (θ.optInT y (ι y))
          (Subst.ok_optInT hθ hX hw) (Subst.coh_optInT hθ hc hX) (hΓ.optInT y)
          (hΔ.optInT (ι y)) (hnp.optInT y) (env.optPushT (ι y) hZ (hdom.mp hd')) φ
          (fun _ _ => hop'.optPushT hZ _) hTF hg hnpH
          (fun hU => ⟨(hnpΔ hU).1.optInT (ι y), (hnpΔ hU).2⟩)).mpr ?_
        rw [substEnv_optInT θ hθ hnp env hop' hX hw hZ (hdom.mp hd') hd']
        exact hsat
  | _, _, _, _, _, θ, hθ, hc, _, _, _, _, _, hnp, _, env, .here hT s t _, _, _, _, _, _ => by
      change Model.Realised hT (interp env (Term.subst _ θ hθ hc s))
        (interp env (Term.subst _ θ hθ hc t)) ↔ _
      rw [interp_subst θ hθ hc hnp env s, interp_subst θ hθ hc hnp env t]
      exact Iff.rfl
  | _, _, _, _, _, θ, hθ, hc, _, _, _, _, _, hnp, _, env, .back hB L s t, _, _, _, _, _ => by
      change Model.Backs L (interp env (Term.subst _ θ hθ hc s))
        (interp env (Term.subst _ θ hθ hc t)) ↔ _
      rw [interp_subst θ hθ hc hnp env s, interp_subst θ hθ hc hnp env t]
      exact Iff.rfl
  | _, Γ, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, hnp, _, env, .retS hB S t Φ, _, hTF, hg,
      hnpH, hnpΔ =>
      exists_congr fun a => exists_congr fun c => exists_congr fun e =>
        and_congr
          ((sat_substG (_sΓ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΓ (sΓ.slots hU)).insert _ _⟩)
              (_sΔ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΔ (sΔ.slots hU)).insert _ _⟩)
              (_hTF := hTF) (_hg := fun hU => Env.stackGen_boxPush env a hU (hg hU))
              (_hnpH := fun hU => Ctx.HomesNPL.boxIn hnp (hnpH hU))
              (_hnpΔ := fun hU => ⟨(Ctx.noProjLast_boxIn _).insert (.bnd d') _,
                Ctx.HomesNPL.boxIn (hnpΔ hU).1 (hnpΔ hU).2⟩)
              (θ.box.under d d' _ hΔ.boxIn.rf)
              (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
              (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
              (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) ((Ctx.noProjLast_boxIn Γ).insert (.bnd d) _)
              ((env.boxPush a c).extend (.bnd d') e) Φ).trans
            (iff_of_eq (congrArg (fun en => M.sat en Φ)
              ((substEnv_under θ.box (Subst.ok_box hθ) (Ctx.noProjLast_boxIn Γ) (env.boxPush a c)
                  _ hΔ.boxIn.rf e).trans
                (congrArg (fun en => Env.extend en (.bnd d) e) (substEnv_box θ hθ hnp env a))))))
          (by rw [interp_subst θ hθ hc hnp env t])
  | ι, Γ, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, hnp, _, env, .retxS hB y hy S t Φ, _, hTF,
      hg, hnpH, hnpΔ => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hr₀ := (hΔ.diaIn (ι y)).rf
      constructor
      · rintro ⟨Y, hr₁, a, c, e, hsat, hr⟩
        obtain ⟨X, hrX⟩ := hy
        have hE : (M.posEval (env.ref (ι y) hr₁)).1 =
            (M.posEval ((substEnv θ hθ hnp env).ref y hrX)).1 := by
          rw [substEnv_ref θ hθ hnp env y hrX, entryVal_dia_ext env _ hw hr₁]
        refine ⟨X, hrX, ⟨a.1, hE ▸ a.2⟩, c, e, ?_, ?_⟩
        · rw [← substEnv_dia θ hθ hnp env ⟨X, hrX⟩ hrX hr₁ hw a _,
            ← substEnv_under (θ.dia y (ι y)) (Subst.ok_dia hθ ⟨X, hrX⟩ hw)
              (Ctx.noProjLast_diaIn Γ y) (env.diaPush (ι y) hr₁ a c) _ hr₀ e]
          exact (sat_substG
            (_sΓ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) y).insert _ _⟩)
            (_sΔ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι y)).insert _ _⟩)
            (_hTF := hTF) (_hg := fun hU => Env.stackGen_boxPush env a.1 hU (hg hU))
            (_hnpH := fun hU => Ctx.HomesNPL.diaIn hnp (hnpH hU) y)
            (_hnpΔ := fun hU => ⟨(Ctx.noProjLast_diaIn _ (ι y)).insert (.bnd d') _,
              Ctx.HomesNPL.diaIn (hnpΔ hU).1 (hnpΔ hU).2 (ι y)⟩)
            ((θ.dia y (ι y)).under d d' _ hr₀)
            (Subst.ok_under (Subst.ok_dia hθ ⟨X, hrX⟩ hw) _ hr₀)
            (Subst.coh_under (Subst.ok_dia hθ ⟨X, hrX⟩ hw) (Subst.coh_dia hθ hc ⟨X, hrX⟩)
              (hΓ.diaIn y) _ hr₀)
            ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _)
            ((Ctx.noProjLast_diaIn Γ y).insert (.bnd d) _)
            ((env.diaPush (ι y) hr₁ a c).extend (.bnd d') e) Φ).mp hsat
        · rw [interp_subst θ hθ hc hnp env t] at hr
          exact hr
      · rintro ⟨X, hrX, a, c, e, hsat, hr⟩
        obtain ⟨Y, hr₁⟩ := SubE.ref_witness (Subst.okRef_at hθ hrX) hw
        have hE : (M.posEval (env.ref (ι y) hr₁)).1 =
            (M.posEval ((substEnv θ hθ hnp env).ref y hrX)).1 := by
          rw [substEnv_ref θ hθ hnp env y hrX, entryVal_dia_ext env _ hw hr₁]
        refine ⟨Y, hr₁, ⟨a.1, hE.symm ▸ a.2⟩, c, e, ?_, ?_⟩
        · refine (sat_substG
            (_sΓ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) y).insert _ _⟩)
            (_sΔ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι y)).insert _ _⟩)
            (_hTF := hTF) (_hg := fun hU => Env.stackGen_boxPush env a.1 hU (hg hU))
            (_hnpH := fun hU => Ctx.HomesNPL.diaIn hnp (hnpH hU) y)
            (_hnpΔ := fun hU => ⟨(Ctx.noProjLast_diaIn _ (ι y)).insert (.bnd d') _,
              Ctx.HomesNPL.diaIn (hnpΔ hU).1 (hnpΔ hU).2 (ι y)⟩)
            ((θ.dia y (ι y)).under d d' _ hr₀)
            (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hr₀)
            (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _ hr₀)
            ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _)
            ((Ctx.noProjLast_diaIn Γ y).insert (.bnd d) _)
            ((env.diaPush (ι y) hr₁ ⟨a.1, hE.symm ▸ a.2⟩ c).extend (.bnd d') e) Φ).mpr ?_
          rw [substEnv_under (θ.dia y (ι y)) (Subst.ok_dia hθ hy hw) (Ctx.noProjLast_diaIn Γ y)
              (env.diaPush (ι y) hr₁ ⟨a.1, hE.symm ▸ a.2⟩ c) _ hr₀ e,
            substEnv_dia θ hθ hnp env hy hrX hr₁ hw ⟨a.1, hE.symm ▸ a.2⟩ a.2]
          exact hsat
        · rw [interp_subst θ hθ hc hnp env t]
          exact hr
  | _, Γ, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, hnp, _, env, .link hV hF t Φ, _, hTF, hg,
      hnpH, hnpΔ =>
      forall_congr' fun a => forall_congr' fun c => by
        rw [interp_subst θ hθ hc hnp env t]
        exact (sat_substG (_sΓ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΓ (sΓ.slots hU)).insert _ _⟩)
            (_sΔ := ⟨fun hU => (Ctx.HomeSlots.boxIn hΔ (sΔ.slots hU)).insert _ _⟩)
            (_hTF := hTF) (_hg := fun hU => Env.stackGen_boxPush env a hU (hg hU))
            (_hnpH := fun hU => Ctx.HomesNPL.boxIn hnp (hnpH hU))
              (_hnpΔ := fun hU => ⟨(Ctx.noProjLast_boxIn _).insert (.bnd d') _,
                Ctx.HomesNPL.boxIn (hnpΔ hU).1 (hnpΔ hU).2⟩)
            (θ.box.under d d' _ hΔ.boxIn.rf)
            (Subst.ok_under (Subst.ok_box hθ) _ hΔ.boxIn.rf)
            (Subst.coh_under (Subst.ok_box hθ) (Subst.coh_box hθ hc) hΓ.boxIn _ hΔ.boxIn.rf)
            (hΓ.boxIn.insert _) (hΔ.boxIn.insert _) ((Ctx.noProjLast_boxIn Γ).insert (.bnd d) _)
            ((env.boxPush a c).extend (.bnd d') _) Φ).trans
          (iff_of_eq (congrArg (fun en => M.sat en Φ)
            ((substEnv_under θ.box (Subst.ok_box hθ) (Ctx.noProjLast_boxIn Γ) (env.boxPush a c)
                _ hΔ.boxIn.rf _).trans
              (congrArg (fun en => Env.extend en (.bnd d) _) (substEnv_box θ hθ hnp env a)))))
  | ι, Γ, _, d, d', θ, hθ, hc, hΓ, hΔ, sΓ, sΔ, _, hnp, _, env, .linkx hV hF y hy t Φ, _, hTF,
      hg, hnpH, hnpΔ => by
      have hw : (θ.at y).idxAlong [] = ι y := hy.elim fun _ hY => hc y _ hY [] (by up_free)
      have hr₀ := (hΔ.diaIn (ι y)).rf
      constructor
      · rintro ⟨Y, hr₁, a, c, hsat⟩
        obtain ⟨X, hrX⟩ := hy
        have hE : (M.posEval (env.ref (ι y) hr₁)).1 =
            (M.posEval ((substEnv θ hθ hnp env).ref y hrX)).1 := by
          rw [substEnv_ref θ hθ hnp env y hrX, entryVal_dia_ext env _ hw hr₁]
        refine ⟨X, hrX, ⟨a.1, hE ▸ a.2⟩, c, ?_⟩
        rw [interp_subst θ hθ hc hnp env t] at hsat
        have h₁ := (sat_substG
          (_sΓ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) y).insert _ _⟩)
          (_sΔ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι y)).insert _ _⟩)
          (_hTF := hTF) (_hg := fun hU => Env.stackGen_boxPush env a.1 hU (hg hU))
          (_hnpH := fun hU => Ctx.HomesNPL.diaIn hnp (hnpH hU) y)
            (_hnpΔ := fun hU => ⟨(Ctx.noProjLast_diaIn _ (ι y)).insert (.bnd d') _,
              Ctx.HomesNPL.diaIn (hnpΔ hU).1 (hnpΔ hU).2 (ι y)⟩)
          ((θ.dia y (ι y)).under d d' _ hr₀)
          (Subst.ok_under (Subst.ok_dia hθ ⟨X, hrX⟩ hw) _ hr₀)
          (Subst.coh_under (Subst.ok_dia hθ ⟨X, hrX⟩ hw) (Subst.coh_dia hθ hc ⟨X, hrX⟩)
            (hΓ.diaIn y) _ hr₀)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _)
          ((Ctx.noProjLast_diaIn Γ y).insert (.bnd d) _)
          ((env.diaPush (ι y) hr₁ a c).extend (.bnd d') _) Φ).mp hsat
        rw [substEnv_under (θ.dia y (ι y)) (Subst.ok_dia hθ ⟨X, hrX⟩ hw)
            (Ctx.noProjLast_diaIn Γ y) (env.diaPush (ι y) hr₁ a c) _ hr₀ _,
          substEnv_dia θ hθ hnp env ⟨X, hrX⟩ hrX hr₁ hw a _] at h₁
        exact h₁
      · rintro ⟨X, hrX, a, c, hsat⟩
        obtain ⟨Y, hr₁⟩ := SubE.ref_witness (Subst.okRef_at hθ hrX) hw
        have hE : (M.posEval (env.ref (ι y) hr₁)).1 =
            (M.posEval ((substEnv θ hθ hnp env).ref y hrX)).1 := by
          rw [substEnv_ref θ hθ hnp env y hrX, entryVal_dia_ext env _ hw hr₁]
        refine ⟨Y, hr₁, ⟨a.1, hE.symm ▸ a.2⟩, c, ?_⟩
        rw [interp_subst θ hθ hc hnp env t]
        refine (sat_substG
          (_sΓ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΓ (sΓ.slots hU) y).insert _ _⟩)
          (_sΔ := ⟨fun hU => (Ctx.HomeSlots.diaIn hΔ (sΔ.slots hU) (ι y)).insert _ _⟩)
          (_hTF := hTF) (_hg := fun hU => Env.stackGen_boxPush env a.1 hU (hg hU))
          (_hnpH := fun hU => Ctx.HomesNPL.diaIn hnp (hnpH hU) y)
            (_hnpΔ := fun hU => ⟨(Ctx.noProjLast_diaIn _ (ι y)).insert (.bnd d') _,
              Ctx.HomesNPL.diaIn (hnpΔ hU).1 (hnpΔ hU).2 (ι y)⟩)
          ((θ.dia y (ι y)).under d d' _ hr₀)
          (Subst.ok_under (Subst.ok_dia hθ hy hw) _ hr₀)
          (Subst.coh_under (Subst.ok_dia hθ hy hw) (Subst.coh_dia hθ hc hy) (hΓ.diaIn y) _ hr₀)
          ((hΓ.diaIn y).insert _) ((hΔ.diaIn (ι y)).insert _)
          ((Ctx.noProjLast_diaIn Γ y).insert (.bnd d) _)
          ((env.diaPush (ι y) hr₁ ⟨a.1, hE.symm ▸ a.2⟩ c).extend (.bnd d') _) Φ).mpr ?_
        rw [substEnv_under (θ.dia y (ι y)) (Subst.ok_dia hθ hy hw) (Ctx.noProjLast_diaIn Γ y)
            (env.diaPush (ι y) hr₁ ⟨a.1, hE.symm ▸ a.2⟩ c) _ hr₀ _,
          substEnv_dia θ hθ hnp env hy hrX hr₁ hw ⟨a.1, hE.symm ▸ a.2⟩ a.2]
        exact hsat

/-- ⭐**Substitution lemma** for formulas (`sat_substG` with `⇑`'s conditions dismissed while it is
    off). -/
theorem sat_subst {ι : VarSymb → VarSymb} {Γ Δ : Ctx} {d d' : ℕ} (θ : Subst σ Δ)
    (hθ : Subst.Ok Γ θ) (hc : Subst.Coh ι Γ θ) (hΓ : Γ.SlotsFrom d) (hΔ : Δ.SlotsFrom d')
    (hnp : Γ.NoProjLast) {w : M.frame.W} (env : M.Env Δ w) (φ : WFF σ Γ d)
    (_hop : ModalSys.T = true → ModalSys.Opt = true → env.OpenedT := by witT_off)
    (_hTF : ModalSys.upOn = true → ModalSys.T = false ∧ ModalSys.Four = false := by tf_off)
    (_hg : ∀ hU : ModalSys.upOn = true, StackGen (env.up hU) := by up_triv)
    (_hnpH : ModalSys.upOn = true → Γ.HomesNPL := by up_triv)
    (_hnpΔ : ModalSys.upOn = true → Δ.NoProjLast ∧ Δ.HomesNPL := by up_triv) :
    M.sat env (WFF.subst ι θ hθ hc hΓ hΔ φ) ↔ M.sat (substEnv θ hθ hnp env) φ :=
  sat_substG θ hθ hc hΓ hΔ hnp env φ _hop _hTF _hg _hnpH _hnpΔ

end Model

end V12M
