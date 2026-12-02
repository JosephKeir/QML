import QML.QML_v12m_OBTerm
import QML.QML_v12m_UpCount
import QML.QML_v12m_SubstEta
import QML.QML_v12m_SemEqH

/-!
# QML v12m — OB's truth lemma for `⇑`-free formulas (docs §12.88 3, E3)

OA's `OATruth` on `OBData`, for formulas with no `⇑` (`WFF.upCount = 0`; §12.88 3: the up-local
formulas are not closed under subformulas, the `⇑`-free ones are, and every one is up-local).

* ⭐`obsat_boxPush`: along an arrow, the canonical environment pushed into `□` (with **any** arrow
  back) satisfies an up-local formula exactly when the target satisfies its translation.  OA
  proved the two environments equal; under `⇑` their stacks differ, so the values and witnesses
  are matched (`val_substEnv_of_obagree`, `ob_posPart_edge`) and `Model.sat_upLocal` does the
  rest.
* ⭐`ob_boxCase`: the `□` case, through `D.tr`/`D.ex` (up-local).
* ⭐`ob_arrowCase`: `◇⁰_y χ` at a witness root, read at the name **by substitution**
  (`Proof.opt_readValT`/`readValT_opt`, §12.90); absent witnesses make both sides false.
* `◇_x` through the bridge (`diaOpt_arrow`); `⇑` cannot occur at a world's flat language.
* ⭐`obtruth`: the truth lemma for `⇑`-free formulas.
-/

namespace V12M

set_option linter.unusedSectionVars false

variable [ModalSys]

namespace OBArrow

open BArrow GArrow

variable {σ : Signature} [Countable σ.FuncSyms] [Countable σ.RelSyms] {D : OBData σ}
  {hU : ModalSys.upOn = true}

/-! ## Contexts with no home -/

theorem stack_eq_of_none {F : Frame σ} {w : F.W} :
    ∀ {o : Option Ctx}, o = none → ∀ s s' : F.Stack o w, s = s'
  | _, rfl, _, _ => rfl

theorem upAgree_of_home_none {M : Model σ} {Γ Γ' : Ctx} {h : Γ.Le Γ'} {w : M.frame.W}
    {env : M.Env Γ w} {env' : M.Env Γ' w} (hΓ : Γ.home = none) : Model.Env.UpAgree h env env' :=
  fun _ => stack_eq_of_none hΓ _ _

theorem stackGen_of_home_none {M : Model σ} {Γ : Ctx} {w : M.frame.W} (env : M.Env Γ w)
    (hΓ : Γ.home = none) : ∀ hU : ModalSys.upOn = true, Model.StackGen (env.up hU) := by
  intro hU
  have key : ∀ {o : Option Ctx}, o = none → ∀ s : M.frame.Stack o w, Model.StackGen s := by
    rintro _ rfl _
    trivial
  exact key hΓ _

theorem homesNPL_of_home_none {Γ : Ctx} (hΓ : Γ.home = none) : Γ.HomesNPL := by
  unfold Ctx.HomesNPL
  rw [hΓ]
  trivial

theorem WFF.upCount_instantiate_le {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) {T : VarType}
    {a : Ann T} (t : Term σ Γ T a) (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) :
    (WFF.instantiate hs t φ).upCount ≤ φ.upCount :=
  WFF.upCount_subst_le _ _ _ _ _ φ

theorem WFF.size_instantiate_le {Γ : Ctx} {d : ℕ} (hs : Γ.SlotsFrom d) {T : VarType}
    {a : Ann T} (t : Term σ Γ T a) (φ : WFF σ (Γ.insert (.bnd d) T) (d + 1)) :
    (WFF.instantiate hs t φ).size ≤ φ.size :=
  WFF.size_subst_le _ _ _ _ _ φ

/-! ## The canonical environments -/

variable (D hU) in
/-- The model is a model proper: its `Ind` is equality. -/
theorem ob_indInv : (obmodel D hU).IndInvariant :=
  Model.indInvariant_of_eq (fun _ _ h => h)
    fun hS => (ob_absurd hU (ModalSys.noOpt_of_BStrong hS)).elim

/-- A world's language declares no identity reading. -/
theorem obcanonEnv_openedT (s : D.W) (i : ℕ) : (obcanonEnv D hU s i).OpenedT :=
  fun z _ _ hv => by
    obtain ⟨r, hr⟩ := ((D.w s).flat i).ty _ _ hv
    cases hr

/-- ⭐**Soundness at a canonical environment.** -/
theorem ob_sound {s : D.W} {j : ℕ} {Δ : List (WFF σ ((D.w s).ctx j) 0)}
    {φ : WFF σ ((D.w s).ctx j) 0} (p : Proof σ _ Δ φ)
    (hΔ : ∀ ψ ∈ Δ, (obmodel D hU).sat (obcanonEnv D hU s j) ψ) :
    (obmodel D hU).sat (obcanonEnv D hU s j) φ :=
  Model.soundness_up p (obmodel D hU) (ob_indInv D hU) (obcanonEnv D hU s j)
    (fun h => absurd hU (by rw [h]; decide)) (Ctx.Presented.noProjLast _)
    (obcanonEnv_openedT s j) (Model.homesOK_of_home_none _ ((D.w s).flat j).home) hΔ

/-- The canonical environment at a later stage agrees with the one at an earlier stage. -/
theorem obcanonEnv_le (s : D.W) {i j : ℕ} (hij : i ≤ j) :
    Model.Env.Agree ((D.w s).le hij) (obcanonEnv D hU s i) (obcanonEnv D hU s j) :=
  fun v T hv => obtoDom_congr (by
    rw [show Term.eta (σ := σ) v T _ = Term.mono ((D.w s).le hij) (Term.eta v T _) from
      (Term.mono_eta _ v T _).symm, obden_mono]
    exact obden_congr _ _ _ _ _ _) _ _

/-- A witness root's canonical value depends only on the root. -/
theorem obcanonWit_congr {s : D.W} {i : ℕ} {y y' : VarSymb} {X : VarType} (e : y = y')
    (hy : ((D.w s).ctx i).wit y = some X) (hy' : ((D.w s).ctx i).wit y' = some X) :
    obcanonWit D hU s i y X hy = obcanonWit D hU s i y' X hy' := by
  subst e
  rfl

/-- ⭐**The witnesses agree across stages.** -/
theorem obcanonEnv_witAgree (s : D.W) {i j : ℕ} (hij : i ≤ j) :
    Model.Env.WitAgree ((D.w s).le hij) (obcanonEnv D hU s i) (obcanonEnv D hU s j) :=
  fun y X hy => Part.ext' Iff.rfl fun h₁ h₂ => by
    obtain rfl : h₁ = h₂ := rfl
    refine obtoDom_congr ?_ _ _
    have hK : max i h₁.name.i₀ ≤ max j h₁.name.i₀ := max_le_max hij le_rfl
    rw [show Term.eta (σ := σ) (.root (.free h₁.name.c)) X
        (obcanonWit_ref (hU := hU) ((D.w s).le hij |>.wit _ _ hy) h₁.name) =
      Term.mono ((D.w s).le hK) (Term.eta (.root (.free h₁.name.c)) X
        (obcanonWit_ref (hU := hU) hy h₁.name)) from (Term.mono_eta _ _ X _).symm,
      obden_mono]
    exact obden_congr _ _ _ _ _ _

/-- … and into a binder. -/
theorem obcanonEnv_witAgree_ins (s : D.W) {i j : ℕ} (hij : i ≤ j) (r : Root)
    {A : VarType} (o : (obframe D hU).Dom A s) (o' : (obframe D hU).Dom A s) :
    Model.Env.WitAgree (((D.w s).le hij).insert r A) ((obcanonEnv D hU s i).extend r o)
      ((obcanonEnv D hU s j).extend r o') :=
  fun y X hy => obcanonEnv_witAgree s hij y X (Ctx.insert_wit_some hy)

/-- A denotable object is the value of a term at a later stage. -/
theorem obinterp_lift {A : VarType} {s : D.W} {i i' : ℕ} {a : Ann A}
    {t' : Term σ ((D.w s).ctx i') A a} {o : (obframe D hU).Dom A s}
    (ht' : obden D hU s i' (Ctx.Le.refl _) t' = obfromDom D hU A s o) (hK : i' ≤ i) :
    Model.interp (obcanonEnv D hU s i) ((D.w s).liftT hK t') = o :=
  (interp_obcanon _ (Model.Env.Agree.refl' _)).trans
    ((obtoDom_congr ((obden_mono _ t' s _ _).trans ((obden_congr t' s _ i' _ _).trans ht')) _
      _).trans (obtoDom_fromDom D hU A s o))

/-! ## One arrow: values and witnesses -/

/-- An environment agreeing with a substitution's chain has the substituted canonical
    environment's values. -/
theorem val_substEnv_of_obagree {Γ : Ctx} [Γ.NoSlots] (hnp : Γ.NoProjLast) {t : D.W}
    {j : ℕ} {ι : VarSymb → VarSymb} (θ : Subst σ ((D.w t).ctx j)) (hθ : Subst.Ok Γ θ)
    (hc : Subst.Coh ι Γ θ) (env : (obmodel D hU).Env Γ t)
    (hag : OBAgree D hU (.sub θ hθ hc (.nil _)) env) (v : VarSymb) (T : VarType)
    (hv : Γ v = some T) :
    env v T hv = Model.substEnv θ hθ hnp (obcanonEnv D hU t j) v T hv := by
  have hlp := hnp v T hv
  have href : Γ.ref v = some T := (Ctx.ref_nonproj Γ hlp).trans hv
  rw [← Model.Env.ref_of_nonproj env hlp href hv, hag v T href,
    ← Model.Env.ref_of_nonproj (Model.substEnv θ hθ hnp (obcanonEnv D hU t j)) hlp href hv,
    ← Model.interp_eta, ← Model.interp_subst θ hθ hc,
    interp_obcanon _ (Model.Env.Agree.refl' _)]
  rfl

/-- The name of `y`'s witness root along an arrow is declared past it, at the content's type. -/
theorem obname_ref {s : D.W} (a : D.Acc s) {y : VarSymb} (hm : OBMem D hU s a y) {i : ℕ}
    {X : VarType} (hr : ((D.w s).ctx i).ref y = some (.VTypeDia X)) :
    ((D.w a.1).ctx (max (D.stg s a.1 i) hm.name.i₀)).ref (.root (.free hm.name.c)) = some X := by
  have h₁ := hm.name.decl (le_max_right (D.stg s a.1 i) hm.name.i₀)
  rw [((D.w a.1).le (le_max_left _ _)).wit _ _ (obawt_wit D hU a.2.down i hr)] at h₁
  cases h₁
  exact hm.name.declName (le_max_right _ _)

/-- ⭐**Along an arrow a possible address's η-expansion, translated into the arrow view and read
    at the name, is the name.** -/
theorem obContent_eta_edge {s : D.W} (a : D.Acc s) {y : VarSymb} (hm : OBMem D hU s a y)
    {i : ℕ} {X : VarType} (hr : ((D.w s).ctx i).ref y = some (.VTypeDia X)) :
    obContent a hm ⟨X, hr⟩ (Term.eta y.content X (Ctx.ref_diaIn_content hr)) =
      ⟨_, Term.eta (.root (.free hm.name.c)) X (obname_ref a hm hr)⟩ := by
  have hO := obO hU
  have hk := obKO hU
  have hwt := obawt_wit D hU a.2.down i hr
  have hz := Ctx.ref_optIn_content hwt
  have hat : ((eSW σ ((D.w a.1).ctx (D.stg s a.1 i)) (D.f s a.1) (D.fw s a.1)).optIn
      y (eIdxW (D.f s a.1) (D.fw s a.1) y)).at (.step y .dia) =
      .ren (.step (eIdxW (D.f s a.1) (D.fw s a.1) y) .dia) := by
    rw [Subst.at_nonproj _ rfl, Subst.optIn_content]
    rfl
  have e1 : obTrX D hU a.2.down i y ⟨X, hr⟩ (Term.eta y.content X (Ctx.ref_diaIn_content hr)) =
      ⟨_, Term.eta (.step (obawt D s a.1 y) .dia) X hz⟩ := by
    change (⟨_, Term.subst _ _ _ _ (Term.mono _ (Term.eta y.content X _))⟩ :
      Σ b, Term σ _ X b) = _
    rw [Term.mono_eta]
    refine (sig_subst _ _ _ (Term.eta_congr (VarSymb.content_dia hk) X _
      (Ctx.ref_optIn_content (boxIn_wit_of (arrowWit_of_upOn hU) hr)))).trans ?_
    exact Term.subst_eta_renAt _ _ _ X _ _ _ hz hat
  have hK := le_max_left (D.stg s a.1 i) hm.name.i₀
  have hzK : (((D.w a.1).ctx (max (D.stg s a.1 i) hm.name.i₀)).optIn (obawt D s a.1 y)).ref
      (.step (obawt D s a.1 y) .dia) = some X :=
    Ctx.ref_optIn_content (((D.w a.1).le hK).wit _ _ hwt)
  unfold obContent
  rw [e1]
  dsimp only
  rw [Term.mono_eta]
  unfold readS
  refine Term.subst_eta_tm _ _ _ X _ hzK _ ?_
  rw [Subst.at_nonproj _ rfl, Subst.optVal_content]
  change ((nameSub hO hm.name _).wit (obawt D s a.1 y)).valBody = _
  rw [Subst.setWit_wit_self]
  have hXA : X = hm.name.A := by
    have h₁ := hm.name.decl (le_max_right (D.stg s a.1 i) hm.name.i₀)
    rw [((D.w a.1).le hK).wit _ _ hwt] at h₁
    cases h₁
    rfl
  subst hXA
  rfl

/-- ⭐**A possible address read along an arrow is its witness root's canonical value.** -/
theorem ob_posPart_edge (s : D.W) (i : ℕ) (a : D.Acc s) {y : VarSymb} {X : VarType}
    (hr : ((D.w s).ctx i).ref y = some (.VTypeDia X)) :
    Model.posPart (M := obmodel D hU) ((obcanonEnv D hU s i).ref y hr) a =
      obcanonWit D hU a.1 (D.stg s a.1 i) (obawt D s a.1 y) X (obawt_wit D hU a.2.down i hr) := by
  rw [obagree_canon (D := D) (hU := hU) s i y _ hr]
  refine Part.ext' ?_ fun h₁ h₂ => ?_
  · exact obden_diatm_mem (D := D) (hU := hU) (Ctx.Le.refl _) y ⟨X, hr⟩
      (Term.eta y.content X (Ctx.ref_diaIn_content hr)) a
  · change obtoDom D hU X a.1 ((obden D hU s i (Ctx.Le.refl _)
      (Term.diatm y ⟨X, hr⟩ (Term.eta y.content X (Ctx.ref_diaIn_content hr)))).c
        ⟨a, h₁⟩) _ = _
    refine obtoDom_congr ?_ _ _
    refine (obden_diatm_cont (Ctx.Le.refl _) y ⟨X, hr⟩
      (Term.eta y.content X (Ctx.ref_diaIn_content hr)) a h₁).trans ?_
    rw [Term.mono_eta]
    exact obden_sigma _ (obContent_eta_edge a _ hr)

variable (D) in
/-- A `□` view's formula translated along an arrow. -/
noncomputable abbrev obTrW {s t : D.W} (h : D.R s t) (i : ℕ)
    (φ : WFF σ ((D.w s).ctx i).boxIn 0) : WFF σ ((D.w t).ctx (D.stg s t i)) 0 :=
  WFF.subst (eIdxW (D.f s t) (D.fw s t)) (eSW σ _ (D.f s t) (D.fw s t))
    (ok_eSW (D.entOk h i) (D.witOk h i)) (coh_eSW (D.entOk h i) (D.witOk h i))
    Ctx.NoSlots.slots Ctx.NoSlots.slots φ

/-- ⭐**Along an arrow, with any arrow back, the `□` view satisfies an up-local formula exactly
    when the end satisfies its translation.** -/
theorem obsat_boxPush (s : D.W) (i : ℕ) (a : D.Acc s) (c : (obframe D hU).Back a)
    (φ : WFF σ ((D.w s).ctx i).boxIn 0) (hφ : φ.upReach = 0) :
    (obmodel D hU).sat ((obcanonEnv D hU s i).boxPush a c) φ ↔
      (obmodel D hU).sat (obcanonEnv D hU a.1 (D.stg s a.1 i)) (obTrW D a.2.down i φ) := by
  have hag : OBAgree D hU (.sub (eSW σ _ (D.f s a.1) (D.fw s a.1))
      (ok_eSW (D.entOk a.2.down i) (D.witOk a.2.down i))
      (coh_eSW (D.entOk a.2.down i) (D.witOk a.2.down i)) (.nil _))
      ((obcanonEnv D hU s i).boxPush a c) :=
    obagree_boxPush (.nil _) _ (obagree_canon (D := D) (hU := hU) s i) a c
  have hθ := ok_eSW (D.entOk a.2.down i) (D.witOk a.2.down i)
  have hv : ∀ v T (h : ((D.w s).ctx i).boxIn v = some T),
      ((obcanonEnv D hU s i).boxPush a c) v T h =
      Model.substEnv (eSW σ _ (D.f s a.1) (D.fw s a.1)) hθ (Ctx.noProjLast_boxIn _)
        (obcanonEnv D hU a.1 (D.stg s a.1 i)) v T h := fun v T h =>
    val_substEnv_of_obagree _ _ _ (coh_eSW (D.entOk a.2.down i) (D.witOk a.2.down i)) _ hag v
      T h
  have hw : ∀ y X (h : ((D.w s).ctx i).boxIn.wit y = some X),
      ((obcanonEnv D hU s i).boxPush a c).wit y X h =
      (Model.substEnv (eSW σ _ (D.f s a.1) (D.fw s a.1)) hθ (Ctx.noProjLast_boxIn _)
        (obcanonEnv D hU a.1 (D.stg s a.1 i))).wit y X h := fun y X hy => by
    obtain ⟨-, -, hr⟩ := Ctx.boxIn_wit.mp hy
    have hn : ((D.w s).ctx i).boxIn (.step y .dia) ≠ some X := by
      rw [boxIn_dia_none]
      exact nofun
    rw [Model.substEnv_wit_of_not _ _ _ _ hy hn (hθ.wit (obO hU) y X hy)]
    change Model.posPart (M := obmodel D hU) ((obcanonEnv D hU s i).ref y hr) a =
      obcanonWit D hU a.1 (D.stg s a.1 i) (.root (.free (D.fw s a.1 y))) X
        (hθ.wit (obO hU) y X hy)
    rw [ob_posPart_edge s i a hr]
    have e : VarSymb.root (.free (D.fw s a.1 y)) = obawt D s a.1 y :=
      (coh_eSW (D.entOk a.2.down i) (D.witOk a.2.down i)).wit (obO hU) y X hy []
        (WitE.lands_nil rfl)
        (by up_free)
    exact obcanonWit_congr e.symm _ _
  have key := Model.sat_upLocal hv hw φ hφ
  rw [WFF.mono_refl] at key
  refine key.symm.trans ?_
  exact (Model.sat_subst _ _ (coh_eSW (D.entOk a.2.down i) (D.witOk a.2.down i))
    Ctx.NoSlots.slots Ctx.NoSlots.slots _ _ φ (fun hT => (ob_absurdT hU hT).elim)
    (fun _ => ⟨ModalSys.noT_of_upOn hU, ModalSys.noFour_of_upOn hU⟩)
    (stackGen_of_home_none _ ((D.w a.1).flat _).home)
    (fun _ => Ctx.homeNPL_iff.mpr ⟨Ctx.Presented.noProjLast _,
      homesNPL_of_home_none ((D.w s).flat i).home⟩)
    (fun _ => ⟨Ctx.Presented.noProjLast _, homesNPL_of_home_none ((D.w a.1).flat _).home⟩)).symm

/-- ⭐**The `□` case**, for an up-local body, given the truth lemma at its translations. -/
theorem ob_boxCase (s : D.W) (i : ℕ) (χ : WFF σ ((D.w s).ctx i).boxIn 0) (hχ : χ.upReach = 0)
    (H : ∀ (t : D.W) (h : D.R s t),
      (obmodel D hU).sat (obcanonEnv D hU t (D.stg s t i)) (obTrW D h i χ) ↔
        obTrW D h i χ ∈ (D.w t).M (D.stg s t i)) :
    (obmodel D hU).sat (obcanonEnv D hU s i) (.box χ) ↔ .box χ ∈ (D.w s).M i := by
  change (∀ a (c : (obframe D hU).Back a),
    (obmodel D hU).sat ((obcanonEnv D hU s i).boxPush a c) χ) ↔ _
  constructor
  · intro hsat
    by_contra hnot
    obtain ⟨t, h, hneg⟩ := D.ex s i χ hχ hnot
    have h1 := (obsat_boxPush s i ⟨t, ⟨h⟩⟩ ((obframe D hU).someBack _) χ hχ).mp
      (hsat ⟨t, ⟨h⟩⟩ _)
    have h2 := (H t h).mp h1
    exact ((D.w t).mcs _).neg_mem_iff.mp hneg h2
  · intro hmem a c
    exact (obsat_boxPush s i a c χ hχ).mpr ((H a.1 a.2.down).mpr (D.tr a.2.down i χ hχ hmem))

/-! ## The arrow-witness case -/

omit [Countable σ.FuncSyms] [Countable σ.RelSyms] in
/-- The name sentence weakened. -/
theorem ob_nameSent_mono (hO : ModalSys.Opt = true) {Γ Γ' : Ctx} (h : Γ.Le Γ') {x : VarSymb}
    {A : VarType} (hx : Γ.wit x = some A) {a : Ann A} (t : Term σ Γ A a) :
    WFF.mono h (TCanon.nameSentD hO hx t) =
      TCanon.nameSentD hO (h.wit _ _ hx) (Term.mono h t) := by
  change WFF.optx hO .arrow x _ (WFF.mono (h.optInK .arrow x) (eqH hO A _ _)) =
    WFF.optx hO .arrow x _ (eqH hO A (Term.eta (.step x .dia) A _)
      (Term.mono (Ctx.le_optIn Γ' x) (Term.mono h t)))
  rw [eqH_mono, Term.mono_eta, Term.mono_mono, Term.mono_mono]

/-- ⭐**The name sentence is true**: past the name, the witness root is present with its content
    `≡` to the name. -/
theorem ob_sat_nameSent {t : D.W} {y : VarSymb} (hp : BWorld.ArrPres (obO hU) (D.w t) y) {j : ℕ}
    (hj : hp.name.i₀ ≤ j) :
    (obmodel D hU).sat (obcanonEnv D hU t j)
      (WFF.witIsT (obO hU) (hp.name.decl hj)
        (Term.eta (.root (.free hp.name.c)) hp.name.A (hp.name.declName hj))) := by
  have hd : ((obcanonEnv D hU t j).wit y hp.name.A (hp.name.decl hj)).Dom := hp
  refine ⟨hp.name.A, hp.name.decl hj, hd, ?_⟩
  rw [Model.sat_eqH (obO hU)]
  rw [Model.interp_eta, Model.interp_mono (Model.Env.agree_optPush _ (hp.name.decl hj) hd),
    Model.interp_eta]
  rw [Model.Env.ref_of_nonproj _ rfl _ (Ctx.optIn_content (hp.name.decl hj))]
  change (if hv' : VarSymb.step y .dia = .step y .dia then _ else _) = _
  rw [dif_pos rfl]
  change obtoDom D hU _ t (obden D hU t (max j hp.name.i₀) (Ctx.Le.refl _)
      (Term.eta (.root (.free hp.name.c)) hp.name.A _)) _ =
    obtoDom D hU _ t (obden D hU t j (Ctx.Le.refl _)
      (Term.eta (.root (.free hp.name.c)) hp.name.A _)) _
  refine obtoDom_congr ?_ _ _
  rw [show Term.eta (σ := σ) (.root (.free hp.name.c)) hp.name.A _ =
      Term.mono ((D.w t).le (le_max_left j hp.name.i₀))
        (Term.eta _ _ (hp.name.declName hj)) from (Term.mono_eta _ _ _ _).symm, obden_mono]
  exact obden_congr _ _ _ _ _ _

/-- ⭐**The arrow-witness case of the truth lemma**, given it at the world below a size bound for
    `⇑`-free formulas: the view read at the name by substitution (`readValT`, §12.90). -/
theorem ob_arrowCase (n : ℕ) (t : D.W)
    (IH : ∀ (j : ℕ) (φ : WFF σ ((D.w t).ctx j) 0), φ.size < n → φ.upCount = 0 →
      ((obmodel D hU).sat (obcanonEnv D hU t j) φ ↔ φ ∈ (D.w t).M j))
    (i : ℕ) {y : VarSymb} (hy : ∃ X, ((D.w t).ctx i).witK .arrow y = some X)
    (χ : WFF σ (((D.w t).ctx i).optIn y) 0) (hχ : χ.size < n) (hχu : χ.upCount = 0) :
    (obmodel D hU).sat (obcanonEnv D hU t i) (.optx (obO hU) .arrow y hy χ) ↔
      .optx (obO hU) .arrow y hy χ ∈ (D.w t).M i := by
  have hO := obO hU
  obtain ⟨X, hyX⟩ := hy
  change ((D.w t).ctx i).wit y = some X at hyX
  by_cases hs : BWorld.ArrPres hO (D.w t) y
  swap
  · constructor
    · rintro ⟨X', h', hd, -⟩
      exact (hs hd).elim
    · intro hmem
      refine (hs ⟨i, X, hyX, BWorld.mem_of_provable (Δ := [_])
        (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hmem) ⟨?_⟩⟩).elim
      exact Proof.K_opt hO .arrow y ⟨X, hyX⟩ (Δ₁ := []) (Δ₂ := []) (φ := .top) (ψ := χ)
        .top_intro
  have hK : i ≤ i ⊔ hs.name.i₀ := le_sup_left
  have hle := (D.w t).le hK
  have hyK : ((D.w t).ctx (i ⊔ hs.name.i₀)).wit y = some X := hle.wit _ _ hyX
  have hXA : X = hs.name.A := by
    have h₁ := hs.name.decl (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)
    rw [hyK] at h₁
    cases h₁
    rfl
  subst hXA
  have hcf := ((D.w t).flat (i ⊔ hs.name.i₀)).contentFree hyK
  set tm := Term.eta (σ := σ) (.root (.free hs.name.c)) hs.name.A
    (hs.name.declName le_sup_right)
  set χK := WFF.mono (hle.optIn y) χ
  have hns := ob_sat_nameSent (D := D) (hU := hU) hs
    (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)
  have hnsm : WFF.witIsT hO (hs.name.decl le_sup_right) tm ∈ (D.w t).M (i ⊔ hs.name.i₀) := by
    have h₀ := (BWorld.mem_lift (w := D.w t) (le_sup_right : hs.name.i₀ ≤ i ⊔ hs.name.i₀)).mp
      hs.name.nameSent_mem
    rw [ob_nameSent_mono, Term.mono_eta] at h₀
    exact h₀
  set Φt := WFF.readValT hO hyK hcf tm χK with hΦt
  have hsz : Φt.size < n := by
    have h1 : Φt.size ≤ χK.size := by
      rw [hΦt]
      exact WFF.size_subst_le _ _ _ _ _ χK
    rw [WFF.size_mono] at h1
    exact lt_of_le_of_lt h1 hχ
  have hu : Φt.upCount = 0 := by
    have h1 : Φt.upCount ≤ χK.upCount := by
      rw [hΦt]
      exact WFF.upCount_subst_le _ _ _ _ _ χK
    rw [WFF.upCount_mono, hχu] at h1
    exact Nat.le_zero.mp h1
  have hpre : ∀ φ : WFF σ ((D.w t).ctx (i ⊔ hs.name.i₀)) 0,
      (obmodel D hU).sat (obcanonEnv D hU t (i ⊔ hs.name.i₀)) φ →
      ∀ ψ ∈ [φ, WFF.witIsT hO (hs.name.decl le_sup_right) tm],
        (obmodel D hU).sat (obcanonEnv D hU t (i ⊔ hs.name.i₀)) ψ := by
    intro φ hφ ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hφ
    · rw [List.mem_singleton.mp hψ]
      exact hns
  have hmpre : ∀ φ : WFF σ ((D.w t).ctx (i ⊔ hs.name.i₀)) 0,
      φ ∈ (D.w t).M (i ⊔ hs.name.i₀) →
      ∀ ψ ∈ [φ, WFF.witIsT hO (hs.name.decl le_sup_right) tm],
        ψ ∈ (D.w t).M (i ⊔ hs.name.i₀) := by
    intro φ hφ ψ hψ
    rcases List.mem_cons.mp hψ with rfl | hψ
    · exact hφ
    · rw [List.mem_singleton.mp hψ]
      exact hnsm
  calc (obmodel D hU).sat (obcanonEnv D hU t i) (.optx hO .arrow y ⟨_, hyX⟩ χ)
      ↔ (obmodel D hU).sat (obcanonEnv D hU t (i ⊔ hs.name.i₀))
          (.optx hO .arrow y ⟨_, hyK⟩ χK) :=
        (Model.sat_mono (obcanonEnv_le t hK) (.optx hO .arrow y ⟨_, hyX⟩ χ)
          (fun _ => obcanonEnv_witAgree t hK)
          (upAgree_of_home_none ((D.w t).flat i).home)).symm
    _ ↔ (obmodel D hU).sat (obcanonEnv D hU t (i ⊔ hs.name.i₀)) Φt :=
        ⟨fun h => ob_sound (Proof.opt_readValT hO hyK hcf tm χK) (hpre _ h),
          fun h => ob_sound (Proof.readValT_opt hO hyK hcf tm χK) (hpre _ h)⟩
    _ ↔ Φt ∈ (D.w t).M (i ⊔ hs.name.i₀) := IH _ _ hsz hu
    _ ↔ .optx hO .arrow y ⟨_, hyK⟩ χK ∈ (D.w t).M (i ⊔ hs.name.i₀) :=
        ⟨fun h => BWorld.mem_of_provable (w := D.w t) (i := i ⊔ hs.name.i₀)
            (hmpre _ h) ⟨Proof.readValT_opt hO hyK hcf tm χK⟩,
          fun h => BWorld.mem_of_provable (w := D.w t) (i := i ⊔ hs.name.i₀)
            (hmpre _ h) ⟨Proof.opt_readValT hO hyK hcf tm χK⟩⟩
    _ ↔ .optx hO .arrow y ⟨_, hyX⟩ χ ∈ (D.w t).M i := by
        rw [BWorld.mem_lift (w := D.w t) hK]
        exact Iff.rfl

/-! ## The truth lemma -/

/-- The truth lemma for atoms. -/
theorem relSat_obcanon : ∀ {Γ : Ctx} {n : ℕ} (ρ : Rel σ Γ n) {s : D.W} {i : ℕ}
    {e : Γ.Le ((D.w s).ctx i)} {env : (obmodel D hU).Env Γ s},
    Model.Env.Agree e env (obcanonEnv D hU s i) →
    ∀ (args : Fin n → (D.w s).D) (ts : Fin n → Term σ Γ .Var .var),
      (∀ k, args k = (D.w s).cls i (Term.mono e (ts k))) →
      (Model.relSat env ρ args ↔
        WFF.mono e (.atom ((Spine.ofFn ts).fillR ρ)) ∈ (D.w s).M i)
  | _, _, .R ⟨r, rfl⟩, s, i, e, _, _, args, ts, hts => by
      change (D.w s).canonRel r (fun k => args (Fin.cast rfl k)) ↔ _
      rw [WFF.mono_fillR, Spine.mono_ofFn,
        show (fun k => args (Fin.cast rfl k)) = fun k => (D.w s).cls i (Term.mono e (ts k)) from
          funext fun k => hts k,
        BWorld.canonRel_cls]
      rfl
  | _, _, .eval ρ t, s, i, e, env, hag, args, ts, hts => by
      change Model.relSat env ρ (Fin.cons (Model.interp env t) args) ↔ _
      have h0 : Model.interp env t = (D.w s).cls i (Term.mono e t) :=
        (interp_obcanon t hag).trans (obden_var_mono e t)
      rw [relSat_obcanon ρ hag (Fin.cons (Model.interp env t) args) (Fin.cons t ts)
        (fun k => by cases k using Fin.cases <;> simp [h0, hts]), Spine.ofFn_cons]
      rfl

/-- A `◇⁰_x` formula translated along an arrow is a `◇⁰` formula, its body no larger and no
    less `⇑`-free. -/
theorem obTrW_arrow {s t : D.W} (h : D.R s t) (i : ℕ) (hO : ModalSys.Opt = true) {x : VarSymb}
    (hx : ∃ X, ((D.w s).ctx i).boxIn.wit x = some X)
    (φ : WFF σ (((D.w s).ctx i).boxIn.optIn x) 0) :
    ∃ (y : VarSymb) (hy : ∃ X, ((D.w t).ctx (D.stg s t i)).witK .arrow y = some X)
      (ψ : WFF σ (((D.w t).ctx (D.stg s t i)).optIn y) 0),
      obTrW D h i (.optx hO .arrow x hx φ) = .optx hO .arrow y hy ψ ∧
        ψ.size ≤ φ.size ∧ ψ.upCount ≤ φ.upCount := by
  have hwt : ((eSW σ ((D.w t).ctx (D.stg s t i)) (D.f s t) (D.fw s t)).wit x).isWit = true := rfl
  refine ⟨_, _, _, WFF.subst_optx_wit _ _ _ _ _ _ hO x hx φ hwt, WFF.size_subst_le _ _ _ _ _ φ,
    WFF.upCount_subst_le _ _ _ _ _ φ⟩

theorem obtruth_lt :
    ∀ (n : ℕ) (s : D.W) (i : ℕ) (φ : WFF σ ((D.w s).ctx i) 0), φ.size < n → φ.upCount = 0 →
    ((obmodel D hU).sat (obcanonEnv D hU s i) φ ↔ φ ∈ (D.w s).M i)
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, s, i, φ, hφ, hφu => by
      cases φ with
      | atom ρ =>
          change Model.relSat (obcanonEnv D hU s i) ρ Fin.elim0 ↔ _
          rw [relSat_obcanon ρ (Model.Env.Agree.refl' _) Fin.elim0 Fin.elim0 (fun k => k.elim0)]
          change WFF.mono (Ctx.Le.refl _) (.atom ρ) ∈ (D.w s).M i ↔ _
          rw [WFF.mono_refl]
      | eq t u =>
          change Model.interp (obcanonEnv D hU s i) t =
            Model.interp (obcanonEnv D hU s i) u ↔ _
          rw [interp_obcanon t (Model.Env.Agree.refl' _),
            interp_obcanon u (Model.Env.Agree.refl' _)]
          change obden D hU s i (Ctx.Le.refl _) t = obden D hU s i (Ctx.Le.refl _) u ↔ _
          rw [obden_var_cls, obden_var_cls, BWorld.cls_eq_iff (le_refl i) (le_refl i)]
          change WFF.eq (Term.mono ((D.w s).le (le_refl i)) t)
            (Term.mono ((D.w s).le (le_refl i)) u) ∈ (D.w s).M i ↔ _
          rw [Term.mono_refl, Term.mono_refl]
      | top => exact ⟨fun _ => ((D.w s).mcs i).top_mem, fun _ => trivial⟩
      | bot => exact ⟨False.elim, fun h => ((D.w s).mcs i).bot_not_mem h⟩
      | here _ _ _ hO'' => exact (ob_absurd hU hO'').elim
      | back hB _ _ _ => exact (ob_absurd hU (ModalSys.noOpt_of_BStrong hB)).elim
      | retS hB _ _ _ => exact (ob_absurd hU (ModalSys.noOpt_of_BStrong hB)).elim
      | retxS hB _ _ _ _ _ => exact (ob_absurd hU (ModalSys.noOpt_of_BStrong hB)).elim
      | link hV _ _ _ => exact (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
      | linkx hV _ _ _ _ _ => exact (ob_absurd hU (ModalSys.noOpt_of_Five hV)).elim
      | optx hO' k y hy χ =>
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          have hχu : χ.upCount = 0 := hφu
          cases k
          case arrow =>
            exact ob_arrowCase n s (fun j ψ hψ hψu => obtruth_lt n s j ψ hψ hψu) i hy χ hχs hχu
          obtain ⟨X, h⟩ := hy
          exact (ob_absurdT hU (Ctx.witT_spec h).1).elim
      | up _ hh _ =>
          rw [((D.w s).flat i).home] at hh
          cases hh
      | and φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          have hu : φ.upCount + ψ.upCount = 0 := hφu
          change _ ∧ _ ↔ _
          rw [obtruth_lt n s i φ h₁ (by omega), obtruth_lt n s i ψ h₂ (by omega),
            ((D.w s).mcs i).and_mem_iff]
      | or φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          have hu : φ.upCount + ψ.upCount = 0 := hφu
          change _ ∨ _ ↔ _
          rw [obtruth_lt n s i φ h₁ (by omega), obtruth_lt n s i ψ h₂ (by omega),
            ((D.w s).mcs i).or_mem_iff]
      | imp φ ψ =>
          have h₁ : φ.size < n := by simp only [WFF.size] at hφ; omega
          have h₂ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          have hu : φ.upCount + ψ.upCount = 0 := hφu
          change (_ → _) ↔ _
          rw [obtruth_lt n s i φ h₁ (by omega), obtruth_lt n s i ψ h₂ (by omega),
            ((D.w s).mcs i).imp_mem_iff]
      | all A ψ =>
          have hψ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          have hψu : ψ.upCount = 0 := hφu
          have hinu : ∀ {j : ℕ} {a : Ann A} (t : Term σ ((D.w s).ctx j) A a)
              (h : ((D.w s).ctx i).Le ((D.w s).ctx j)),
              (WFF.instantiate Ctx.NoSlots.slots t (WFF.mono (h.insert (.bnd 0) A) ψ)).upCount
                = 0 := fun t h => by
            have := WFF.upCount_instantiate_le Ctx.NoSlots.slots t
              (WFF.mono (h.insert (.bnd 0) A) ψ)
            rw [WFF.upCount_mono, hψu] at this
            exact Nat.le_zero.mp this
          have hinsz : ∀ {j : ℕ} {a : Ann A} (t : Term σ ((D.w s).ctx j) A a)
              (h : ((D.w s).ctx i).Le ((D.w s).ctx j)),
              (WFF.instantiate Ctx.NoSlots.slots t (WFF.mono (h.insert (.bnd 0) A) ψ)).size
                < n := fun t h => by
            have := WFF.size_instantiate_le Ctx.NoSlots.slots t (WFF.mono (h.insert (.bnd 0) A) ψ)
            rw [WFF.size_mono] at this
            exact lt_of_le_of_lt this hψ
          change (∀ o : (obframe D hU).Dom A s,
            (obmodel D hU).sat ((obcanonEnv D hU s i).extend (.bnd 0) o) ψ) ↔ _
          constructor
          · intro hsat
            by_contra hnot
            obtain ⟨i', hi, a, t, hmem⟩ :=
              (D.w s).allW (((D.w s).mcs i).neg_mem_iff.mpr hnot)
            have hs₁ := (Model.sat_mono (Model.Env.extend_agree (obcanonEnv_le s hi) (.bnd 0)
              (Model.interp (obcanonEnv D hU s i') t)) ψ
              (fun _ => obcanonEnv_witAgree_ins s hi _ _ _)
              (upAgree_of_home_none ((D.w s).flat _).home)).mpr (hsat _)
            have hs₂ := (Model.sat_instantiate (obcanonEnv D hU s i')
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots t _
              (fun hT => (ob_absurdT hU hT).elim)
              (stackGen_of_home_none _ ((D.w s).flat _).home)
              (fun _ => homesNPL_of_home_none ((D.w s).flat _).home)).mpr hs₁
            have hs₃ := (obtruth_lt n s i' _ (hinsz t ((D.w s).le hi))
              (hinu t ((D.w s).le hi))).mp hs₂
            exact (((D.w s).mcs i').neg_mem_iff.mp hmem) hs₃
          · intro hmem o
            obtain ⟨i', a, t', ht'⟩ := obdefinable_fromDom D hU A s o
            have hK : i ≤ i ⊔ i' := le_sup_left
            have hK' : i' ≤ i ⊔ i' := le_sup_right
            have hinst : WFF.instantiate Ctx.NoSlots.slots ((D.w s).liftT hK' t')
                (WFF.mono (((D.w s).le hK).insert (.bnd 0) A) ψ) ∈ (D.w s).M (i ⊔ i') :=
              BWorld.mem_of_provable
                (Δ := [WFF.all A (WFF.mono (((D.w s).le hK).insert (.bnd 0) A) ψ)])
                (fun χ hχ => by
                  rw [List.mem_singleton.mp hχ]
                  exact (BWorld.mem_lift hK).mp hmem)
                ⟨Proof.all_elim A ((D.w s).liftT hK' t') (Proof.lookup List.mem_cons_self)⟩
            have hs := (obtruth_lt n s (i ⊔ i') _ (hinsz ((D.w s).liftT hK' t') ((D.w s).le hK))
              (hinu ((D.w s).liftT hK' t') ((D.w s).le hK))).mpr hinst
            have hs₁ := (Model.sat_instantiate (obcanonEnv D hU s (i ⊔ i'))
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots ((D.w s).liftT hK' t') _
              (fun hT => (ob_absurdT hU hT).elim)
              (stackGen_of_home_none _ ((D.w s).flat _).home)
              (fun _ => homesNPL_of_home_none ((D.w s).flat _).home)).mp hs
            rw [obinterp_lift ht' hK'] at hs₁
            exact (Model.sat_mono (Model.Env.extend_agree (obcanonEnv_le s hK) (.bnd 0) o)
              ψ (fun _ => obcanonEnv_witAgree_ins s hK _ _ _)
              (upAgree_of_home_none ((D.w s).flat _).home)).mp hs₁
      | ex A ψ =>
          have hψ : ψ.size < n := by simp only [WFF.size] at hφ; omega
          have hψu : ψ.upCount = 0 := hφu
          have hinu : ∀ {j : ℕ} {a : Ann A} (t : Term σ ((D.w s).ctx j) A a)
              (h : ((D.w s).ctx i).Le ((D.w s).ctx j)),
              (WFF.instantiate Ctx.NoSlots.slots t (WFF.mono (h.insert (.bnd 0) A) ψ)).upCount
                = 0 := fun t h => by
            have := WFF.upCount_instantiate_le Ctx.NoSlots.slots t
              (WFF.mono (h.insert (.bnd 0) A) ψ)
            rw [WFF.upCount_mono, hψu] at this
            exact Nat.le_zero.mp this
          have hinsz : ∀ {j : ℕ} {a : Ann A} (t : Term σ ((D.w s).ctx j) A a)
              (h : ((D.w s).ctx i).Le ((D.w s).ctx j)),
              (WFF.instantiate Ctx.NoSlots.slots t (WFF.mono (h.insert (.bnd 0) A) ψ)).size
                < n := fun t h => by
            have := WFF.size_instantiate_le Ctx.NoSlots.slots t (WFF.mono (h.insert (.bnd 0) A) ψ)
            rw [WFF.size_mono] at this
            exact lt_of_le_of_lt this hψ
          change (∃ o : (obframe D hU).Dom A s,
            (obmodel D hU).sat ((obcanonEnv D hU s i).extend (.bnd 0) o) ψ) ↔ _
          constructor
          · rintro ⟨o, hsat⟩
            obtain ⟨i', a, t', ht'⟩ := obdefinable_fromDom D hU A s o
            have hK : i ≤ i ⊔ i' := le_sup_left
            have hK' : i' ≤ i ⊔ i' := le_sup_right
            have hs₁ := (Model.sat_mono (Model.Env.extend_agree (obcanonEnv_le s hK) (.bnd 0) o)
              ψ (fun _ => obcanonEnv_witAgree_ins s hK _ _ _)
              (upAgree_of_home_none ((D.w s).flat _).home)).mpr hsat
            rw [← obinterp_lift ht' hK'] at hs₁
            have hs₂ := (Model.sat_instantiate (obcanonEnv D hU s (i ⊔ i'))
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots ((D.w s).liftT hK' t') _
              (fun hT => (ob_absurdT hU hT).elim)
              (stackGen_of_home_none _ ((D.w s).flat _).home)
              (fun _ => homesNPL_of_home_none ((D.w s).flat _).home)).mpr hs₁
            have hmemK := (obtruth_lt n s (i ⊔ i') _ (hinsz ((D.w s).liftT hK' t') ((D.w s).le hK))
              (hinu ((D.w s).liftT hK' t') ((D.w s).le hK))).mp hs₂
            exact (BWorld.mem_lift hK).mpr (BWorld.mem_of_provable
              (Δ := [WFF.instantiate Ctx.NoSlots.slots ((D.w s).liftT hK' t')
                (WFF.mono (((D.w s).le hK).insert (.bnd 0) A) ψ)])
              (fun χ hχ => by
                rw [List.mem_singleton.mp hχ]
                exact hmemK)
              ⟨Proof.ex_intro A ((D.w s).liftT hK' t') (Proof.lookup List.mem_cons_self)⟩)
          · intro hmem
            obtain ⟨i', hi, a, t, hmem'⟩ := (D.w s).exW_term hmem
            refine ⟨Model.interp (obcanonEnv D hU s i') t, ?_⟩
            have hs := (obtruth_lt n s i' _ (hinsz t ((D.w s).le hi))
              (hinu t ((D.w s).le hi))).mpr hmem'
            have hs₁ := (Model.sat_instantiate (obcanonEnv D hU s i')
              (Ctx.Presented.noProjLast _) Ctx.NoSlots.slots t _
              (fun hT => (ob_absurdT hU hT).elim)
              (stackGen_of_home_none _ ((D.w s).flat _).home)
              (fun _ => homesNPL_of_home_none ((D.w s).flat _).home)).mp hs
            exact (Model.sat_mono (Model.Env.extend_agree (obcanonEnv_le s hi) (.bnd 0) _)
              ψ (fun _ => obcanonEnv_witAgree_ins s hi _ _ _)
              (upAgree_of_home_none ((D.w s).flat _).home)).mp hs₁
      | box χ =>
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          have hχu : χ.upCount = 0 := hφu
          exact ob_boxCase s i χ (WFF.upReach_eq_zero hχu) fun t h => by
            have h1 : (obTrW D h i χ).size ≤ χ.size := WFF.size_subst_le _ _ _ _ _ χ
            have h2 : (obTrW D h i χ).upCount ≤ χ.upCount := WFF.upCount_subst_le _ _ _ _ _ χ
            rw [hχu] at h2
            exact obtruth_lt n t _ _ (lt_of_le_of_lt h1 hχs) (Nat.le_zero.mp h2)
      | dia x hx χ =>
          -- through the bridge: `◇_x χ` is `¬□¬◇⁰_x χ`
          have hO := obO hU
          have hk := obKO hU
          have hχs : χ.size < n := by simp only [WFF.size] at hφ; omega
          have hχu : χ.upCount = 0 := hφu
          have hbr := WFF.diaOpt_arrow hO x hx χ hk
          set Φ := WFF.optx hO .arrow x
            (hx.imp fun _ h => Ctx.boxIn_wit.mpr ⟨hO, hk, h⟩)
            (WFF.mono (hx.elim fun _ h => Ctx.le_diaIn_boxIn_optIn hO h hk) χ) with hΦ
          have hΦu : Φ.neg.upCount = 0 := by
            change (WFF.mono _ χ).upCount + 0 = 0
            rw [WFF.upCount_mono, hχu]
          have hsat : (obmodel D hU).sat (obcanonEnv D hU s i) (.dia x hx χ) ↔
              (obmodel D hU).sat (obcanonEnv D hU s i) (WFF.box Φ.neg).neg := by
            rw [← hbr]
            exact ⟨fun h => ob_sound (Proof.dia_opt hO x hx (Proof.lookup List.mem_cons_self))
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h),
              fun h => ob_sound (Proof.opt_dia hO x hx (Proof.lookup List.mem_cons_self))
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)⟩
          have hmem : .dia x hx χ ∈ (D.w s).M i ↔ (WFF.box Φ.neg).neg ∈ (D.w s).M i := by
            rw [← hbr]
            exact ⟨fun h => BWorld.mem_of_provable (Δ := [_])
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)
                ⟨Proof.dia_opt hO x hx (Proof.lookup List.mem_cons_self)⟩,
              fun h => BWorld.mem_of_provable (Δ := [_])
                (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact h)
                ⟨Proof.opt_dia hO x hx (Proof.lookup List.mem_cons_self)⟩⟩
          have hbox := ob_boxCase s i Φ.neg (WFF.upReach_eq_zero hΦu) fun t h => by
            obtain ⟨y', hy', ψ', e, hsz, hpu⟩ := obTrW_arrow h i hO
              (hx.imp fun _ h => Ctx.boxIn_wit.mpr ⟨hO, hk, h⟩)
              (WFF.mono (hx.elim fun _ h => Ctx.le_diaIn_boxIn_optIn hO h hk) χ)
            change (obmodel D hU).sat _ (obTrW D h i Φ).neg ↔ (obTrW D h i Φ).neg ∈ _
            rw [e]
            rw [WFF.size_mono] at hsz
            rw [WFF.upCount_mono, hχu] at hpu
            exact not_congr (ob_arrowCase n t (fun j ψ hψ hψu => obtruth_lt n t j ψ hψ hψu) _
              hy' ψ' (lt_of_le_of_lt hsz hχs) (Nat.le_zero.mp hpu)) |>.trans
                ((D.w t).mcs _).neg_mem_iff.symm
          rw [hsat, hmem, ((D.w s).mcs i).neg_mem_iff, ← hbox]
          exact Iff.rfl

/-- ⭐**The truth lemma** for OB's canonical model, for `⇑`-free formulas (weak B with `◇⁰`;
    T and 4 off; D either way). -/
theorem obtruth (s : D.W) (i : ℕ) (φ : WFF σ ((D.w s).ctx i) 0) (hφ : φ.upCount = 0) :
    (obmodel D hU).sat (obcanonEnv D hU s i) φ ↔ φ ∈ (D.w s).M i :=
  obtruth_lt (φ.size + 1) s i φ (Nat.lt_succ_self _) hφ

end OBArrow

end V12M
